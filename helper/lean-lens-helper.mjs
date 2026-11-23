#!/usr/bin/env node
// Lean Lens helper: runs real Lean on your machine for the code you are reading on GitHub.
//
// For a repository, a commit and some Lean files, it fetches the commit into its own cache,
// prepares the project (Lean version, Mathlib cache, the files' imports), elaborates each file
// with SubVerso's `subverso-extract-mod` and keeps the result: what Lean knows about every
// token, and the proof state at every tactic. The extension asks for that over localhost.
//
//   node lean-lens-helper.mjs [--port 5326] [--allow owner/repo] [--link owner/repo=/checkout]
//   node lean-lens-helper.mjs run --repo owner/repo --sha <commit> [--pr N] File.lean …
//   node lean-lens-helper.mjs clean [--all]
//   node lean-lens-helper.mjs --codespaces        Lean runs in GitHub Codespaces, not here
//
// For the extension's infoview it also keeps Lean's language server running on a commit, once
// the reader has started it there (see live.mjs).
//
// Elaborating a Lean file runs the code in it. The helper therefore only works on repositories
// you have allowed, only when asked with its token, and never on its own initiative. That code
// runs in a sandbox: no network except while dependencies are fetched, no access to your files
// (see `seatbeltProfile` for macOS, `bwrapArgs` for Linux).
//
// Only the results stay on disk. A repository's copies and their builds (about 10 GB each when
// it uses Mathlib; at most --copies of them, 2 unless told otherwise) are removed once they have
// gone unused for a while, and when the helper stops.

import http from 'node:http';
import { spawn } from 'node:child_process';
import { createHash, randomBytes, timingSafeEqual } from 'node:crypto';
import {
  chmodSync, closeSync, existsSync, fsyncSync, linkSync, lstatSync, mkdirSync, openSync, readFileSync, readdirSync, readlinkSync, realpathSync,
  renameSync, rmSync, rmdirSync, statSync, statfsSync, writeFileSync, writeSync,
} from 'node:fs';
import { rm } from 'node:fs/promises';
import { availableParallelism, homedir } from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

import { DATA_FORMAT_VERSION, convertModule } from './convert.mjs';
import { startFetchProxy } from './fetch-proxy.mjs';
import { LIVE_VERSION, createLive, createLiveRelay } from './live.mjs';

// What the helper does with a request, as the extension counts on it. Every answer carries it
// (`helper`; `/status` also as `version`), and the extension uses no answer without it.
// 2: results and copies are kept by where a commit is read (`pr`, `side`; see `contextOf`).
//    A helper of version 1 took the same requests, ignored both, and answered in the same form.
//    So what changes something here, allowing a repository and starting a run, is asked for
//    at `/v2/allow` and `/v2/run`: a helper of version 1 has neither, and does nothing when
//    asked (it answers 404, or 403 or 400 first, without saying who it is). That an answer said
//    `helper: 2` a moment earlier proves nothing about the next request: another helper may be
//    listening at the same address by then.
export const HELPER_VERSION = 2;
export const DEFAULT_PORT = 5326;
const DEFAULT_SUBVERSO = 'https://github.com/leanprover/subverso.git';
const DEFAULT_CLONE_BASE = 'https://github.com/';
// SubVerso's JSON is not a stable format, so the revision is pinned. Conversion checks itself
// (see convert.mjs), so a revision with another format gives errors rather than wrong hovers.
const DEFAULT_SUBVERSO_REV = '892d6dc520270b5fb8c1291dd1b131e8c16255ed';
const EXTRACT_TIMEOUT_MS = 20 * 60 * 1000;
const MAX_BODY_BYTES = 1024 * 1024;
// How long a repository's copy and build stay after its last run.
const DEFAULT_TIDY_MINUTES = 30;
// How many copies of one repository are kept at a time: one for each of the contexts last run
// (see `contextOf`). Two, so that going between the two sides of a pull request, or between two
// pull requests, does not fetch everything again each time.
const DEFAULT_COPIES = 2;
// Mathlib's build takes about 10 GB unpacked. Less free space than this and it is not fetched.
const MATHLIB_ROOM_BYTES = 12e9;

// ---------------------------------------------------------------------------------------------
// Checks on what a request names. Everything here ends up in a path or a command's arguments.

// A name may start with a dot (`owner/.github`), but may not be just one: `owner/.` would make
// the copy's folder the owner's folder, which holds the copies of all the owner's repositories.
export const isRepo = (value) => typeof value === 'string' && value.length < 200 &&
  /^[A-Za-z0-9][A-Za-z0-9_.-]*\/[A-Za-z0-9_.][A-Za-z0-9_.-]*$/.test(value) && !value.includes('..') && !value.endsWith('/.');
export const isSha = (value) => typeof value === 'string' && /^[0-9a-f]{40}$/.test(value);
export const isLeanPath = (value) => typeof value === 'string' && value.length < 512 && value.endsWith('.lean') &&
  !value.includes('\\') && !value.includes('\0') && value.split('/').every((part) => part && part !== '.' && part !== '..');

export const sha256 = (text) => createHash('sha256').update(text).digest('hex');

/**
 * `bin` when it is the `usr/bin` of a developer tools folder (Xcode's,
 * `/Applications/Xcode.app/Contents/Developer/usr/bin`, or the Command Line Tools',
 * `/Library/Developer/CommandLineTools/usr/bin`), else ''. Its parent is made readable in the
 * sandbox, so it must never be `/usr/bin` (that would open `/usr`, with `/usr/local`).
 */
export function developerToolsBin(bin) {
  return /^\/(?:.+\/)?(?:Developer|CommandLineTools)\/usr\/bin$/.test(bin) ? bin : '';
}

/**
 * Whether a git that says this of its version (`git version 2.50.1 (Apple Git-155)`) can go
 * through a proxy that listens on a socket file: 2.47 and later. Earlier ones drop the path
 * from the proxy's address, and try port 1080 of this machine.
 */
export function gitTakesSocketProxy(version) {
  const match = /^git version (\d+)\.(\d+)/.exec(String(version || ''));
  return Boolean(match) && (Number(match[1]) > 2 || (Number(match[1]) === 2 && Number(match[2]) >= 47));
}

/**
 * Whether a curl that says this of its version (`curl 8.7.1 (x86_64-apple-darwin25.0) …`) can
 * go through a SOCKS proxy that listens on a socket file: 7.84.0 and later ("socks: support
 * unix sockets for socks proxy", in curl's list of changes for 7.84.0).
 */
export function curlTakesSocketProxy(version) {
  const match = /^curl (\d+)\.(\d+)/.exec(String(version || ''));
  return Boolean(match) && (Number(match[1]) > 7 || (Number(match[1]) === 7 && Number(match[2]) >= 84));
}

/**
 * How the step that fetches dependencies reaches the helper's proxy on macOS, from what the
 * tools it fetches with say of their versions: the developer tools' `git` (null when there
 * are no developer tools, and so no git that runs in the sandbox) and the system's `curl`.
 * `tooOld`: the one of them (as it names itself) that cannot go through a socket file, or
 * null. Then the step is refused (`refused`), unless the reader asked for a port of this
 * machine instead (`portFallback`, `--proxy-port-fallback`), and then it goes there (`tcp`).
 * `noGit`: there is no git to fetch with at all.
 */
export function fetchVia({ git = null, curl = '', portFallback = false } = {}) {
  const plain = (text) => String(text).replace(/[^\x20-\x7e]/g, '?').slice(0, 60);
  const tooOld = git && !gitTakesSocketProxy(git) ? plain(git) : curl && !curlTakesSocketProxy(curl) ? plain(curl.split(' (')[0]) : null;
  return { tcp: tooOld !== null && Boolean(portFallback), refused: tooOld !== null && !portFallback, tooOld, noGit: !git };
}

/**
 * What is said of a `git` or `curl` too old for the proxy's socket file (`tooOld`, see
 * `fetchVia`): what can do with it, and what updating it takes.
 */
export function tooOldForSocket(tooOld) {
  const update = /^curl\b/.test(tooOld)
    ? 'curl comes with macOS, and macOS 13 or later has one that can'
    : 'Xcode 26 or later, or its Command Line Tools (`xcode-select --install`, or Software Update), have one that can';
  return `This machine's ${tooOld} cannot fetch through the helper's proxy on a socket file, the one way out the sandbox gives while dependencies are fetched (git 2.47 and curl 7.84 and later can). ${update}.`;
}

/**
 * The error for a step that fetches dependencies while `tooOld` (see `fetchVia`) cannot reach
 * the proxy and no port was asked for.
 */
export function socketRefusal(tooOld) {
  return `Dependencies are not fetched. ${tooOldForSocket(tooOld)} Starting the helper with --proxy-port-fallback fetches them through a port of this machine instead, which a program a project's code left running could still connect to after the helper stops (see the README).`;
}

/**
 * What the helper says when it starts, on macOS with the sandbox, of how dependencies will be
 * fetched: nothing when the tools can use the proxy's socket file, and otherwise whether that
 * step is refused or goes through a port (`--proxy-port-fallback`, with what that leaves).
 */
export function proxyNote(via) {
  if (!via || via.tooOld === null) return '';
  return via.tcp
    ? ` Note: this machine's ${via.tooOld} cannot fetch through the proxy's socket file, so dependencies are fetched through a port of this machine (--proxy-port-fallback); a program a project's code left running could still reach that port after the helper stops. Updating ${/^curl\b/.test(via.tooOld) ? 'macOS (13 or later)' : 'the developer tools (Xcode 26 or later, or its Command Line Tools)'} removes this.`
    : ` ${tooOldForSocket(via.tooOld)} Until then a project's dependencies are not fetched (--proxy-port-fallback fetches them through a port of this machine instead: see the README).`;
}

/**
 * What to add when fetching a project's dependencies failed under a sandbox that limits the
 * network (macOS) and the helper's proxy refused a connection: what it refused (host, port
 * and reason: see `refusedTarget` in fetch-proxy.mjs), and how to fetch it all the same.
 *
 * A dependency fetched over `git://` or ssh never reaches the proxy (the sandbox refuses the
 * connection itself), so when the command's output names such a URL, that is said instead, as a
 * likely reason and no more: what a step prints is the project's code's to decide, so it is no
 * ground for telling the reader to turn the sandbox off. The output itself is never repeated.
 *
 * Without developer tools there is no git the sandbox can run (`noGit`), and a dependency that
 * has to be cloned fails for that: said as well, since git's own words do not.
 *
 * Empty otherwise. The command failed for a reason of its own then, a lakefile that does not
 * build, say, and its own words are the error.
 */
export function fetchHint({ fetchLimited = false, refused = [], stdout = '', stderr = '', noGit = false } = {}) {
  if (!fetchLimited) return '';
  if (!refused.length) {
    if (noGit) return ' — No git was found in the developer tools (`xcrun -f git`), and the sandbox can run no other: a dependency that has to be cloned cannot be fetched. `xcode-select --install` installs them.';
    const unreachable = /\b(?:git|ssh|git\+ssh):\/\/|\b[\w.-]+@[\w.-]+:(?!\/\/)/.test(`${stderr}\n${stdout}`);
    return unreachable ? ' — The sandbox fetches only over https, and a dependency seems to be fetched over git:// or ssh.' : '';
  }
  const what = refused.slice(0, 2).map((entry) => `${entry.target} (${entry.why})`).join('; ');
  return ` — The sandbox fetches only over https from machines on the internet, and refused: ${what}. If you trust this project's code, starting the helper with --no-sandbox fetches it all the same.`;
}

/**
 * A git remote's URL without the credentials it may carry: over http(s) no user name or
 * password (`https://<token>@github.com/…`) and no query or fragment, where a signed URL or an
 * access token goes (`…/o/r.git?token=…`), since neither is part of which repository it is;
 * otherwise no password (an ssh URL keeps its user, which says whose key to use). Other forms
 * (`git@github.com:o/r.git`) hold none and stay as they are, as does a URL with none.
 */
export function withoutCredentials(url) {
  let parsed;
  try { parsed = new URL(url); } catch { return url; }
  const web = /^https?:$/.test(parsed.protocol);
  if (!parsed.password && !(web && (parsed.username || parsed.search || parsed.hash || /[?#]/.test(url)))) return url;
  if (web) { parsed.username = ''; parsed.search = ''; parsed.hash = ''; }
  parsed.password = '';
  return parsed.toString();
}

const NO_SANDBOX = "This system has no working sandbox for a project's code, so Lean is not run: it would run with your permissions. "
  + 'On Linux, install bubblewrap (bwrap) and check it may run here. Starting the helper with --no-sandbox runs Lean all the same.';

/** Modules a Lean file imports, read from its header only (so `import` in a comment or string is not one). */
export function importsOf(source) {
  const imports = [];
  let depth = 0; // nesting of /- … -/
  for (const raw of source.split('\n')) {
    let line = raw;
    let code = '';
    for (let i = 0; i < line.length; i++) {
      if (line.startsWith('/-', i)) { depth += 1; i += 1; continue; }
      if (depth > 0 && line.startsWith('-/', i)) { depth -= 1; i += 1; continue; }
      if (depth === 0) {
        if (line.startsWith('--', i)) break;
        code += line[i];
      }
    }
    line = code.trim();
    if (!line || line === 'module' || line === 'prelude') continue;
    const match = line.match(/^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)$/);
    if (!match) break; // the header ends at the first command
    imports.push(match[1]);
  }
  return imports;
}

/** The directory of the Lake project a file belongs to (relative to the checkout), or null. */
export function lakeRootFor(checkout, file) {
  const parts = file.split('/').slice(0, -1);
  for (let depth = parts.length; depth >= 0; depth--) {
    const dir = parts.slice(0, depth).join('/');
    if (['lakefile.lean', 'lakefile.toml'].some((name) => existsSync(path.join(checkout, dir, name)))) return dir;
  }
  return null;
}

/** A file's module name, from the source roots Lake sets up (`LEAN_SRC_PATH`), or null. */
export function moduleNameFor(root, srcPath, file) {
  const real = (p) => { try { return realpathSync(p); } catch { return path.resolve(p); } };
  const base = real(root);
  const absolute = path.join(base, file);
  let best = null;
  for (const entry of (srcPath || '').split(path.delimiter).filter(Boolean)) {
    const relative = path.relative(real(path.resolve(base, entry)), absolute);
    if (relative.startsWith('..') || path.isAbsolute(relative)) continue;
    if (best === null || relative.length < best.length) best = relative;
  }
  return best === null ? null : best.replace(/\.lean$/, '').split(path.sep).join('.');
}

/** Whether a Lake project is Mathlib or depends on it (so `lake exe cache get` applies). */
export function usesMathlib(manifestText) {
  try {
    const manifest = JSON.parse(manifestText);
    return manifest.name === 'mathlib' || (manifest.packages || []).some((p) => p.name === 'mathlib');
  } catch {
    return false;
  }
}

/**
 * The packages a project's manifest says to fetch with git: `[{name, url, rev}]` (and whether
 * that is all of them, `complete`), or null when
 * the manifest cannot be used for taking packages from a linked checkout (see
 * `linkedPackages`). The manifest is the pull request's, so nothing in it is taken on trust: a
 * name has to be one plain folder name, since it becomes a path, and a commit a full hash,
 * since it is given to git. An entry that is not is left out, and Lake deals with it.
 */
export function manifestPackages(manifestText) {
  let manifest;
  try { manifest = JSON.parse(manifestText); } catch { return null; }
  if (!manifest || typeof manifest !== 'object' || !Array.isArray(manifest.packages)) return null;
  // (Kept somewhere else than usual: nothing is known about what is where.)
  if (manifest.packagesDir !== undefined && manifest.packagesDir !== '.lake/packages') return null;
  const seen = new Set();
  const packages = manifest.packages.filter((entry) => entry && typeof entry === 'object' && entry.type === 'git'
    && typeof entry.name === 'string' && /^[A-Za-z0-9_][A-Za-z0-9_.-]{0,99}$/.test(entry.name)
    && typeof entry.rev === 'string' && /^[0-9a-f]{40}$/.test(entry.rev)
    && typeof entry.url === 'string' && entry.url.length > 0 && entry.url.length < 2000 && !/[\0-\x1f]/.test(entry.url)
    && !seen.has(entry.name.toLowerCase()) && seen.add(entry.name.toLowerCase()))
    .map(({ name, url, rev }) => ({ name, url, rev }));
  // (`complete`: these are all there is to fetch. A package at a path in the repository is not.)
  packages.complete = packages.length === manifest.packages.filter((entry) => !(entry && entry.type === 'path')).length;
  return packages;
}

// ---------------------------------------------------------------------------------------------
// Files and folders.

/** What is at a path, without following a link there: its `lstat`, or null when nothing is. */
const kind = (target) => { try { return lstatSync(target); } catch { return null; } };
/** Whether a path is a folder itself, not a link to one. */
const isRealDir = (target) => { const stat = kind(target); return Boolean(stat && stat.isDirectory()); };
const entries = (dir) => { try { return readdirSync(dir); } catch { return []; } };
/** Whether there is anything but empty folders at a path. */
const holdsFiles = (target) => !isRealDir(target) || entries(target).some((name) => holdsFiles(path.join(target, name)));
const realOrSame = (target) => { try { return realpathSync(target); } catch { return path.resolve(target); } };
// How a folder is removed with all that is in it (`rmSync(folder, GONE)`; a link is removed
// itself, never what it points to). A program still writing there, such as one that a stopped
// helper left running, makes removal fail with "directory not empty": it is tried again for a
// few seconds.
const GONE = { recursive: true, force: true, maxRetries: 12, retryDelay: 150 };

/**
 * One of the helper's own folders, made if it is missing, by its real path. Anything else at
 * that place, a link above all, is removed first: these are the folders the sandbox opens to a
 * project's code, so they have to be the helper's own and nowhere else.
 */
function ownDir(target) {
  const stat = kind(target);
  if (stat && !stat.isDirectory()) rmSync(target, { force: true });
  mkdirSync(target, { recursive: true });
  return realOrSame(target);
}

/**
 * The Lean version a project pins. The file has to be a plain file that names a version: its
 * content goes to elan, outside the sandbox, and a project could have a link to another file
 * there.
 */
export function toolchainOf(root) {
  const stat = kind(path.join(root, 'lean-toolchain'));
  if (!stat) throw new Error('This project has no lean-toolchain file, so its Lean version is unknown');
  const name = stat.isFile() ? readFileSync(path.join(root, 'lean-toolchain'), 'utf8').trim() : '';
  if (!/^[A-Za-z0-9][A-Za-z0-9._/:-]{0,119}$/.test(name)) throw new Error("This project's lean-toolchain file does not name a Lean version");
  return name;
}

/**
 * What tells one installed Lean from another, as the helper sees it without running any of it:
 * the name and size of each program and shared library, and when it was last written. A name
 * like `stable` means another Lean after a release, and a toolchain linked from a local build
 * changes when it is built again; either way these change with it.
 */
export function toolchainFiles(root) {
  const files = [];
  for (const [dir, wanted] of [['bin', /./], [path.join('lib', 'lean'), /\.(so|dylib|dll)\b/]]) {
    for (const name of entries(path.join(root, dir)).filter((entry) => wanted.test(entry)).sort()) {
      const stat = statSync(path.join(root, dir, name), { throwIfNoEntry: false });
      if (stat && stat.isFile()) files.push(`${dir}/${name} ${stat.size} ${Math.floor(stat.mtimeMs)}`);
    }
  }
  return files;
}

/**
 * The folder a Lean is installed in, from its `lake` (the real file): `lake` is in the `bin`
 * of that folder, and Lean's libraries are in its `lib/lean`. The helper tells one Lean from
 * another by that folder and what is in it (see `toolchainFiles`), so a `lake` found elsewhere,
 * such as a stand-in that starts another program, is not taken for a Lean.
 */
export function leanInstallation(lake) {
  const root = path.dirname(path.dirname(lake));
  const libraries = kind(path.join(root, 'lib', 'lean'));
  if (path.basename(path.dirname(lake)) !== 'bin' || !libraries || !libraries.isDirectory()) {
    throw new Error(`${lake} is not in a Lean installation (no lib/lean beside its bin folder). Install Lean with elan`);
  }
  return root;
}

/**
 * Checks that a folder holds a Lean and nothing else, by what is in it. A run may read the
 * whole folder of its Lean (see `untrusted`), so it must not be a place where other things are
 * kept too: a Lean installed with the prefix `/usr/local`, `/opt/homebrew` or `~/.local` has
 * that whole prefix for its folder. Accepted are the layout of a release, which is what elan
 * installs (`bin`, `lib`, `include`, `share`, `src` and licence files, with nothing but Lean's
 * in `share` and `include`), and a build of Lean's own sources made with CMake (what
 * `elan toolchain link` is for).
 */
export function checkLeanLayout(root) {
  const inside = (dir) => entries(path.join(root, dir));
  const only = (names, allowed) => names.every((name) => allowed.includes(name));
  const release = only(inside('.'), ['bin', 'lib', 'include', 'share', 'src', 'LICENSE', 'LICENSES']) &&
    only(inside('share'), ['lean']) && only(inside('include'), ['lean', 'clang']) && only(inside('src'), ['lean']);
  const build = ['CMakeCache.txt', 'stdlib.make'].every((name) => { const stat = kind(path.join(root, name)); return stat && stat.isFile(); }) &&
    only(inside('share'), ['lean']);
  if (!release && !build) {
    throw new Error(`Lean is installed in ${root}, which holds other things too, and a run may read all of its Lean's folder. Install Lean with elan`);
  }
}

/** How SubVerso extractors are kept (see `extractorFor`). Raised when that changes: the ones kept before are removed. */
export const EXTRACTOR_FORMAT = 2;

/**
 * Where the SubVerso extractor built by a Lean is kept, and what says it is that one.
 * `toolchain` is the Lean a run resolved, once, before any of the project's code ran (see
 * `resolveToolchain`): the name the project gave it, where it is installed, and its files.
 * The extractor is built by that Lean and kept for it alone: the folder's name ends with a hash
 * of all of this (the readable part before it is the name, of which several read the same once
 * `/` and `:` are replaced, as `a_b/c:d` and `a/b_c:d`), and `stamp` is written next to the
 * extractor once it is built, so one is used only when everything about its Lean is the same.
 */
export function extractorFor(toolchain, subverso, subversoRev) {
  const stamp = JSON.stringify({
    format: EXTRACTOR_FORMAT, lean: toolchain.name, toolchain: toolchain.root, files: toolchain.files, subverso, subversoRev,
  });
  return { stamp, dirName: `${toolchain.name.replace(/[^A-Za-z0-9._-]+/g, '_')}-${sha256(stamp).slice(0, 32)}` };
}

export function formatBytes(bytes) {
  if (bytes >= 1e9) return `${(bytes / 1e9).toFixed(1)} GB`;
  if (bytes >= 1e6) return `${Math.round(bytes / 1e6)} MB`;
  return `${Math.max(1, Math.round(bytes / 1e3))} KB`;
}

/** Free space on the disk a folder is on, in bytes, or null when the system doesn't say. */
function freeBytes(dir) {
  try {
    const disk = statfsSync(dir);
    return Number(disk.bavail) * Number(disk.bsize);
  } catch {
    return null;
  }
}

/** Whether a process with this id is running. */
function alive(pid) {
  if (!Number.isInteger(pid) || pid <= 0) return false;
  try {
    process.kill(pid, 0);
    return true;
  } catch (error) {
    return error.code === 'EPERM'; // it exists, and belongs to someone else
  }
}

/**
 * Text from a run (what lake and Lean print, a codespace's messages) made safe to print in the
 * terminal the helper runs in. A project's code writes that text, and the helper's own lines,
 * the token among them, are printed there too. So control characters, which could move the
 * cursor, rewrite earlier lines or change the terminal's settings, and the characters that
 * reorder text, are shown as `\u…` escapes; and every line after the first is indented, so none
 * passes for a line of the helper's own.
 */
export function printable(text) {
  return String(text)
    .replace(/\r\n/g, '\n')
    .replace(/[\u0000-\u0008\u000b-\u001f\u007f-\u009f\u061c\u200e\u200f\u202a-\u202e\u2066-\u2069]/g,
      (char) => `\\u${char.charCodeAt(0).toString(16).padStart(4, '0')}`)
    .replace(/\n/g, '\n    ');
}

/**
 * Prints one line of the command's own that has names or messages in it which the helper did not
 * write (a file's name, an error, what `gh` or elan answered): the whole line goes through
 * `printable`, after its parts are put in, so no part is forgotten.
 */
const say = (line) => console.log(printable(line));

// ---------------------------------------------------------------------------------------------
// Running commands.

const tail = (text, n = 600) => (text.length > n ? `…${text.slice(-n)}` : text).trim();

// How long a command's output is waited for once the command itself has exited.
const DRAIN_MS = 2000;
// Fetching a project's dependencies may take this long, and no longer. (Mathlib's build is
// some thousands of files to download and unpack: minutes on a fast line.)
const DEFAULT_FETCH_MINUTES = 60;

// Commands in flight, so they can be stopped when the helper stops.
const runningCommands = new Set();

/** Stop a command and the programs it started in turn (each command is its own process group). */
function stopCommand(child) {
  try {
    process.kill(-child.pid, 'SIGKILL');
  } catch {
    try { child.kill('SIGKILL'); } catch { /* already gone */ }
  }
}

export function stopCommands() {
  for (const child of runningCommands) stopCommand(child);
}

/**
 * Run a command (never through a shell). Resolves to `{code, signal, stdout, stderr}`, and
 * `timedOut` when it was stopped for taking longer than `timeoutMs`. `input`, when given, is
 * what the command reads on its standard input.
 *
 * The command is over when it exits. A program it started may hold on to its output after
 * that, and for as long as it likes: so what the command wrote is waited for a moment more
 * (`drainMs`), and then taken as it is. With `endGroup`, the programs it started and left
 * running are stopped when it exits. `onExit` is called at that moment too, before anything
 * else happens: for taking away what was the command's only while it ran.
 */
function run(command, args, { cwd, env, input, onLine, timeoutMs, endGroup = false, onExit = null, drainMs = DRAIN_MS } = {}) {
  return new Promise((resolve) => {
    const child = spawn(command, args, {
      cwd,
      env: env || { ...process.env, GIT_TERMINAL_PROMPT: '0' },
      stdio: [input === undefined ? 'ignore' : 'pipe', 'pipe', 'pipe'],
      detached: true, // its own process group: see `stopCommand`
    });
    runningCommands.add(child);
    if (input !== undefined) {
      child.stdin.on('error', () => { /* it stopped reading: how it ends says why */ });
      child.stdin.end(input);
    }
    const kept = { stdout: '', stderr: '' };
    const feed = (which) => (chunk) => {
      const text = chunk.toString('utf8');
      kept[which] = (kept[which] + text).slice(-64 * 1024 * 1024);
      if (onLine) for (const line of text.split('\n')) if (line.trim()) onLine(line.trim());
    };
    child.stdout.on('data', feed('stdout'));
    child.stderr.on('data', feed('stderr'));
    let timedOut = false;
    const timer = timeoutMs ? setTimeout(() => { timedOut = true; stopCommand(child); }, timeoutMs) : null;
    let drain = null;
    let settled = false;
    const settle = (result) => {
      if (settled) return;
      settled = true;
      if (timer) clearTimeout(timer);
      if (drain) clearTimeout(drain);
      runningCommands.delete(child);
      resolve(timedOut ? { ...result, timedOut } : result);
    };
    const ended = (code, signal) => ({ code: code === null ? -1 : code, signal, stdout: kept.stdout, stderr: kept.stderr });
    child.on('error', (error) => settle({ code: -1, stdout: kept.stdout, stderr: error.message }));
    // `exit` is the command itself ending. `close` comes when its output has ended too, which
    // is later, or much later, when a program it started still holds that output open.
    child.on('exit', (code, signal) => {
      if (timer) clearTimeout(timer);
      // (The command has ended; what it left behind in its process group has not.)
      if (endGroup && child.pid) { try { process.kill(-child.pid, 'SIGKILL'); } catch { /* nothing was left */ } }
      if (onExit) { try { onExit(); } catch { /* the command's result stands */ } }
      drain = setTimeout(() => {
        child.stdout.destroy();
        child.stderr.destroy();
        settle(ended(code, signal));
      }, drainMs);
    });
    child.on('close', (code, signal) => settle(ended(code, signal)));
  });
}

async function must(command, args, options) {
  const result = await run(command, args, options);
  if (result.code !== 0) {
    throw new Error(`\`${command} ${args.slice(0, 4).join(' ')}\` failed: ${tail(result.stderr || result.stdout) || `exit ${result.code}`}`);
  }
  return result;
}

/** Copy a directory tree without using more disk where the file system can share blocks. */
async function cloneTree(from, to) {
  const attempts = process.platform === 'darwin'
    ? [['cp', ['-cRp', from, to]], ['cp', ['-Rp', from, to]]]
    : [['cp', ['-a', '--reflink=auto', from, to]]];
  let last = null;
  for (const [command, args] of attempts) {
    last = await run(command, args);
    if (last.code === 0) return;
    rmSync(to, GONE);
  }
  throw new Error(`Could not copy ${from}: ${tail(last.stderr)}`);
}

/**
 * What a folder takes on disk, in bytes, as `du` counts it. Files that share their blocks with
 * others (the copy of a linked checkout's build) are counted in full, so this can be far more
 * than deleting the folder gives back.
 */
async function sizeOf(target) {
  const result = await run('du', ['-sk', target]);
  const kilobytes = Number.parseInt(result.stdout, 10);
  return Number.isFinite(kilobytes) ? kilobytes * 1024 : 0;
}

// ---------------------------------------------------------------------------------------------
// The sandbox. `lake` evaluates a project's lakefile and elaborating a file runs the code in it,
// so both run where they can do little: no network except while fetching dependencies, no
// writing outside the project's copy, and no reading of the user's own files.

function ancestorsOf(target) {
  const out = [];
  for (let dir = path.dirname(target); dir !== path.dirname(dir); dir = path.dirname(dir)) out.push(dir);
  return out;
}

// The system services (Mach) a confined command may talk to. Everything else is refused: a
// service acts with the user's own rights, outside the sandbox, so each one is a way out.
// LaunchServices starts applications, the pasteboard holds what was last copied, launchd
// starts jobs.
//
// The list is what the tools were seen to need, which is next to nothing. Running `lake`,
// `lean`, `git`, `curl` and the extractor with every service refused, they all did their work
// (macOS 26, Lean 4.35). They asked for four: this one, and `com.apple.logd` (the system log),
// `com.apple.system.notification_center` (a change of time zone, say) and, when fetching,
// `com.apple.SystemConfiguration.configd` (the network's settings). Those three stay refused:
// nothing is lost without them, and through the notification center a program can also send.
const SEATBELT_SERVICES = [
  // Who the user is (`getpwuid`). git asks every time it starts, and a program that finds no
  // answer may stop there. It only answers: the account's name and home folder.
  'com.apple.system.opendirectoryd.libinfo',
];

// The devices a command that talks to nobody needs. Not the terminals (`/dev/ttys…`): those
// are the user's, and what is typed there can be read by whoever opens them.
const SEATBELT_DEVICES = ['/dev/null', '/dev/zero', '/dev/random', '/dev/urandom', '/dev/dtracehelper'];

// What a confined command may read of the system, and load programs and libraries from. Like
// the services, the list is what the tools were seen to need: `lake`, `lean` and its `clang`,
// `git`, `curl`, Mathlib's `cache` and the extractor were run with every read refused, on a
// project with a dependency to fetch and on one that uses Mathlib (macOS 26, Lean 4.36), and
// what they were refused and could not do without was added. All of it is the system's own,
// the same on every Mac: none of it is the user's, or this machine's settings. (What they
// ask for and do without stays refused: the preferences in `/Library` and in the home
// folder, `/private/etc/hosts`.) Folders, with all that is in them:
const SEATBELT_SYSTEM = [
  // The system's programs, libraries and their data. Of `/usr`, not `/usr/local`, and of
  // `/System`, not `/System/Volumes`: other disks, and the user's own, are under that one.
  '/bin', '/sbin', '/usr/bin', '/usr/lib', '/usr/libexec', '/usr/sbin', '/usr/share',
  '/System/Library',
  // Where the system's libraries are kept in one file (the dyld cache), under either name.
  '/System/Cryptexes', '/System/Volumes/Preboot/Cryptexes',
  // Which shell `/bin/sh` is: it reads a link here every time it starts.
  '/private/var/select',
  // The time zones.
  '/private/var/db/timezone',
];
// Single files: the list of what is at the top (the loader of programs reads it before
// anything else runs, and every program is killed without), and which time zone is set.
// And of `/private/etc/ssl`, the two files git and curl read there: the settings of the
// library that checks certificates (without them both stop, "Auto configuration failed"), and
// the certificates of the authorities (without them, "error setting certificate verify
// locations"). Nothing else there was asked for, by Lake cloning Mathlib's dependencies and
// Mathlib's `cache` downloading its build (macOS 26). Not the folder: it is where a machine's
// own keys and settings for TLS are put, and what is put there the user can read.
const SEATBELT_SYSTEM_FILES = ['/', '/private/etc/localtime', '/private/etc/ssl/openssl.cnf', '/private/etc/ssl/cert.pem'];
// And what may be looked at, with nothing in it read, besides the folders above an allowed
// path: the links that `/private/etc`, `/private/tmp` and `/private/var` go by, and the
// user's disk, which a path's real name is found through.
const SEATBELT_LOOKED_AT = ['/etc', '/tmp', '/var', '/System/Volumes/Data'];

/**
 * A macOS sandbox profile (for `sandbox-exec`). It starts from nothing allowed, and allows:
 * running programs; reading the system's own files (`SEATBELT_SYSTEM`) and the `readable` and
 * `writable` paths, and no other file, wherever it is; writing only inside the `writable`
 * folders, except the `guarded` ones in them; seeing and signalling only the processes of this
 * same sandbox; and the few system services in `SEATBELT_SERVICES`.
 * It has no network. With `proxySocket` set it can connect to that one socket file, where the
 * helper's own proxy listens (see fetch-proxy.mjs), and to nothing else: not to another
 * machine, and not to any program on this one, on whatever port. With `proxyPort` set instead
 * (for a git too old for the socket) it can connect to that one port on this machine.
 */
export function seatbeltProfile({ proxySocket = null, proxyPort = null, readable = [], writable = [], guarded = [] } = {}) {
  const quote = (target) => `"${target.replace(/[\\"]/g, '\\$&')}"`;
  const subpaths = (targets) => targets.map((target) => `(subpath ${quote(target)})`).join(' ');
  const literals = (targets) => targets.map((target) => `(literal ${quote(target)})`).join(' ');
  const services = (names) => names.map((name) => `(global-name ${quote(name)})`).join(' ');
  const visible = [...new Set([...readable, ...writable])];
  const above = [...new Set([...SEATBELT_LOOKED_AT, ...[...SEATBELT_SYSTEM, ...SEATBELT_SYSTEM_FILES, ...visible].flatMap(ancestorsOf)])];
  return [
    '(version 1)',
    // Whatever is not allowed below is refused. That covers what a list of refusals would
    // have to keep up with: opening applications (LaunchServices), Apple events, the
    // pasteboard, starting jobs, other processes' memory, devices, preferences.
    '(deny default)',
    // (Three kinds of operation that a profile's default leaves open, as Apple's own profiles
    // note by refusing them in so many words. Some of the first is allowed again below.)
    '(deny process-info* nvram* iokit-get-properties)',
    '(allow process-exec)',
    '(allow process-fork)',
    // Its own processes only. Without the limit it could stop any program of the user's, and
    // read the arguments and environment of each, where tokens are often kept.
    '(allow signal (target same-sandbox))',
    '(allow process-info* (target same-sandbox))',
    // Facts about the machine: how many cores, how much memory. Not the ones about processes
    // (`kern.proc…`, `kern.procargs2`): allowed here, they would be answered for any process,
    // whatever the line above says. Left out, they fall under that line.
    '(allow sysctl-read)',
    '(deny sysctl-read (sysctl-name-prefix "kern.proc"))',
    `(allow mach-lookup ${services(SEATBELT_SERVICES)})`,
    // The proxy's socket, a file, by its path (its real one: the rule is for the path the
    // system finds it at). No address of any network is allowed with it, this machine's
    // included. Names are looked up by the proxy, so the code needs no way to the system's
    // resolver either.
    ...(proxySocket ? [`(allow network-outbound (remote unix-socket (path-literal ${quote(proxySocket)})))`] : []),
    // Or, where it has to be a port, that one port on this machine, by number. (A rule for "port 443 anywhere but on
    // this machine" would not do. A host in these rules is `*` or `localhost`, so the local
    // network could not be refused. And the rule did not hold: with `(remote tcp "*:P")`
    // allowed and `(remote ip "localhost:*")` refused, a listener on this machine at port P
    // was reached on 17 of 30 ports tried. This form held on every one: see fetch-proxy.mjs.
    // `localhost` is 127.0.0.1 and ::1, and the proxy listens on both.)
    ...(proxyPort && !proxySocket ? [`(allow network-outbound (remote tcp "localhost:${Number(proxyPort)}"))`] : []),
    // Files: the system's own (SEATBELT_SYSTEM), and the paths given. Nothing else is read,
    // wherever it is: not the home folders, and not `/opt`, `/usr/local`, `/Applications`,
    // another volume or the rest of `/Library` and `/private` either. Programs and libraries
    // are loaded from the same places and no others.
    `(allow file-read* file-map-executable ${subpaths([...SEATBELT_SYSTEM, ...visible])})`,
    `(allow file-read* ${literals([...SEATBELT_SYSTEM_FILES, ...SEATBELT_DEVICES])} (subpath "/dev/fd") (literal "/dev/stdin") (literal "/dev/stdout") (literal "/dev/stderr"))`,
    // The folders on the way to an allowed path can be looked at (that they are there, and
    // whose they are), which finding a path's real name takes. They cannot be listed.
    `(allow file-read-metadata ${literals(above)})`,
    `(allow file-write* ${literals(['/dev/null', '/dev/zero', '/dev/dtracehelper'])} (regex #"^/dev/fd/")${writable.length ? ` ${subpaths(writable)}` : ''})`,
    // A writable folder itself stays what and where it is. Otherwise the code inside could move
    // it away, or put a link to some other place there, and the helper would later take that
    // place for its own: open it to the sandbox, or run `git` in it.
    ...(writable.length ? [`(deny file-write* ${literals(writable)})`] : []),
    ...(guarded.length ? [`(deny file-write* ${subpaths(guarded)})`] : []),
  ].join('\n');
}

/** The system folders a confined command needs on Linux, as `bwrap` arguments. */
function linuxSystem() {
  const args = ['--ro-bind', '/usr', '/usr'];
  // `/bin`, `/lib` and the like are links into `/usr` on most systems, and folders on some.
  for (const dir of ['/bin', '/sbin', '/lib', '/lib32', '/lib64', '/libx32']) {
    const stat = kind(dir);
    if (stat && stat.isSymbolicLink()) args.push('--symlink', readlinkSync(dir), dir);
    else if (stat) args.push('--ro-bind', dir, dir);
  }
  // Of `/etc`, what programs need to find names, certificates and libraries. Not the rest:
  // a machine's settings can hold secrets.
  for (const name of ['resolv.conf', 'hosts', 'nsswitch.conf', 'passwd', 'group', 'ssl', 'ca-certificates', 'ca-certificates.conf', 'pki',
    'ld.so.cache', 'ld.so.conf', 'ld.so.conf.d', 'alternatives', 'localtime']) {
    args.push('--ro-bind-try', `/etc/${name}`, `/etc/${name}`);
  }
  return args;
}

/**
 * The same confinement on Linux, as arguments for `bwrap` (bubblewrap). The command gets a
 * file system of its own, made of the system folders and the `readable` paths, all read-only,
 * and the `writable` ones, with the `guarded` paths in them read-only. Nothing else exists
 * for it: no home folder, no other checkout, no credentials. It sees only its own processes,
 * and has no network unless `network` is set.
 */
export function bwrapArgs({ network = false, readable = [], writable = [], guarded = [], cwd = null, system = linuxSystem() } = {}) {
  return [
    '--unshare-all', ...(network ? ['--share-net'] : []), '--die-with-parent', '--new-session',
    '--proc', '/proc', '--dev', '/dev',
    ...system,
    ...readable.flatMap((target) => ['--ro-bind', target, target]),
    ...writable.flatMap((target) => ['--bind', target, target]),
    ...guarded.flatMap((target) => ['--ro-bind-try', target, target]),
    // What was put there above is all there is. The rest of this file system is empty, and
    // made read-only: it lives in memory, and without this a command could write there at will.
    '--remount-ro', '/',
    ...(cwd ? ['--chdir', cwd] : []),
  ];
}

/** How this machine can confine a command: 'seatbelt' (macOS), 'bwrap' (Linux), or null when it can't. */
async function detectSandbox() {
  if (process.platform === 'linux') {
    const probe = await run('bwrap', [...bwrapArgs(), '--', 'true']);
    return probe.code === 0 ? 'bwrap' : null;
  }
  if (process.platform !== 'darwin' || !existsSync('/usr/bin/sandbox-exec')) return null;
  const probe = await run('/usr/bin/sandbox-exec', ['-p', seatbeltProfile(), '/usr/bin/true']);
  return probe.code === 0 ? 'seatbelt' : null;
}

// ---------------------------------------------------------------------------------------------
// What is kept between runs: settings, results, and for a while a repository's copy.

export function defaultCacheDir() {
  if (process.env.LEAN_LENS_CACHE) return process.env.LEAN_LENS_CACHE;
  if (process.platform === 'darwin') return path.join(homedir(), 'Library', 'Caches', 'lean-lens');
  return path.join(process.env.XDG_CACHE_HOME || path.join(homedir(), '.cache'), 'lean-lens');
}

// The settings (`config.json`) are shared by everything that uses the same cache folder: the
// helper serving the extension, and a command run beside it (`--link`, `--commits-only`,
// `codespaces`, `clean`), or another helper. So a change is made to the file as it is at that
// moment, never to what this process read some time before: `update(mutate)` takes the lock,
// reads the file, applies `mutate` to what it read, writes the result in one step (a new file
// renamed over the old), and only then lets this process see it. An explicit change (link this
// checkout in this mode) is thus the change made, whatever this process saw before; one that
// cannot be written changes nothing, here or on disk. A file that exists and cannot be read is
// an error, and is left as it is: only a missing file is made anew.
// Reading needs no lock: the rename replaces the file in one step.

// Waited at most for another process's write, which takes milliseconds: a process that holds
// the lock longer is stuck or paused, and is waited for no longer (its lock is not taken from it).
const CONFIG_LOCK_WAIT_MS = 10 * 1000;

const isMap = (value) => value !== null && typeof value === 'object' && !Array.isArray(value);
const sameValue = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const copyValue = (value) => (value === undefined ? undefined : JSON.parse(JSON.stringify(value)));

/**
 * The links of some settings, as `{repo: {path, mode}}`: a repository's commits are taken from
 * the checkout at `path` (`--link`), and with mode `builds` its dependencies with their builds
 * too, with `commits-only` nothing else. Read from that form, and from the one
 * of earlier versions: `links` a map of paths, and `commitsOnly` the list of repositories
 * restricted to their commits. A record with no mode that is known takes the commits only.
 */
export function linksOf(settings) {
  const links = {};
  const restricted = Array.isArray(settings.commitsOnly) ? settings.commitsOnly : [];
  for (const [repo, value] of Object.entries(isMap(settings.links) ? settings.links : {})) {
    if (!isRepo(repo)) continue;
    if (typeof value === 'string' && value) links[repo] = { path: value, mode: restricted.includes(repo) ? 'commits-only' : 'builds' };
    else if (isMap(value) && typeof value.path === 'string' && value.path) links[repo] = { path: value.path, mode: value.mode === 'builds' ? 'builds' : 'commits-only' };
  }
  return links;
}

/** Wait `ms` milliseconds, holding up this process: only while another writes the settings. */
const pause = (ms) => Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms);

/**
 * Run `action` holding the lock `lockFile`, one process at a time. The lock names its owner
 * (process id and a random name), and is made with that in it, in one step. It is the owner's
 * until it lets go: another process removes it only when that process has ended, never for its
 * age (a paused writer that resumed would otherwise write over a newer file). Others wait for
 * it, for `waitMs` at most, and then give up with an error.
 */
function withLock(lockFile, action, waitMs = CONFIG_LOCK_WAIT_MS) {
  const mine = JSON.stringify({ pid: process.pid, owner: randomBytes(8).toString('hex') });
  const giveUp = Date.now() + waitMs;
  for (;;) {
    const temp = `${lockFile}.${process.pid}-${randomBytes(4).toString('hex')}`;
    try {
      writeFileSync(temp, mine, { flag: 'wx', mode: 0o600 });
      try {
        linkSync(temp, lockFile); // (fails if there is one: then it is someone else's)
      } catch (error) {
        // (A disk without hard links: made in place, for a moment without its owner's name.)
        if (!['EPERM', 'ENOTSUP', 'EOPNOTSUPP', 'ENOSYS'].includes(error.code)) throw error;
        writeFileSync(lockFile, mine, { flag: 'wx', mode: 0o600 });
      }
      break;
    } catch (error) {
      if (error.code !== 'EEXIST') throw error;
    } finally {
      rmSync(temp, { force: true });
    }
    let holder = null;
    try { holder = readFileSync(lockFile, 'utf8'); } catch { continue; /* let go meanwhile */ }
    let pid = 0;
    try { pid = Number(JSON.parse(holder).pid); } catch { /* an earlier version's: "pid name" */ pid = Number.parseInt(holder, 10); }
    if (pid > 0 && !alive(pid)) {
      // Its owner has ended: removed, unless it was taken anew meanwhile.
      try { if (readFileSync(lockFile, 'utf8') === holder) rmSync(lockFile, { force: true }); } catch { /* gone already */ }
      continue;
    }
    if (Date.now() >= giveUp) {
      throw new Error(`The helper's settings are being changed by process ${pid || '(unknown)'}, which has held ${lockFile} for more than ${Math.round(waitMs / 1000)} s: try again when it is done. If that process is no helper of yours, remove that file.`);
    }
    pause(Math.min(10, Math.max(1, giveUp - Date.now())));
  }
  try {
    return action();
  } finally {
    try { if (readFileSync(lockFile, 'utf8') === mine) rmSync(lockFile, { force: true }); } catch { /* gone already */ }
  }
}

/**
 * The settings of a cache folder: `config`, this process's view of them (one object, which
 * every user holds: it is updated in place, and is to be read, never changed directly);
 * `update(mutate)`, the one way to change them (see above), which returns what `mutate`
 * returned; and `current()`, the settings read from the file now (this process's view takes
 * them in too), or null when there is no file. `lockWaitMs`: how long a write waits for another.
 */
function loadConfig(cacheDir, { lockWaitMs = CONFIG_LOCK_WAIT_MS } = {}) {
  const file = path.join(cacheDir, 'config.json');
  const lockFile = `${file}.lock`;
  /** The file's settings, or null when there is none. Anything else that goes wrong is thrown. */
  const read = () => {
    let text;
    try {
      text = readFileSync(file, 'utf8');
    } catch (error) {
      if (error.code === 'ENOENT') return null;
      throw new Error(`The helper's settings (${file}) could not be read (${error.code || error.message}). They are left as they are: make that file readable, or remove it to start anew.`);
    }
    let parsed;
    let why = 'not a JSON object';
    try { parsed = JSON.parse(text); } catch (error) { why = error.message; }
    if (!isMap(parsed)) {
      throw new Error(`The helper's settings (${file}) are not what the helper writes (${why}). They are left as they are: fix that file, or remove it to start anew.`);
    }
    return parsed;
  };
  const write = (settings) => {
    const temp = `${file}.${process.pid}-${randomBytes(4).toString('hex')}.tmp`;
    try {
      const fd = openSync(temp, 'wx', 0o600);
      try {
        writeSync(fd, `${JSON.stringify(settings, null, 2)}\n`);
        fsyncSync(fd);
      } finally {
        closeSync(fd);
      }
      renameSync(temp, file);
    } finally {
      rmSync(temp, { force: true });
    }
    // (Best effort: the rename itself kept for good.)
    try { const dir = openSync(cacheDir, 'r'); try { fsyncSync(dir); } finally { closeSync(dir); } } catch { /* not on every system */ }
  };
  /** Settings with what is missing filled in (a token only where there is none) and links in their one form. */
  const complete = (settings) => {
    if (typeof settings.token !== 'string' || settings.token.length < 20) settings.token = randomBytes(24).toString('base64url');
    if (!Array.isArray(settings.allow)) settings.allow = [];
    settings.links = linksOf(settings);
    delete settings.commitsOnly;
    // Lean versions the helper installed itself, so `clean` can take them away again.
    if (!Array.isArray(settings.toolchains)) settings.toolchains = [];
    return settings;
  };
  const config = {};
  const adopt = (settings) => {
    for (const key of Object.keys(config)) if (!(key in settings)) delete config[key];
    Object.assign(config, copyValue(settings));
  };
  const update = (mutate) => {
    mkdirSync(cacheDir, { recursive: true });
    return withLock(lockFile, () => {
      const there = read();
      const next = complete(copyValue(there || {}));
      const result = mutate(next);
      complete(next);
      if (there === null || !sameValue(next, there)) write(next);
      else try { chmodSync(file, 0o600); } catch { /* best effort */ }
      adopt(next);
      return result;
    }, lockWaitMs);
  };
  const current = () => {
    const there = read();
    if (there === null) return null;
    const settings = complete(copyValue(there));
    adopt(settings);
    return settings;
  };
  update(() => {});
  return { config, update, current };
}

// What the helper notes about a repository's copies. Kept outside them: the project's own code
// can write to a copy.
const stateDirOf = (cacheDir, repo) => path.join(cacheDir, 'state', sha256(repo).slice(0, 32));

/** The running helper that is using the copy noted in a state folder (its process id), or null. */
function ownerIn(stateDir) {
  try {
    const pid = Number.parseInt(readFileSync(path.join(stateDir, 'owner'), 'utf8'), 10);
    return alive(pid) ? pid : null;
  } catch {
    return null;
  }
}

// The folders in the cache, and what to call them. Everything but the settings and the results.
const CACHE_PARTS = [
  ['repos', 'copies of repositories with their builds'],
  ['extractors', 'SubVerso extractors'],
  ['work', 'scratch files'], ['state', 'scratch files'], ['home', 'scratch files'], ['tmp', 'scratch files'],
];

/**
 * Remove what the helper keeps on disk: the copies of repositories with their builds, the
 * SubVerso extractors, scratch files, and the Lean versions it installed itself. The settings
 * stay, and so do the results of earlier runs unless `results` is set.
 * Resolves to `{removed: [{what, bytes}], bytes, freed, toolchains}`: `bytes` is what `du`
 * counted, `freed` how much free space the disk gained (or null when the system doesn't say).
 */
export async function cleanCache(cacheDir, { results = false, force = false, buildsDir = null } = {}) {
  const dir = path.resolve(cacheDir || defaultCacheDir());
  const dirs = [...new Set([dir, path.resolve(buildsDir || dir)])];
  const { config, update } = loadConfig(dir);
  const users = [...new Set(dirs.flatMap((at) => entries(path.join(at, 'state')).map((name) => ownerIn(path.join(at, 'state', name)))))]
    .filter((pid) => pid !== null && pid !== process.pid);
  if (users.length && !force) {
    throw new Error(`A helper is running and using these files (process ${users.join(', ')}). Stop it first, which removes the builds, or pass --force.`);
  }
  const before = freeBytes(dir);
  const removed = [];
  const parts = dirs.flatMap((at) => CACHE_PARTS.map(([name, what]) => [path.join(at, name), what]));
  for (const [target, what] of [...parts, ...(results ? [[path.join(dir, 'data'), 'results of earlier runs']] : [])]) {
    if (!kind(target)) continue;
    const bytes = holdsFiles(target) ? await sizeOf(target) : 0;
    rmSync(target, GONE);
    if (!bytes) continue; // an empty folder: gone, and not worth a mention
    const same = removed.find((entry) => entry.what === what);
    if (same) same.bytes += bytes; else removed.push({ what, bytes });
  }
  const toolchains = [];
  const tried = [...config.toolchains];
  for (const name of tried) {
    if ((await run('elan', ['toolchain', 'uninstall', name])).code === 0) toolchains.push(name);
  }
  // (Those installed by a helper meanwhile stay noted.)
  update((settings) => { settings.toolchains = settings.toolchains.filter((name) => !tried.includes(name)); });
  const after = freeBytes(dir);
  return {
    dir, removed, toolchains,
    bytes: removed.reduce((sum, entry) => sum + entry.bytes, 0),
    freed: before === null || after === null ? null : Math.max(0, after - before),
  };
}

// ---------------------------------------------------------------------------------------------
// The helper itself.

/**
 * @param {object} options `{cacheDir, buildsDir, jobs, subverso, subversoRev, cloneBase, sandbox, proxyAllowTarget (tests),
 *   keepBuilds, tidyMinutes, copies, fetchTimeout (`--fetch-timeout`, minutes), linkedBuilds (false: `--commits-only`),
 *   proxyPortFallback (`--proxy-port-fallback`), settingsLockWaitMs (how long a change of the settings waits for
 *   another's), lake (tests), log}`
 * @returns `{config, updateConfig, currentLink, allow, link, sharesBuilds, start, status, fileState, readData, handle, sandbox, live, relay, idle, shutdown}`.
 *   `config` is the helper's view of its settings, to be read only; `updateConfig(mutate)` changes
 *   them (see `loadConfig`).
 *   `status`, `fileState` and `readData` take, last, whose view is asked for: `{pr, side}` as
 *   `start` does (see `contextOf`); without it, the commit's own.
 *   `detectSandbox` stands in for the check of what this system can confine a command with (the
 *   tests give its answer).
 */
export function createHelper(options = {}) {
  const cacheDir = path.resolve(options.cacheDir || defaultCacheDir());
  // Where repositories' copies, their builds and scratch files go: the large, short-lived part.
  // In the cache folder unless another place suits it better (a codespace's temporary disk).
  const buildsDir = path.resolve(options.buildsDir || cacheDir);
  // (Checked before anything is written.)
  const cloneBase = (options.cloneBase || DEFAULT_CLONE_BASE).replace(/\/*$/, '/');
  // (git puts the repository's path, and then its own, after the base: after a query or a
  // fragment they are no longer a path, and nothing is found there.)
  if ((() => { try { const parsed = new URL(cloneBase); return Boolean(parsed.search || parsed.hash); } catch { return false; } })()) {
    throw new Error('--clone-base takes a URL without a query or fragment: the repository\'s path goes at its end');
  }
  const { config, update: updateConfig, current: currentConfig } = loadConfig(cacheDir, { lockWaitMs: options.settingsLockWaitMs });
  const print = options.log || ((message) => console.log(`[${new Date().toTimeString().slice(0, 8)}] ${message}`));
  const log = (message) => print(printable(message));
  const poolSize = Math.max(1, Number(options.jobs) || Math.min(4, Math.ceil(availableParallelism() / 2)));
  const subverso = options.subverso || DEFAULT_SUBVERSO;
  const subversoRev = options.subversoRev || DEFAULT_SUBVERSO_REV;
  const keepBuilds = Boolean(options.keepBuilds);
  const tidyMinutes = options.tidyMinutes === undefined ? DEFAULT_TIDY_MINUTES : Number(options.tidyMinutes);
  if (!Number.isFinite(tidyMinutes) || tidyMinutes < 0) throw new Error('The time to keep a build is a number of minutes, 0 or more');
  const fetchMinutes = options.fetchTimeout === undefined || options.fetchTimeout === null ? DEFAULT_FETCH_MINUTES : Number(options.fetchTimeout);
  if (!Number.isFinite(fetchMinutes) || fetchMinutes <= 0) throw new Error('The time fetching dependencies may take is a number of minutes, more than 0');
  const maxCopies = options.copies === undefined || options.copies === null ? DEFAULT_COPIES : Number(options.copies);
  if (!Number.isInteger(maxCopies) || maxCopies < 1) throw new Error('The number of copies kept of a repository is a whole number, 1 or more');
  // 'seatbelt' or 'bwrap' when commands can be confined, 'none' when this system can't (then
  // nothing of a project is run), 'off' when asked not to.
  const sandboxWanted = options.sandbox !== false;
  let sandboxState = sandboxWanted ? 'checking' : 'off';
  const sandboxKind = sandboxWanted
    ? Promise.resolve().then(() => (options.detectSandbox || detectSandbox)()).catch(() => null).then((answer) => {
      // Anything but a sandbox `untrusted` knows how to use is no sandbox, and so is a check
      // that failed.
      const found = answer === 'seatbelt' || answer === 'bwrap' ? answer : null;
      sandboxState = found || 'none';
      return found;
    })
    : Promise.resolve(null);

  // Lean in codespaces instead of here (see codespaces.mjs, whose `createCodespaces` is passed in).
  const keepCodespaces = Boolean(options.keepCodespaces);
  const remote = options.codespaces
    ? options.codespaces({
      config, update: updateConfig, run, log, gh: options.gh, sandbox: sandboxWanted, keep: keepCodespaces, recordsDir: path.join(cacheDir, 'codespaces'),
      remotePort: options.remotePort, cloneBase: options.cloneBase, pollMs: options.pollMs, keepAliveMs: options.keepAliveMs, retryMs: options.retryMs,
      machine: options.machine, copies: options.copies,
    })
    : null;

  // Repositories that run on this machine even so (`--here`): ones a codespace cannot serve.
  const here = new Set(options.here || []);
  const away = (repo) => Boolean(remote) && !here.has(repo);

  const repoQueues = new Map(); // repo → promise of its last job (one checkout per repository)
  const latestJob = new Map(); // repo@sha in a context → the job last started for that commit there
  const fileStates = new Map(); // repo@sha:path in a context → {state: 'queued' | 'running' | 'error', error}
  const extractorBuilds = new Map(); // directory → promise of the extractor binary
  let oldExtractorsGone = false; // whether extractors kept in an earlier way were removed
  let oldExtractorsRemoval = Promise.resolve(); // their deletion, once they were moved aside

  const repoDir = (repo) => path.join(buildsDir, 'repos', ...repo.split('/'));
  // Scratch folders, one per run, named after this process so that a later helper can tell
  // which ones were left behind.
  const workRoot = path.join(buildsDir, 'work');
  const scratchDir = (label) => ownDir(path.join(workRoot, `${process.pid}-${label}`));

  // Whose code a run executes, and so which copy it may use and who may see what it gives.
  //
  // A run executes the project's code in a copy of the repository, and that code can leave files
  // there (a build, a package) that later runs in the copy load: whatever ran in a copy can shape
  // the results of every later run in it. So a copy belongs to one context, and so does every
  // result made in it:
  //  - `pr:N`, the head side of pull request N. Its commits share a copy, and its results are
  //    shown only on pull request N: whoever controls that pull request can shape them, also
  //    the ones for a commit that is not theirs (a pull request's head can be moved to any
  //    commit, another pull request's head for one).
  //  - `commit:<sha>`, for everything else: the base side of a pull request, a commit outside
  //    any, a side the page did not name. Only that commit's code ever runs in the copy, so the
  //    results depend on the commit alone, and anyone reading that commit may be shown them.
  // There is no context shared by different commits other than a pull request's: a base is the
  // tip of a branch, which need not be one its repository's owners alone control.
  const contextOf = ({ sha, pr = null, side = null }) => (side === 'head' && pr ? `pr:${pr}` : `commit:${sha}`);
  const describe = (context) => (context.startsWith('pr:') ? `pull request #${context.slice(3)}` : `commit ${context.slice(7, 17)}`);

  // Results are kept by data format, so a newer helper never serves an older format, and by
  // context. The folder is not the one earlier versions wrote to (`v2/owner/repo/commit/…`, one
  // result per commit whichever copy made it): those results may have been shaped by another
  // pull request's code, and are never read again.
  const dataFile = (repo, context, sha, file) => path.join(cacheDir, 'data', `v${DATA_FORMAT_VERSION}-contexts`, ...repo.split('/'),
    context.startsWith('pr:') ? `pr-${context.slice(3)}` : 'commit', sha, `${file}.json`);
  /**
   * The result to show in a context for a file of a commit, or null: the commit's own (made
   * where only that commit's code ran, so good for every reader of the commit), else the one
   * made in that context. Never one made in another pull request's.
   */
  const resultFile = (repo, context, sha, file) => [...new Set([`commit:${sha}`, context])]
    .map((made) => dataFile(repo, made, sha, file)).find((target) => existsSync(target)) || null;
  const jobKey = (repo, context, sha) => `${repo}@${sha}\0${context}`;
  const fileKey = (repo, context, sha, file) => `${jobKey(repo, context, sha)}\0${file}`;

  function allow(repo) {
    if (!isRepo(repo)) throw new Error(`Not a repository name: ${repo}`);
    const added = updateConfig((settings) => {
      if (settings.allow.includes(repo)) return false;
      settings.allow.push(repo);
      return true;
    });
    if (added) log(`Allowed ${repo}`);
  }

  /**
   * Use an existing checkout as the source of a repository's commits and, unless `commitsOnly`,
   * of its dependencies (see `ensureRepo`, `linkedPackages`). Both are remembered, together, as
   * asked: linking again sets the mode anew, so `--link` without `--commits-only` is what lifts
   * the restriction.
   */
  function link(repo, checkout, { commitsOnly = options.linkedBuilds === false } = {}) {
    if (!isRepo(repo)) throw new Error(`Not a repository name: ${repo}`);
    const resolved = path.resolve(checkout);
    if (!existsSync(path.join(resolved, '.git'))) throw new Error(`${resolved} is not a git checkout`);
    updateConfig((settings) => { settings.links[repo] = { path: resolved, mode: commitsOnly ? 'commits-only' : 'builds' }; });
  }
  // Started with `--commits-only`: every linked repository is restricted, and stays so after
  // the next start without it, until it is linked again (above).
  if (options.linkedBuilds === false) {
    updateConfig((settings) => { for (const record of Object.values(settings.links)) record.mode = 'commits-only'; });
  }
  /**
   * How `repo` is linked, as the settings say now (`{path, mode}`), or null. Read from the file
   * each time: a command run beside this helper (`--commits-only --link`, or `--link` to
   * another checkout) may have changed it since this helper last looked. A run reads it once,
   * and uses that path and mode throughout (see `ensureRepo`). This helper started with
   * `--commits-only` takes only commits, whatever the settings say.
   */
  const currentLink = (repo) => {
    const settings = currentConfig();
    const record = settings && settings.links[repo];
    if (!record) return null;
    return { path: record.path, mode: options.linkedBuilds === false ? 'commits-only' : record.mode };
  };
  /** Whether a run of `repo` would take dependencies from its linked checkout now. */
  const sharesBuilds = (repo) => {
    const record = currentLink(repo);
    return Boolean(record) && record.mode === 'builds';
  };

  // --- Keeping little on disk ----------------------------------------------------------------
  // A copy of a repository holds its build: about 10 GB when it uses Mathlib. There are at most
  // `maxCopies` of a repository (see `ensureRepo`). They are only needed to run Lean again, so
  // they go once the repository has not been used for a while, and when the helper stops. What
  // stays is the results, some hundred kilobytes for each Lean file.

  const active = new Map(); // repo → runs queued or under way, and sessions of Lean's server
  let stopping = false;
  const tidyTimers = new Map(); // repo → the timer that will remove its copies
  const owned = new Set(); // repositories whose copies this helper is using

  /** Note that this helper is the one using a repository's copies. */
  function claim(repo) {
    mkdirSync(stateDirOf(buildsDir, repo), { recursive: true });
    writeFileSync(path.join(stateDirOf(buildsDir, repo), 'owner'), `${process.pid}\n`);
    owned.add(repo);
  }

  const removing = (repo) => {
    const count = isRealDir(repoDir(repo)) ? entries(repoDir(repo)).length : 1;
    return count > 1 ? `Removing the ${count} copies of ${repo} and their builds` : `Removing the copy of ${repo} and its build`;
  };

  /** Remove every copy of a repository with its build, and what was noted about them. */
  function forgetCopy(repo, why) {
    const dir = repoDir(repo);
    if (why && kind(dir)) log(`${removing(repo)} (${why}). The results stay.`);
    rmSync(dir, GONE);
    try { rmdirSync(path.dirname(dir)); } catch { /* other repositories of that owner are there */ }
    rmSync(stateDirOf(buildsDir, repo), GONE);
    owned.delete(repo);
  }

  /** The same without holding up requests: the copies are moved aside at once, then deleted. */
  async function discardCopy(repo, why) {
    const dir = repoDir(repo);
    let aside = null;
    if (kind(dir)) {
      log(`${removing(repo)} (${why}). The results stay.`);
      aside = path.join(scratchDir('gone'), randomBytes(6).toString('hex'));
      try { renameSync(dir, aside); } catch { aside = null; }
    }
    forgetCopy(repo);
    if (aside) await rm(aside, GONE);
  }

  /**
   * Remove one copy of a repository (the folder `id` in the repository's), with what was noted
   * for it alone. The caller takes it off the list of copies first (see `ensureRepo`).
   */
  async function dropCopy(repo, id, why) {
    // (Lean's server for the infoview stops first, if it runs there.)
    live.leave(repo, id);
    const dir = path.join(repoDir(repo), id);
    if (why && kind(dir)) log(`Removing a copy of ${repo} and its build (${why}). The results stay.`);
    let aside = path.join(scratchDir('gone'), randomBytes(6).toString('hex'));
    try { renameSync(dir, aside); } catch { aside = null; }
    if (/^[0-9a-f]{12}$/.test(id)) rmSync(path.join(stateDirOf(buildsDir, repo), id), GONE);
    if (aside) await rm(aside, GONE); else rmSync(dir, GONE);
  }

  /** Once nothing is queued for a repository: remove its copies when it stays unused. */
  function tidyWhenIdle(repo) {
    clearTimeout(tidyTimers.get(repo));
    tidyTimers.delete(repo);
    if (stopping || (away(repo) ? keepCodespaces : keepBuilds)) return;
    const why = tidyMinutes ? `not used for ${tidyMinutes} minute${tidyMinutes === 1 ? '' : 's'}` : 'its run is over';
    const discard = () => {
      tidyTimers.delete(repo);
      // Queued like a run, so a run started meanwhile waits for it and then makes a fresh copy.
      // With Lean in a codespace there is no copy here: the codespace is what is stopped.
      const previous = repoQueues.get(repo) || Promise.resolve();
      repoQueues.set(repo, previous
        .then(() => (active.get(repo) ? null : (away(repo) ? remote.rest(repo, why) : discardCopy(repo, why))))
        .catch((error) => log(`${away(repo) ? 'The codespace' : 'The copy'} of ${repo} could not be ${away(repo) ? 'stopped' : 'removed'}: ${error.message}`)));
    };
    if (tidyMinutes === 0) { discard(); return; }
    const timer = setTimeout(discard, tidyMinutes * 60 * 1000);
    timer.unref();
    tidyTimers.set(repo, timer);
  }

  /** At start: remove what earlier helpers left and no running helper is using. */
  function sweep() {
    // What cannot be removed now (a program still at work there) is left for the next start: it
    // must not keep this helper from starting.
    const attempt = (what, act) => {
      try { act(); } catch (error) { log(`${what} could not be removed now (${error.code || error.message}); the next start tries again`); }
    };
    for (const name of entries(workRoot)) {
      if (!alive(Number.parseInt(name, 10))) attempt('A scratch folder', () => rmSync(path.join(workRoot, name), GONE));
    }
    // Scratch folders of earlier versions, which kept them between runs.
    for (const name of ['home', 'tmp']) attempt('A scratch folder', () => rmSync(path.join(cacheDir, name), GONE));
    if (keepBuilds) return;
    const repos = path.join(buildsDir, 'repos');
    for (const owner of entries(repos)) {
      for (const name of entries(path.join(repos, owner))) {
        const repo = `${owner}/${name}`;
        if (isRepo(repo) && ownerIn(stateDirOf(buildsDir, repo)) === null) attempt(`The copy of ${repo}`, () => forgetCopy(repo, 'no running helper is using it'));
      }
      try { rmdirSync(path.join(repos, owner)); } catch { /* still in use */ }
    }
  }

  /** Stop what is running, and remove what only a running helper needs. */
  function shutdown() {
    stopping = true;
    live.shutdown();
    if (relay) relay.shutdown();
    for (const timer of tidyTimers.values()) clearTimeout(timer);
    tidyTimers.clear();
    stopCommands();
    // (At once, so that its socket is gone when the helper is. One that is still starting
    // is closed when it has.)
    if (fetchProxyOpen) fetchProxyOpen.close();
    else if (fetchProxyStarted) fetchProxyStarted.then((proxy) => proxy.close(), () => {});
    fetchProxyStarted = null;
    fetchProxyOpen = null;
    if (remote) remote.shutdown();
    // (Whatever cannot be removed now, the next helper removes when it starts.)
    if (!keepBuilds) for (const repo of [...owned]) { try { forgetCopy(repo, 'the helper is stopping'); } catch { /* next start */ } }
    for (const name of entries(workRoot)) {
      if (name.startsWith(`${process.pid}-`)) { try { rmSync(path.join(workRoot, name), GONE); } catch { /* next start */ } }
    }
  }

  /** Resolves once nothing is queued or running. */
  async function idle() {
    for (;;) {
      const pending = [...repoQueues.values()];
      await Promise.all(pending);
      const now = [...repoQueues.values()];
      if (now.length === pending.length && now.every((promise, i) => promise === pending[i])) break;
    }
    await oldExtractorsRemoval;
  }

  /**
   * Free disk space for the copy `keep` of a repository: while `measure()` (the free bytes, or
   * null when the system doesn't say) is under `needed`, the repository's other copies are
   * removed, the one used longest ago first. Resolves to what `measure` says in the end.
   */
  async function makeRoom(repo, keep, needed, measure) {
    let free = measure();
    const copies = notedCopies(repo);
    while (free !== null && free < needed && copies.some((copy) => copy.id !== keep)) {
      const last = copies.splice(copies.findLastIndex((copy) => copy.id !== keep), 1)[0];
      noteCopies(repo, copies);
      await dropCopy(repo, last.id, `the disk has ${formatBytes(free)} free, and this run needs more`);
      free = measure();
    }
    return free;
  }

  // --- Preparing a checkout ------------------------------------------------------------------

  const depsStamp = (root) => sha256(['lean-toolchain', 'lake-manifest.json', 'lakefile.lean', 'lakefile.toml']
    .map((name) => { try { return readFileSync(path.join(root, name), 'utf8'); } catch { return ''; } }).join('\0'));
  // Which dependencies a project was last prepared for in one copy (the folder `copy`).
  const stampFile = (repo, copy, rootDir) => path.join(stateDirOf(buildsDir, repo), copy, `${sha256(rootDir === '.' ? '' : rootDir).slice(0, 32)}.deps`);
  const writeStamp = (repo, copy, rootDir, stamp) => {
    mkdirSync(path.dirname(stampFile(repo, copy, rootDir)), { recursive: true });
    writeFileSync(stampFile(repo, copy, rootDir), stamp);
  };

  // The copies of a repository: folders with random names in the repository's folder, each for
  // one context (see `contextOf`). Which is whose is noted outside them (in the state folder),
  // where a project's code cannot write: `[{context, id, shared}]`, the one used last first.
  // `shared`: whether dependencies were taken into it from a linked checkout (see
  // `linkedPackages`); a copy noted before that was noted says nothing.
  const copiesNote = (repo) => path.join(stateDirOf(buildsDir, repo), 'copies.json');
  // The copies made by this helper in which none of the project's code has run yet.
  const untouched = new Set();
  function notedCopies(repo) {
    let noted = null;
    try { noted = JSON.parse(readFileSync(copiesNote(repo), 'utf8')); } catch { /* none yet */ }
    const copies = [];
    for (const copy of Array.isArray(noted) ? noted : []) {
      if (!copy || typeof copy.context !== 'string' || !/^(?:pr:[1-9][0-9]*|commit:[0-9a-f]{40})$/.test(copy.context) || !/^[0-9a-f]{12}$/.test(copy.id)) continue;
      if (copies.some((other) => other.id === copy.id || other.context === copy.context)) continue;
      const dir = path.join(repoDir(repo), copy.id);
      if (isRealDir(dir) && isRealDir(path.join(dir, '.git'))) copies.push({ context: copy.context, id: copy.id, ...(typeof copy.shared === 'boolean' ? { shared: copy.shared } : {}) });
    }
    return copies;
  }
  const noteCopies = (repo, copies) => {
    mkdirSync(stateDirOf(buildsDir, repo), { recursive: true });
    writeFileSync(copiesNote(repo), JSON.stringify(copies));
  };
  /**
   * Whether a copy may hold what was taken from a linked checkout: it was noted to, or it was
   * made before that was noted, for a repository that is linked (`link`, as the run read it).
   */
  const mayHoldShared = (copy, link) => copy.shared === true || (copy.shared === undefined && Boolean(link));

  /**
   * The copy a run may use: the one of its context (see `contextOf`), made if there is none.
   * At most `maxCopies` are kept of a repository; to stay within that, the ones used longest ago
   * go. Runs on one repository come one after another (`repoQueues`), so no copy is removed
   * while a run is using it.
   */
  async function ensureRepo(job, workDir) {
    const { repo, context } = job;
    // The link, path and mode together, as the settings say now: what this run uses throughout,
    // to choose its copy, fetch its commit and take dependencies. (Read once: a change made
    // meanwhile is for the next run.)
    job.link = currentLink(repo);
    const shares = Boolean(job.link) && job.link.mode === 'builds';
    const root = repoDir(repo);
    let copies = isRealDir(root) ? notedCopies(repo) : [];
    if (!copies.length) {
      // Nothing usable is there (or something else is, where the copies should be): start again.
      forgetCopy(repo);
    } else {
      // What is there without being noted (a copy whose making or removal was cut short) goes.
      for (const name of entries(root)) if (!copies.some((copy) => copy.id === name)) await dropCopy(repo, name);
    }
    claim(repo);
    let found = copies.find((copy) => copy.context === context);
    copies = copies.filter((copy) => copy !== found);
    // A run that takes nothing from the linked checkout but its commits (`--commits-only`)
    // does not use a copy that may hold that checkout's dependencies, with their builds: those
    // stay in a copy for as long as it is kept (`--keep-builds`). It gets a new one.
    if (found && !shares && mayHoldShared(found, job.link)) {
      noteCopies(repo, copies);
      await dropCopy(repo, found.id, 'it may hold dependencies taken from the linked checkout, and runs of this repository now take only its commits (--commits-only)');
      found = null;
    }
    while (copies.length > maxCopies - 1) {
      const last = copies.pop();
      noteCopies(repo, [...(found ? [found] : []), ...copies]);
      await dropCopy(repo, last.id, `it ran the code of ${describe(last.context)}, and ${maxCopies === 1 ? 'this run is for' : `room is needed for that of`} ${describe(context)}`);
    }
    if (found) {
      noteCopies(repo, [found, ...copies]);
      job.copy = found.id;
      return path.join(root, found.id);
    }
    // A new copy, in a folder of its own: a program that other code left running, which can
    // write only where that code could, has no way into it.
    noteCopies(repo, copies);
    job.copy = randomBytes(6).toString('hex');
    const dir = path.join(root, job.copy);
    // Built in a staging directory, so an interrupted first run is not taken for a finished one.
    const staging = path.join(workDir, 'clone');
    mkdirSync(root, { recursive: true });
    const linked = job.link && job.link.path;
    const source = cloneSource(job.repo);
    if (linked && existsSync(path.join(linked, '.git'))) {
      // The project's code can read its copy, and send what it reads out while dependencies
      // are fetched. So the copy takes from a linked checkout only what is normally public: the
      // commit being read (fetched alone, in `checkout`), and later those of its dependencies
      // that the commit's manifest names and that are as the manifest says (`linkedPackages`).
      // Not the checkout's other branches, stashes or history, nor its own build
      // (`.lake/build`), which holds whatever was ever built there, work not yet published
      // included. (`--template=`: nor what the user has git put into every new repository.)
      job.say(`Starting from ${linked}`);
      await must('git', ['init', '--quiet', '--template=', staging]);
      // (The repository's own URL, as a copy cloned without a link has it: not the checkout's
      // origin, whose URL may carry a password or token, in its user part or its query. Fetches
      // from there use that URL, read from the checkout each time and given to git on its
      // command line, never written in the copy; see `checkout`.)
      await must('git', ['-C', staging, 'remote', 'add', 'origin', source.kept]);
    } else {
      // (By the URL without credentials, which is what the copy keeps: git is given them apart.)
      job.say(`Cloning ${source.kept}`);
      await must('git', ['-c', 'core.logAllRefUpdates=false', 'clone', '--quiet', '--filter=blob:none', '--no-checkout', '--config', 'core.logAllRefUpdates=false', source.kept, staging],
        source.env ? { env: source.env } : undefined);
    }
    renameSync(staging, dir);
    noteCopies(repo, [{ context, id: job.copy, shared: false }, ...copies]);
    // (No code of the project has run in it yet: see `ensureDependencies`.)
    untouched.add(job.copy);
    return dir;
  }

  /**
   * Where a repository is cloned and fetched from (`--clone-base`): `url`, which may carry
   * credentials (`https://<user>:<token>@host/`), `kept`, the same without them (see
   * `withoutCredentials`), which is the URL a copy keeps as its `origin`, and `env`, null when
   * the two are the same. Otherwise `env` is the environment for each git command that may
   * reach the copy's `origin`: it has git take `url` for `kept` (`url.<url>.insteadOf`), also
   * in a command that git starts itself (the fetch of a missing file in a copy cloned without
   * them). So the credentials are given to git there and never written in the copy, where
   * the project's code reads. Nor anywhere else: no credential helper is asked, which would
   * keep them (in the macOS keychain, say) once they had worked. (In the environment, not with
   * `-c` on the command line: a token can hold an `=`, which ends the name of a setting there.)
   */
  function cloneSource(repo) {
    const url = `${cloneBase}${repo}.git`;
    const kept = withoutCredentials(url);
    if (kept === url) return { url, kept, env: null };
    const count = Number.parseInt(process.env.GIT_CONFIG_COUNT, 10) || 0;
    const settings = [[`url.${url}.insteadOf`, kept], ['credential.helper', '']];
    return {
      url, kept,
      env: {
        ...process.env, GIT_TERMINAL_PROMPT: '0', GIT_CONFIG_COUNT: String(count + settings.length),
        ...Object.fromEntries(settings.flatMap(([key, value], i) => [[`GIT_CONFIG_KEY_${count + i}`, key], [`GIT_CONFIG_VALUE_${count + i}`, value]])),
      },
    };
  }

  /** The URL of the `origin` of the checkout a run is linked to, or null (not linked, or no such remote). */
  async function linkedOrigin(job) {
    const linked = job.link && job.link.path;
    if (!linked || !existsSync(path.join(linked, '.git'))) return null;
    const origin = await run('git', ['-C', linked, 'remote', 'get-url', 'origin']);
    return origin.code === 0 && origin.stdout.trim() ? origin.stdout.trim() : null;
  }

  /**
   * Take a project's dependencies from a linked checkout, for a copy that has none yet: those
   * that pass the checks below, with their builds. Lake fetches the others, as without a link.
   * `root` is the project in the copy, `rootDir` its place in the repository. Returns whether
   * the project is now prepared as it is in the checkout (nothing left to fetch).
   *
   * This is what `--link` is for: a project's dependencies with their builds are gigabytes
   * (Mathlib's alone some 6), and without them a link only saves cloning the repository. It
   * is also what the project's code can then read, and send out while the rest is fetched. So
   * a package is taken only where that is, as far as can be told, what anyone can fetch:
   *  - the manifest of the commit being read names it, with a commit, and the package in the
   *    checkout is at that commit, from the remote the manifest names. (A package of another
   *    branch that is still lying there is never looked at.) Whoever wrote the manifest knew
   *    that commit's name already;
   *  - nothing in it is changed or added without being committed, no branch of it has commits
   *    its remote does not have, and nothing is stashed: someone works in a package that has
   *    any of these, and its build may hold that work;
   *  - of its git folder nothing is copied. The copy gets a new one holding that one commit,
   *    fetched from the package (no history, no other branch, no stash, no reflog), and
   *    settings of its own: the remote's URL as the manifest names it, without a password or
   *    token, and nothing else of the package's settings or hooks (its own URL, which may
   *    carry the reader's token, is only compared). That is all Lake asks of it: a commit checked out
   *    that is the manifest's, and a remote (tried with Lake 4.37: it fetches nothing then);
   *  - its files are checked out from that commit, not copied: what is ignored or untracked
   *    in the package stays there. The one thing copied is its build (`.lake/build`).
   * What is left: a build is not checked against its sources here. Lake does that when it
   * uses one (by the sources' content, not their dates: tried by changing a file), so a stale
   * build is not used, but one left from work since undone can still be read. A build also
   * names the folder it was made in. And a dependency that only some may fetch is as readable
   * as a public one, to a pull request whose author could not fetch it. `--commits-only`
   * takes none of this.
   * Only for a copy made by this run, before any of the project's code has run in it (see
   * `ensureDependencies`): no program left running by earlier code can then be waiting there.
   */
  async function linkedPackages(linked, root, rootDir, job, workDir) {
    const from = path.join(linked, rootDir, '.lake', 'packages');
    // (The folders themselves, where they are expected: not links to somewhere else.)
    if (!isRealDir(from) || realOrSame(from) !== path.join(realOrSame(linked), rootDir, '.lake', 'packages')) return false;
    const placed = () => realOrSame(root) === path.join(job.dir, rootDir) && !kind(path.join(root, '.lake'));
    if (!placed()) return false;
    // The packages are put together in a folder of this run, where no code of the project
    // can write, and moved into the copy at the end, in one step. Not made in the copy, and
    // not without looking again before the move: this runs outside the sandbox. (The copy is
    // a new one, in which nothing of the project has run yet, so nothing should be there to
    // change it meanwhile; the look and the move are for what is not foreseen.)
    const staged = path.join(ownDir(path.join(workDir, 'linked')), '.lake');
    rmSync(staged, GONE);
    const manifestFile = path.join(root, 'lake-manifest.json');
    const stat = kind(manifestFile);
    if (!stat || !stat.isFile() || stat.size > 1024 * 1024) return false;
    const wanted = manifestPackages(readFileSync(manifestFile, 'utf8'));
    if (!wanted) return false;
    const skip = (name, why) => log(`${job.repo}@${job.sha.slice(0, 7)}: ${name} is not taken from the linked checkout: ${why}`);
    // (Nothing is fetched for the package, and nothing written in it, by looking at it.)
    const env = { ...process.env, GIT_TERMINAL_PROMPT: '0', GIT_NO_LAZY_FETCH: '1', GIT_OPTIONAL_LOCKS: '0' };
    const quiet = ['-c', 'core.hooksPath=/dev/null', '-c', 'core.fsmonitor=false'];
    const taken = [];
    for (const { name, url, rev } of wanted) {
      const source = path.join(from, name);
      if (!kind(source)) continue; // not there: Lake fetches it
      const ask = async (...args) => { const result = await run('git', ['-C', source, ...quiet, ...args], { env }); return result.code === 0 ? result.stdout.trim() : null; };
      const why = await (async () => {
        if (!isRealDir(source) || !isRealDir(path.join(source, '.git'))) return 'it is not a git checkout of its own';
        const head = await ask('rev-parse', '--verify', '--quiet', 'HEAD^{commit}');
        if (head !== rev) return `it is at ${head ? head.slice(0, 10) : 'no commit'}, and the manifest names ${rev.slice(0, 10)}`;
        // (The URL as it is written there: `remote get-url` would apply the user's rewrites.)
        const origin = await ask('config', '--get', 'remote.origin.url');
        if (!origin || withoutCredentials(origin) !== withoutCredentials(url)) return 'its remote is not the one the manifest names';
        // (Lake's output folder of old, `build`, is found untracked in packages that have
        // been there a long time. It is not taken, and it says nothing about the sources.)
        const changes = await ask('status', '--porcelain', '--untracked-files=normal');
        if (changes === null || changes.split('\n').some((line) => line && line !== '?? build/')) return 'it has changes that are not committed';
        if (await ask('rev-list', '--max-count=1', '--branches', '--not', '--remotes') !== '') return 'it has commits that are not on its remote';
        if (await ask('rev-parse', '--verify', '--quiet', 'refs/stash') !== null) return 'it has stashed changes';
        return null;
      })();
      if (why) { skip(name, why); continue; }
      if (!taken.length) job.say(`Taking dependencies from ${linked} (shares disk space where it can)`);
      const target = path.join(staged, 'packages', name);
      mkdirSync(target, { recursive: true });
      const git = ['-C', target, ...quiet, '-c', 'core.logAllRefUpdates=false'];
      const made = (await run('git', ['init', '--quiet', '--template=', target])).code === 0
        && (await run('git', [...git, 'fetch', '--quiet', '--no-tags', '--depth', '1', source, rev], { env })).code === 0
        && (await run('git', [...git, 'checkout', '--quiet', '--detach', rev])).code === 0
        && (await run('git', [...git, 'remote', 'add', 'origin', withoutCredentials(url)])).code === 0;
      if (!made) { rmSync(target, GONE); skip(name, 'its commit could not be read'); continue; }
      // (A fetch notes where it fetched from: the checkout's path.)
      rmSync(path.join(target, '.git', 'FETCH_HEAD'), { force: true });
      const build = path.join(source, '.lake', 'build');
      if (isRealDir(path.join(source, '.lake')) && isRealDir(build) && !kind(path.join(target, '.lake'))) {
        mkdirSync(path.join(target, '.lake'));
        await cloneTree(build, path.join(target, '.lake', 'build'));
      }
      taken.push(name);
    }
    for (const name of entries(from).filter((entry) => !wanted.some((one) => one.name === entry) && isRealDir(path.join(from, entry)))) {
      skip(name, 'the manifest does not name it');
    }
    if (!taken.length) return false;
    // Into the copy, if the place is still the copy's and still free. (Moving a folder onto
    // a link or a file fails, and so does moving it onto a folder with anything in it: what
    // appeared there meanwhile is neither followed nor written into.)
    // (Noted before the move: a copy noted to hold them that does not is only made anew.)
    noteCopies(job.repo, notedCopies(job.repo).map((copy) => (copy.id === job.copy ? { ...copy, shared: true } : copy)));
    try {
      if (!placed()) throw new Error('something is there now');
      renameSync(staged, path.join(root, '.lake'));
    } catch (error) {
      rmSync(staged, GONE);
      log(`${job.repo}@${job.sha.slice(0, 7)}: no dependency is taken from the linked checkout: its place in the copy changed while they were prepared (${String(error.code || error.message)})`);
      return false;
    }
    // Prepared, with nothing to fetch, when every package came from the checkout and the
    // project there asks for the same: the same Lean, manifest and lakefile. (With another
    // Lean the builds are of no use, and Mathlib's is downloaded rather than compiled.)
    return wanted.complete && taken.length === wanted.length && depsStamp(path.join(linked, rootDir)) === depsStamp(root);
  }

  async function checkout(dir, job) {
    // (No hooks, whatever the copy's `.git` says: this runs outside the sandbox. And no reflog,
    // which would note the user's git name and email in the copy, where the project's code reads.)
    const git = ['-C', dir, '-c', 'core.hooksPath=/dev/null', '-c', 'core.fsmonitor=false', '-c', 'core.logAllRefUpdates=false'];
    // A copy cloned without the files' contents fetches what it is missing from its `origin`,
    // when asked for a commit it lacks as when checking files out: with the credentials of
    // `--clone-base`, if it has some (see `cloneSource`).
    const source = cloneSource(job.repo);
    const own = source.env ? { env: source.env } : undefined;
    const has = async () => (await run('git', [...git, 'cat-file', '-e', `${job.sha}^{commit}`], own)).code === 0;
    if (!(await has())) {
      job.say(`Fetching ${job.sha.slice(0, 10)}`);
      // From a linked checkout, the commit alone, without its history (see `ensureRepo`); then
      // from the checkout's origin, by its own URL, with whatever credentials that carries.
      const linked = job.link && job.link.path;
      const shallow = linked ? ['--no-tags', '--depth', '1'] : [];
      if (linked && existsSync(path.join(linked, '.git'))) await run('git', [...git, 'fetch', '--quiet', ...shallow, linked, job.sha]);
      const origin = (await linkedOrigin(job)) || 'origin';
      // (A URL with credentials in it is not noted in the copy even for a moment: a fetch
      // writes where it fetched from to `FETCH_HEAD`, which the project's code can read. The
      // copy's own `origin` is fetched from with those of `--clone-base`.)
      const via = origin === 'origin' ? own : undefined;
      const unnoted = withoutCredentials(origin) === origin && !via ? [] : ['--no-write-fetch-head'];
      if (!(await has())) await run('git', [...git, 'fetch', '--quiet', ...unnoted, ...shallow, origin, job.sha], via);
      if (!(await has()) && job.pr) await run('git', [...git, 'fetch', '--quiet', ...unnoted, ...shallow, origin, `pull/${job.pr}/head`], via);
      if (!(await has())) throw new Error(`Commit ${job.sha.slice(0, 10)} was not found in ${job.repo}`);
      // (A fetch notes where it fetched from, here the checkout's path, with the user's name in
      // it: nothing the project's code needs to read.)
      rmSync(path.join(dir, '.git', 'FETCH_HEAD'), { force: true });
    }
    await must('git', [...git, 'checkout', '--quiet', '--force', '--detach', job.sha], own);
  }

  // --- Running a project's code --------------------------------------------------------------

  // The proxy that the fetching of dependencies goes through on macOS: started when first
  // needed, and kept until the helper stops. (`proxyAllowTarget` is an option of
  // `createHelper` for tests only: a target the proxy lets through whatever it is. There is
  // no command-line option for it.)
  // It listens on a socket file, which is all the sandbox then lets the code connect to. A
  // git older than 2.47 or a curl older than 7.84 cannot go through one. Then fetching is
  // refused, unless the reader asked for a port of this machine instead
  // (`--proxy-port-fallback`), with what that leaves open (see fetch-proxy.mjs, `fetchVia`).
  // (`proxyTcp`, for tests only too, asks for the port whatever tools there are.)
  let fetchProxyStarted = null;
  let fetchProxyOpen = null;
  const fetchProxy = () => {
    if (!fetchProxyStarted) {
      fetchProxyStarted = (async () => {
        const via = await fetchTools();
        if (via.refused) throw new Error(socketRefusal(via.tooOld));
        const tcp = Boolean(options.proxyTcp) || via.tcp;
        if (via.tcp) log(proxyNote(via).trim());
        if (via.noGit) log('No git was found in the developer tools (`xcrun -f git`), and the sandbox can run no other: dependencies that have to be cloned cannot be fetched. `xcode-select --install` installs them.');
        fetchProxyOpen = await startFetchProxy({ tcp, log, allowTarget: options.proxyAllowTarget });
        return fetchProxyOpen;
      })();
      fetchProxyStarted.catch(() => { fetchProxyStarted = null; });
    }
    return fetchProxyStarted;
  };

  // The real `git`, for Lake's own cloning of dependencies: on macOS `/usr/bin/git` is a stub
  // that looks its tool up through files the sandbox hides.
  // (`gitVersion`: what that git says of its version, null when there is none. It decides,
  // with curl's, how the proxy is reached: see `fetchVia`.)
  let gitDirectory = null;
  let gitVersion = null;
  const gitDir = async () => {
    if (gitDirectory === null) {
      const found = process.platform === 'darwin' ? await run('/usr/bin/xcrun', ['-f', 'git']) : { code: 1 };
      const bin = developerToolsBin(found.code === 0 ? path.dirname(found.stdout.trim()) : '');
      if (bin) {
        gitVersion = (await run(path.join(bin, 'git'), ['--version'])).stdout.trim().split('\n')[0] || null;
      }
      gitDirectory = bin;
    }
    return gitDirectory;
  };
  // The tools the fetching step goes through the proxy with, and what follows from their
  // versions. (curl is the system's: the one on the step's `PATH`, which Mathlib's `cache`
  // downloads with.)
  let fetchToolsFound = null;
  const fetchTools = () => {
    if (!fetchToolsFound) {
      fetchToolsFound = (async () => {
        const git = (await gitDir()) ? gitVersion : null;
        const curl = (await run('/usr/bin/curl', ['--version'])).stdout.trim().split('\n')[0];
        return fetchVia({ git, curl, portFallback: options.proxyPortFallback });
      })();
    }
    return fetchToolsFound;
  };

  /**
   * Run a command that executes a project's code: `lake` (which evaluates the lakefile) or the
   * extractor (which elaborates a file). Its environment has none of the helper's own
   * variables, and its home and temporary directories are empty ones in `scratch`, a folder of
   * the run that goes when the run is over. Where the system has a sandbox, it can also read
   * only the Lean toolchain and the paths given, write only where told, and reach the network
   * only when `network` is set. On macOS that is then https to other machines and no more,
   * through a proxy of the helper's that serves the command until it exits; on Linux it is
   * the network as this machine has it, in a sandbox that ends with the command.
   */
  async function untrusted(command, args, options = {}) {
    const { network = false, onLine, drainMs } = options;
    // The step with the network has a deadline whoever asks for it (`--fetch-timeout`).
    const timeoutMs = network && options.timeoutMs === undefined ? fetchMinutes * 60 * 1000 : options.timeoutMs;
    if (!network || !sandboxWanted || (await sandboxKind) !== 'seatbelt') {
      const how = await confined(command, args, options);
      // (On macOS the programs a command started and left running are stopped when it exits,
      // `endGroup`: nothing does that by itself here, and they would go on in the copy, where
      // they can write, while later steps run and read. One that left the command's process
      // group is not found this way.)
      return run(how.command, how.args, { cwd: how.cwd, env: how.env, onLine, timeoutMs, drainMs, endGroup: how.command === '/usr/bin/sandbox-exec' });
    }
    // The network is the command's for as long as it runs, and that is the proxy's doing: it
    // serves this step under a password that only the step's programs are given, and stops
    // when the command exits (`onExit`: at that moment, not when its output has ended, which a
    // program it started can put off). The connections through it end then, and a program
    // left running has no way out any more. Stopping such programs comes on top (`endGroup`)
    // and is not what is relied on: one that left the command's process group is not found.
    // Its sandbox still lets it reach the proxy's socket, which is the proxy's for as long as
    // the helper runs and is gone, with nothing in its place, when it stops (fetch-proxy.mjs).
    const proxy = await fetchProxy();
    const session = proxy.session({ log });
    try {
      const how = await confined(command, args, { ...options, proxy: { socket: proxy.socket, port: proxy.port, url: session.url } });
      const result = await run(how.command, how.args, { cwd: how.cwd, env: how.env, onLine, timeoutMs, drainMs, endGroup: true, onExit: () => session.close() });
      // What the network was limited to, and what it refused, for saying why a fetch failed.
      return { ...result, fetchLimited: true, refused: session.refusals(), noGit: (await fetchTools()).noGit };
    } finally {
      session.close();
    }
  }

  /**
   * How such a command is started: `{command, args, cwd, env}`, with the sandbox around it where
   * there is one. With the network on macOS, `proxy` is the fetch proxy's `{socket, port, url}`
   * for the step (see `untrusted`, which alone asks for the network).
   */
  async function confined(command, args, { cwd, toolchain, scratch, network = false, readable = [], writable = [], env: extra = {}, proxy = null } = {}) {
    if (!sandboxWanted) {
      return { command, args, cwd, env: { ...process.env, GIT_TERMINAL_PROMPT: '0', ...extra } };
    }
    const home = ownDir(path.join(scratch, 'home'));
    const temporary = ownDir(path.join(scratch, 'tmp'));
    const confinement = await sandboxKind;
    const git = await gitDir();
    const env = {
      // (Not Homebrew's folders on macOS: in the sandbox there nothing of them can be read.)
      PATH: [toolchain && toolchain.bin, git, '/usr/bin', '/bin', '/usr/sbin', '/sbin', ...(confinement === 'seatbelt' ? [] : ['/opt/homebrew/bin', '/usr/local/bin'])].filter(Boolean).join(path.delimiter),
      HOME: home,
      TMPDIR: temporary,
      LANG: process.env.LANG || 'en_US.UTF-8',
      GIT_TERMINAL_PROMPT: '0',
      ...extra,
    };
    // No sandbox on this system (on Linux, bubblewrap missing or not allowed to run): the code
    // would run with the reader's own permissions, so it does not run, unless they asked for
    // that (`--no-sandbox`, above).
    if (!confinement) throw new Error(NO_SANDBOX);
    const allowed = [home, temporary, ...writable].map(realOrSame);
    const limits = {
      network,
      // Besides the system's own files (which each sandbox names itself): this project's
      // Lean and no other version, and on macOS the developer tools `git` is part of, which
      // it reads its own programs from (`…/usr/libexec/git-core`).
      readable: [...(toolchain ? [toolchain.root] : []), ...(git ? [path.dirname(git)] : []), ...readable].map(realOrSame),
      writable: allowed,
      // A checkout's own `.git` stays as it is: the helper runs `git` there later, outside the
      // sandbox, and a hook or setting planted now would run then.
      guarded: allowed.map((target) => path.join(target, '.git')),
    };
    if (confinement === 'bwrap') {
      // (Here the network ends with the command by itself, and so does whatever it left
      // running, with or without the network: the sandbox is a namespace of processes
      // (`--unshare-all`), and when the command exits the system stops every process in it.)
      return { command: 'bwrap', args: [...bwrapArgs({ ...limits, cwd: cwd ? realOrSame(cwd) : null }), '--', command, ...args], cwd, env };
    }
    const { network: _, ...paths } = limits;
    if (!network) return { command: '/usr/bin/sandbox-exec', args: ['-p', seatbeltProfile(paths), command, ...args], cwd, env };
    if (!proxy) throw new Error('On macOS the network is given only through the fetch proxy');
    // git and curl go through a proxy named this way. Plain http is sent there as well, where
    // it is refused and noted, rather than tried directly and refused without a trace.
    const through = Object.fromEntries(['HTTPS_PROXY', 'https_proxy', 'HTTP_PROXY', 'http_proxy', 'ALL_PROXY', 'all_proxy'].map((name) => [name, proxy.url]));
    return {
      command: '/usr/bin/sandbox-exec', args: ['-p', seatbeltProfile({ ...paths, proxySocket: proxy.socket, proxyPort: proxy.port }), command, ...args],
      cwd, env: { ...env, ...through, NO_PROXY: '', no_proxy: '' },
    };
  }

  /**
   * The project's Lean: `{ name, lake, bin, root, files }`, with the real programs rather than
   * elan's stand-ins, so they can be run directly. The project's `lean-toolchain` is read here,
   * once, before any of the project's code runs, and elan is told that name (it downloads that
   * version if it is missing); nothing of the project is run. What is returned is the Lean of
   * the whole run: the project's code can rewrite `lean-toolchain` afterwards, and the helper
   * does not read it again, so the Lean that builds the project, the one whose extractor is
   * used and the one named in the results are the same.
   */
  async function resolveToolchain(root, job) {
    const name = toolchainOf(root);
    // (A `lake` named when the helper was made stands in for every project's: the tests have one.)
    if (options.lake) {
      const lake = realOrSame(options.lake);
      return { lake, bin: path.dirname(lake), root: path.dirname(path.dirname(lake)) };
    }
    // elan installs a missing version by itself, without a word, the moment it is asked about
    // it. So the helper looks first, says what is happening, and notes what it brought in.
    let elanIsThere = true;
    const versions = async () => {
      const listed = await run('elan', ['toolchain', 'list']);
      if (listed.code === -1 && /ENOENT/.test(listed.stderr)) elanIsThere = false;
      return listed.code === 0 ? listed.stdout.split('\n').map((line) => line.trim().split(/\s+/)[0]).filter(Boolean) : null;
    };
    const before = await versions();
    if (before && !before.includes(name)) {
      job.say(`Installing ${name} (about 3 GB)`);
      await must('elan', ['toolchain', 'install', name], { onLine: (line) => job.progress(line) });
      for (const added of (await versions() || []).filter((version) => !before.includes(version))) {
        updateConfig((settings) => { if (!settings.toolchains.includes(added)) settings.toolchains.push(added); });
      }
    }
    let found;
    if (elanIsThere) {
      // (By name, not by leaving elan to read the file again. When elan has no answer there is
      // none: the `lake` on the PATH is then elan's stand-in, which would read the file.)
      found = await run('elan', ['which', 'lake'], { env: { ...process.env, ELAN_TOOLCHAIN: name } });
      if (found.code !== 0) throw new Error(`elan could not find Lake for ${name}: ${tail(found.stderr || found.stdout, 300) || `exit ${found.code}`}`);
    } else {
      // Without elan, whichever `lake` is installed.
      found = await must('/usr/bin/which', ['lake']);
    }
    const lake = realOrSame(found.stdout.trim().split('\n').pop());
    const installed = leanInstallation(lake);
    // (Read by the run only when it is confined; otherwise it reads everything anyway.)
    if (sandboxWanted) checkLeanLayout(installed);
    return { name, lake, bin: path.dirname(lake), root: installed, files: toolchainFiles(installed) };
  }

  /** Whether Mathlib's prebuilt files are there (in a project that uses Mathlib, or is it). */
  const mathlibIsBuilt = (root) => [root, path.join(root, '.lake', 'packages', 'mathlib')].some((dir) =>
    ['lib/lean', 'lib'].some((lib) => existsSync(path.join(dir, '.lake', 'build', lib, 'Mathlib', 'Init.olean'))));

  async function ensureDependencies(root, rootDir, toolchain, job, workDir) {
    const stamp = depsStamp(root);
    let manifest = '';
    try { manifest = readFileSync(path.join(root, 'lake-manifest.json'), 'utf8'); } catch { /* no dependencies */ }
    const mathlib = usesMathlib(manifest);
    // From a linked checkout, in a copy that has no dependencies yet, those that can be taken:
    // only in a copy this run has just made, before any of the project's code runs there.
    // In a copy where it has run, a program it left running (one that left its process group,
    // and so was not found to stop) could be waiting for the helper to write there, outside
    // the sandbox; and having removed `.lake`, it would have made the copy look like one that
    // needs them. Lake fetches them then, as without a link. (This is the first step to run
    // the project's code in the copy, for a run as for Lean's server, and the copy is new for
    // its first Lake project only. Noted by copy, not by job: a session of Lean's server makes
    // its copy and prepares it in two steps, and a run may come in between.)
    const fresh = untouched.delete(job.copy);
    // (The link as this run read it, path and mode together: see `ensureRepo`.)
    const linked = job.link && job.link.mode === 'builds' ? job.link.path : null;
    if (linked && existsSync(path.join(linked, '.git')) && !kind(path.join(root, '.lake'))) {
      if (!fresh) {
        log(`${job.repo}@${job.sha.slice(0, 7)}: no dependency is taken from the linked checkout: the project's code has run in this copy before, and dependencies are taken only into a new one`);
      } else if (await linkedPackages(linked, root, rootDir, job, workDir)) {
        writeStamp(job.repo, job.copy, rootDir, stamp);
      }
    }
    // Prepared already, in this copy or in the linked checkout its dependencies came from.
    // (Not when Mathlib's build is still missing: a linked checkout gives the dependencies'
    // builds only, so for mathlib4 itself, or from a checkout whose Mathlib was never built,
    // the build is downloaded here. Compiling it instead would take hours.)
    let prepared = false;
    try { prepared = readFileSync(stampFile(job.repo, job.copy, rootDir), 'utf8') === stamp; } catch { /* not prepared yet */ }
    if (prepared && !(mathlib && !mathlibIsBuilt(root))) return;
    // (When room is short, the repository's other copies go before the run is refused.)
    const free = mathlib ? await makeRoom(job.repo, job.copy, MATHLIB_ROOM_BYTES, () => freeBytes(root)) : null;
    if (mathlib && free !== null && free < MATHLIB_ROOM_BYTES) {
      throw new Error(`Mathlib's build takes about 10 GB of disk space while it is in use, and ${formatBytes(free)} is free`);
    }
    // The one step with network access: Lake clones the packages the manifest lists, and for a
    // Mathlib project its `cache` tool downloads the prebuilt files. Those downloads go to a
    // folder of this run, not to the user's own Mathlib cache: other projects read that one, so
    // this project's code must not be able to write there. They are only needed for unpacking.
    const downloads = mathlib ? ownDir(path.join(workDir, 'mathlib')) : null;
    job.say(mathlib ? "Downloading Mathlib's build (about 10 GB on disk)" : "Fetching the project's dependencies");
    let result;
    try {
      result = await untrusted(toolchain.lake, mathlib ? ['exe', 'cache', 'get'] : ['env', 'true'], {
        cwd: root, toolchain, scratch: path.join(workDir, 'project'), network: true,
        writable: [job.dir, ...(downloads ? [downloads] : [])],
        env: downloads ? { MATHLIB_CACHE_DIR: downloads } : {},
        onLine: (line) => job.progress(line),
      });
    } finally {
      if (downloads) rmSync(downloads, GONE);
    }
    if (result.code !== 0) {
      const why = result.timedOut
        ? `it took longer than ${fetchMinutes} minute${fetchMinutes === 1 ? '' : 's'} and was stopped (--fetch-timeout gives it more)`
        : (tail(result.stderr || result.stdout, 300) || `exit ${result.code}`) + fetchHint(result);
      // Without Mathlib's prebuilt files, building the imports would compile Mathlib: hours.
      if (!mathlib) throw new Error(`The project's dependencies could not be fetched: ${why}`);
      if (!mathlibIsBuilt(root)) throw new Error(`Mathlib's build could not be downloaded: ${why}`);
      job.note(`\`lake exe cache get\` did not get everything: ${why}`);
      return; // and it is tried again on the next run
    }
    writeStamp(job.repo, job.copy, rootDir, stamp);
  }

  async function buildImports(root, files, toolchain, job, scratch) {
    const imports = new Set();
    for (const file of files) {
      try { importsOf(readFileSync(path.join(root, file), 'utf8')).forEach((name) => imports.add(name)); } catch { /* reported when extracting */ }
    }
    if (!imports.size) return;
    job.say(`Building what ${files.length === 1 ? 'the file imports' : `${files.length} files import`}`);
    const result = await untrusted(toolchain.lake, ['build', ...[...imports].map((name) => `+${name}`)], {
      cwd: root, toolchain, scratch, writable: [job.dir], onLine: (line) => job.progress(line),
    });
    if (result.code !== 0) job.note(`\`lake build\` of the imports failed: ${tail(result.stderr || result.stdout, 400)}`);
  }

  /**
   * The SubVerso extractor for the Lean a run resolved (`toolchain`), built once by that Lean and
   * kept for it (see `extractorFor`). The project's checkout has no say in which one it is.
   */
  function ensureExtractor(toolchain, job, workDir) {
    const { name } = toolchain;
    const kept = path.join(cacheDir, 'extractors', `v${EXTRACTOR_FORMAT}`);
    if (!oldExtractorsGone) {
      // Extractors kept in an earlier way (by the project's name for its Lean alone): not used.
      // They are moved aside at once and deleted without holding anything up (they are large);
      // what a helper that stopped meanwhile left aside is an entry like any other, and goes
      // the next time.
      oldExtractorsGone = true;
      const old = entries(path.dirname(kept)).filter((entry) => entry !== path.basename(kept));
      if (old.length) {
        const aside = path.join(path.dirname(kept), `.gone-${process.pid}-${randomBytes(6).toString('hex')}`);
        mkdirSync(aside, { recursive: true });
        for (const entry of old) {
          try { renameSync(path.join(path.dirname(kept), entry), path.join(aside, entry)); } catch { /* in use, or gone already: the next start tries again */ }
        }
        oldExtractorsRemoval = rm(aside, GONE).catch((error) => log(`Old SubVerso extractors could not be removed now (${error.code || error.message}); the next start tries again`));
      }
    }
    const { stamp, dirName } = extractorFor(toolchain, subverso, subversoRev);
    const dir = path.join(kept, dirName);
    const binary = path.join(dir, '.lake', 'build', 'bin', 'subverso-extract-mod');
    const builtFile = path.join(dir, 'lean-lens-extractor.json');
    const isBuilt = () => {
      // (The stamp is the helper's: a plain file, written when the build was over.)
      try { return existsSync(binary) && kind(builtFile).isFile() && readFileSync(builtFile, 'utf8') === stamp; } catch { return false; }
    };
    if (!extractorBuilds.has(dir)) {
      if (isBuilt()) return Promise.resolve({ binary, dir });
      extractorBuilds.set(dir, (async () => {
        job.say(`Building the SubVerso extractor for ${name} (once per Lean version)`);
        rmSync(dir, GONE);
        mkdirSync(path.dirname(dir), { recursive: true });
        await must('git', ['-c', 'core.logAllRefUpdates=false', 'clone', '--quiet', '--no-checkout', '--config', 'core.logAllRefUpdates=false', subverso, dir]);
        await must('git', ['-C', dir, 'checkout', '--quiet', subversoRev]);
        writeFileSync(path.join(dir, 'lean-toolchain'), `${name}\n`);
        // (Scratch folders of its own: nothing the project's code left behind is in reach.)
        const built = await untrusted(toolchain.lake, ['build', 'subverso-extract-mod'], {
          cwd: dir, toolchain, scratch: path.join(workDir, 'extractor'), writable: [dir], onLine: (line) => job.progress(line),
        });
        if (built.code !== 0 || !existsSync(binary)) {
          throw new Error(`SubVerso's extractor did not build for ${name}: ${tail(built.stderr || built.stdout, 300) || 'no output'}`);
        }
        rmSync(builtFile, GONE); // whatever the build left there
        writeFileSync(builtFile, stamp);
        return { binary, dir };
      })().finally(() => extractorBuilds.delete(dir)));
    }
    return extractorBuilds.get(dir);
  }

  /** The source roots Lake sets up for the project (`LEAN_SRC_PATH`), for naming modules. */
  async function sourceRoots(root, toolchain, job, scratch) {
    const result = await untrusted(toolchain.lake, ['env', 'printenv', 'LEAN_SRC_PATH'], { cwd: root, toolchain, scratch, writable: [job.dir] });
    return result.code === 0 ? result.stdout.trim().split('\n').pop() : '';
  }

  async function extract(root, file, context, job) {
    const key = fileKey(job.repo, job.context, job.sha, file.repoPath);
    fileStates.set(key, { state: 'running' });
    const output = path.join(context.out, `${sha256(file.repoPath)}.json`);
    try {
      const source = readFileSync(path.join(root, file.path), 'utf8');
      // The extractor runs under `lake env`, which gives it the project's modules.
      let args = ['env', context.extractor.binary];
      let cwd = root;
      let moduleName = moduleNameFor(root, context.srcPath, file.path);
      if (!moduleName) {
        // A file outside the project's libraries (a script, a test): elaborated on its own, from
        // its directory, against the project's built modules.
        moduleName = path.basename(file.path, '.lean');
        if (!/^[A-Za-z_][A-Za-z0-9_']*$/.test(moduleName)) throw new Error('This file is not part of a library of its Lake project');
        cwd = path.dirname(path.join(root, file.path));
        args = ['-d', root, 'env', 'env', '-u', 'LEAN_SRC_PATH', context.extractor.binary];
      }
      const result = await untrusted(context.toolchain.lake, [...args, moduleName, output], {
        cwd, toolchain: context.toolchain, scratch: context.scratch, readable: [context.extractor.dir], writable: [job.dir, context.out], timeoutMs: EXTRACT_TIMEOUT_MS,
      });
      if (result.code !== 0) throw new Error(`Lean could not process the file: ${tail(result.stderr || result.stdout, 400) || `exit ${result.code}`}`);
      // (The project's code can write in that folder: only a plain file is read.)
      const written = kind(output);
      if (!written || !written.isFile()) throw new Error('Lean wrote no output for the file');
      const data = convertModule(JSON.parse(readFileSync(output, 'utf8')), source);
      const target = dataFile(job.repo, job.context, job.sha, file.repoPath);
      mkdirSync(path.dirname(target), { recursive: true });
      writeFileSync(target, JSON.stringify({ ...data, hash: sha256(source), lean: context.name }));
      fileStates.delete(key);
    } catch (error) {
      fileStates.set(key, { state: 'error', error: error.message });
      log(`  ${file.repoPath}: ${error.message}`);
    } finally {
      rmSync(output, { force: true });
      job.done += 1;
    }
  }

  async function runJob(job) {
    job.phase = 'preparing'; // no longer waiting behind another run
    if (away(job.repo)) {
      // Lean runs in the repository's codespace; what comes back is kept here like any result.
      await remote.runJob(job, {
        store(file, data) {
          const target = dataFile(job.repo, job.context, job.sha, file);
          mkdirSync(path.dirname(target), { recursive: true });
          writeFileSync(target, JSON.stringify(data));
          fileStates.delete(fileKey(job.repo, job.context, job.sha, file));
        },
        fail(file, error) { fileStates.set(fileKey(job.repo, job.context, job.sha, file), { state: 'error', error }); },
      });
      return;
    }
    // The copy of this run's context is about to move to its commit: a server on another
    // commit there stops first.
    live.release(job.repo, job.sha, job.context);
    const workDir = scratchDir(randomBytes(6).toString('hex'));
    try {
      const dir = await ensureRepo(job, workDir);
      job.dir = realOrSame(dir);
      await checkout(dir, job);
      // Files grouped by the Lake project they belong to (usually one, at the repository root).
      const groups = new Map();
      for (const repoPath of job.paths) {
        const rootDir = existsSync(path.join(dir, repoPath)) ? lakeRootFor(dir, repoPath) : null;
        if (rootDir === null) {
          fileStates.set(fileKey(job.repo, job.context, job.sha, repoPath), {
            state: 'error',
            error: existsSync(path.join(dir, repoPath)) ? 'This file is not inside a Lake project' : 'This file does not exist at that commit',
          });
          job.done += 1;
          continue;
        }
        if (!groups.has(rootDir)) groups.set(rootDir, []);
        groups.get(rootDir).push({ repoPath, path: rootDir ? repoPath.slice(rootDir.length + 1) : repoPath });
      }
      const scratch = path.join(workDir, 'project');
      const out = ownDir(path.join(workDir, 'out'));
      for (const [rootDir, files] of groups) {
        const root = path.join(job.dir, rootDir);
        job.phase = 'preparing';
        // Refused before anything is installed for it (a Lean version is some 3 GB), not at the
        // first command that would run the project's code.
        if (sandboxWanted && !(await sandboxKind)) throw new Error(NO_SANDBOX);
        const toolchain = await resolveToolchain(root, job);
        await ensureDependencies(root, rootDir, toolchain, job, workDir);
        await buildImports(root, files.map((file) => file.path), toolchain, job, scratch);
        const extractor = await ensureExtractor(toolchain, job, workDir);
        const context = { extractor, toolchain, scratch, out, name: toolchain.name, srcPath: await sourceRoots(root, toolchain, job, scratch) };
        job.phase = 'elaborating';
        job.say(`Elaborating ${files.length} file${files.length === 1 ? '' : 's'}`);
        let next = 0;
        const worker = async () => { while (next < files.length) await extract(root, files[next++], context, job); };
        await Promise.all(Array.from({ length: Math.min(poolSize, files.length) }, worker));
      }
    } finally {
      rmSync(workDir, GONE);
    }
  }

  // --- Lean's server, for the infoview (live.mjs) --------------------------------------------

  /** Do something with a repository's copy once what is under way there is over. */
  function queued(repo, work) {
    const current = (repoQueues.get(repo) || Promise.resolve()).then(work);
    repoQueues.set(repo, current.catch(() => { /* whoever asked hears of it */ }));
    return current;
  }

  // A session uses the repository's copy for as long as it lasts: the copy stays meanwhile.
  const inUse = (repo) => {
    active.set(repo, (active.get(repo) || 0) + 1);
    clearTimeout(tidyTimers.get(repo));
    tidyTimers.delete(repo);
  };
  const unused = (repo) => {
    active.set(repo, active.get(repo) - 1);
    if (!active.get(repo)) tidyWhenIdle(repo);
  };

  const live = createLive({
    log,
    quietMs: (tidyMinutes || DEFAULT_TIDY_MINUTES) * 60 * 1000,
    goneMs: options.liveGoneMs,
    tickMs: options.liveTickMs,
    deps: {
      lakeRootFor,
      begin: (job) => inUse(job.repo),
      // (In the copy of the session's context, as a run there would be: see `contextOf`.)
      checkout: (job) => queued(job.repo, async () => {
        job.workDir = scratchDir(randomBytes(6).toString('hex'));
        const dir = await ensureRepo(job, job.workDir);
        job.dir = realOrSame(dir);
        await checkout(dir, job);
      }),
      project: (job, rootDir) => queued(job.repo, async () => {
        const root = path.join(job.dir, rootDir);
        // (As for a run: refused before anything is installed for it.)
        if (sandboxWanted && !(await sandboxKind)) throw new Error(NO_SANDBOX);
        const toolchain = await resolveToolchain(root, job);
        await ensureDependencies(root, rootDir, toolchain, job, job.workDir);
        return { root, rootDir, toolchain };
      }),
      // `lake serve` evaluates the lakefile and elaborates the files opened in it: confined like
      // every run of the project's code, and without network.
      async serve(job, project) {
        const how = await confined(project.toolchain.lake, ['serve'], {
          cwd: project.root, toolchain: project.toolchain, scratch: path.join(job.workDir, 'project'), writable: [job.dir],
        });
        const child = spawn(how.command, how.args, { cwd: how.cwd, env: how.env, stdio: ['pipe', 'pipe', 'pipe'], detached: true });
        runningCommands.add(child);
        child.on('error', () => runningCommands.delete(child));
        child.on('close', () => runningCommands.delete(child));
        // (On macOS what it started and left running is stopped when it exits, as for a run:
        // see `untrusted`.)
        if (how.command === '/usr/bin/sandbox-exec') child.on('exit', () => { try { process.kill(-child.pid, 'SIGKILL'); } catch { /* nothing was left */ } });
        return child;
      },
      stop: stopCommand,
      finish(job) {
        if (job.workDir) rmSync(job.workDir, GONE);
        unused(job.repo);
      },
    },
  });
  // With Lean in a codespace, the server runs there and this helper passes the messages on.
  const relay = remote ? createLiveRelay({ remote, log, begin: inUse, finish: unused, pollMaxMs: options.livePollMaxMs }) : null;

  /**
   * Answer a `/v2/live/…` request (`pathname` without the `/v2`), for a commit read at `at`
   * (`{pr, side}`, see `handle`): a promise of `{status, body}`.
   */
  async function liveRequest(pathname, repo, sha, at, request) {
    // (Every answer says who gives it, as `handle`'s do. `poll`'s is JSON text already.)
    const json = (status, value) => ({
      status, body: typeof value === 'string' ? `{"helper":${HELPER_VERSION},${value.slice(1)}` : JSON.stringify({ helper: HELPER_VERSION, ...value }),
    });
    const service = away(repo) ? relay : live;
    if (pathname === '/live/open') {
      if (!isLeanPath(request.path)) return json(400, { error: 'Bad file path' });
      return json(200, service.open({ repo, sha, ...at, context: contextOf({ sha, ...at }), path: request.path, restart: request.restart === true }));
    }
    const id = request.session;
    if (typeof id !== 'string' || !id || id.length > 64) return json(400, { error: 'Bad session' });
    if (pathname === '/live/poll') {
      const rev = Number.isFinite(Number(request.rev)) && request.rev !== null && request.rev !== undefined ? Number(request.rev) : -1;
      return json(200, await service.poll(id, { after: Number(request.after) || 0, rev, wait: Number(request.wait) || 0 }));
    }
    if (pathname === '/live/send') return json(200, await service.send(id, request.messages));
    if (pathname === '/live/close') return json(200, service.close(id));
    return json(404, { error: 'Unknown request' });
  }

  // --- What the extension asks for -----------------------------------------------------------

  /**
   * Start elaborating files of a commit (those not done already). `pr` and `side` ('head' or
   * 'base') say where the commit is being read, which decides the context of the run (see
   * `contextOf`). Returns the commit's status in that context.
   */
  function start({ repo, sha, pr = null, side = null, paths }) {
    const context = contextOf({ sha, pr, side });
    const todo = paths.filter((file) => {
      const state = fileStates.get(fileKey(repo, context, sha, file));
      return !resultFile(repo, context, sha, file) && !(state && (state.state === 'queued' || state.state === 'running'));
    });
    if (todo.length) {
      const job = {
        repo, sha, pr, side, context, paths: todo, phase: 'queued', message: 'Waiting for the previous run', notes: [], done: 0, error: null, finished: false,
        say(message) { this.message = message; log(`${repo}@${sha.slice(0, 7)}: ${message}`); },
        progress(line) { this.detail = line.slice(0, 200); },
        note(message) { this.notes.push(message); log(`${repo}@${sha.slice(0, 7)}: ${message}`); },
      };
      todo.forEach((file) => fileStates.set(fileKey(repo, context, sha, file), { state: 'queued' }));
      latestJob.set(jobKey(repo, context, sha), job);
      active.set(repo, (active.get(repo) || 0) + 1);
      clearTimeout(tidyTimers.get(repo));
      tidyTimers.delete(repo);
      const previous = repoQueues.get(repo) || Promise.resolve();
      const current = previous.then(() => runJob(job)).then(
        () => { job.phase = 'done'; job.say(`Done (${todo.length} file${todo.length === 1 ? '' : 's'})`); },
        (error) => {
          job.phase = 'error';
          job.error = error.message;
          log(`${repo}@${sha.slice(0, 7)}: ${error.message}`);
          for (const file of todo) {
            const key = fileKey(repo, context, sha, file);
            const state = fileStates.get(key);
            if (state && state.state !== 'error') fileStates.set(key, { state: 'error', error: error.message });
          }
        },
      ).finally(() => {
        job.finished = true;
        active.set(repo, active.get(repo) - 1);
        if (!active.get(repo)) tidyWhenIdle(repo);
      });
      repoQueues.set(repo, current);
      job.promise = current;
    }
    return status(repo, sha, { pr, side });
  }

  /** How the run last started for a commit in a context (`at`: `{pr, side}`) is doing. */
  function status(repo, sha, at = {}) {
    const job = latestJob.get(jobKey(repo, contextOf({ sha, ...at }), sha));
    if (!job) return { state: 'idle' };
    return {
      state: job.finished ? (job.error ? 'error' : 'done') : 'pending',
      phase: job.phase, message: job.message, detail: job.detail, done: job.done, total: job.paths.length,
      error: job.error || undefined, notes: job.notes.length ? job.notes : undefined,
    };
  }

  function fileState(repo, sha, file, at = {}) {
    const context = contextOf({ sha, ...at });
    if (resultFile(repo, context, sha, file)) return { state: 'ready' };
    const state = fileStates.get(fileKey(repo, context, sha, file));
    if (!state) return { state: 'missing' };
    if (state.state === 'error') return { state: 'error', error: state.error };
    return { ...status(repo, sha, at), state: 'pending' };
  }

  const readData = (repo, sha, file, at = {}) => readFileSync(resultFile(repo, contextOf({ sha, ...at }), sha, file), 'utf8');

  /**
   * Answer one request: `{status, body}` with `body` a JSON string, or for a `/live/…` request
   * (which may wait for Lean to say something) a promise of that.
   */
  function handle(method, url, body) {
    // (A refusal says who gives it too: an older helper's refusal of a route it does not have
    // is told apart from this one's by that alone.)
    const json = (status, value) => ({ status, body: JSON.stringify({ helper: HELPER_VERSION, ...value }) });
    const { pathname, searchParams } = new URL(url, 'http://127.0.0.1');
    const request = body || {};
    if (method === 'GET' && pathname === '/status') {
      return json(200, {
        ok: true, name: 'lean-lens-helper', version: HELPER_VERSION, format: DATA_FORMAT_VERSION, allow: config.allow, sandbox: sandboxState,
        runs: remote ? 'codespaces' : 'here', live: LIVE_VERSION,
      });
    }
    if (method === 'POST' && pathname === '/v2/allow') {
      if (!isRepo(request.repo)) return json(400, { error: 'Bad repository name' });
      allow(request.repo);
      return json(200, { ok: true, allow: config.allow });
    }
    // (Any other request is unknown, whatever it names: an earlier helper's `/run` among them.)
    const toLive = ['/v2/live/open', '/v2/live/poll', '/v2/live/send', '/v2/live/close'].includes(pathname);
    if (!['GET /job', 'POST /v2/run', 'POST /file'].includes(`${method} ${pathname}`) && !(method === 'POST' && toLive)) return json(404, { error: 'Unknown request' });
    const repo = method === 'GET' ? searchParams.get('repo') : request.repo;
    const sha = method === 'GET' ? searchParams.get('sha') : request.sha;
    if (!isRepo(repo) || !isSha(sha)) return json(400, { error: 'Bad repository or commit' });
    if (!config.allow.includes(repo)) return json(403, { state: 'not_allowed', repo });
    // Where the commit is being read: a pull request, and which side of it, its own commits
    // ('head') or the commit it is compared with ('base'). It decides whose results are asked
    // for or made (see `contextOf`), and in which copy Lean's server runs for the infoview;
    // anything else given counts as not said.
    const given = method === 'GET' ? { pr: searchParams.get('pr'), side: searchParams.get('side') } : request;
    const pr = Number.isSafeInteger(Number(given.pr)) && Number(given.pr) > 0 ? Number(given.pr) : null;
    const side = pr && (given.side === 'head' || given.side === 'base') ? given.side : null;
    const at = { pr, side };
    // (Under `/v2/` as well: a helper of version 1 with an infoview would start Lean's server
    // in the one copy it keeps of a repository, whoever's code ran there.)
    if (method === 'POST' && toLive) return liveRequest(pathname.slice('/v2'.length), repo, sha, at, request);
    if (method === 'GET' && pathname === '/job') return json(200, status(repo, sha, at));
    if (method === 'POST' && pathname === '/v2/run') {
      const paths = Array.isArray(request.paths) ? [...new Set(request.paths)] : [];
      if (!paths.length || paths.length > 500 || !paths.every(isLeanPath)) return json(400, { error: 'Bad file list' });
      return json(200, start({ repo, sha, pr, side, paths }));
    }
    if (method === 'POST' && pathname === '/file') {
      if (!isLeanPath(request.path)) return json(400, { error: 'Bad file path' });
      const state = fileState(repo, sha, request.path, at);
      if (state.state !== 'ready') return json(200, state);
      // (The data is JSON already, and large: it goes in as it is.)
      return { status: 200, body: `{"helper":${HELPER_VERSION},"state":"ready","data":${readData(repo, sha, request.path, at)}}` };
    }
    return json(404, { error: 'Unknown request' });
  }

  /** How a project's code is confined: 'seatbelt' or 'bwrap', 'none' (this system can't) or 'off'. */
  const sandbox = () => sandboxKind.then(() => sandboxState);

  sweep();
  // (`untrusted` is here for the tests: they check that it runs nothing without a sandbox.)
  // (`oldGit`: the git or curl, as it names itself, that is too old for the proxy's socket file.
  // `fetchTools`: that, and what follows from it; see `fetchVia`.)
  const oldGit = () => fetchTools().then((via) => via.tooOld);
  return { cacheDir, buildsDir, config, updateConfig, currentLink, allow, link, sharesBuilds, start, status, fileState, readData, handle, poolSize, sandbox, keepBuilds, keepCodespaces, tidyMinutes, fetchMinutes, maxCopies, makeRoom, remote, live, relay, idle, shutdown, untrusted, oldGit, fetchTools };
}

// ---------------------------------------------------------------------------------------------
// The local web server.

/** Whether a request may be answered: from this machine's extension, with the helper's token. */
export function authorized(headers, port, token) {
  const host = headers.host || '';
  if (host !== `127.0.0.1:${port}` && host !== `localhost:${port}`) return false; // DNS rebinding
  const origin = headers.origin;
  if (origin && !/^(?:chrome|moz)-extension:\/\//.test(origin)) return false; // a web page
  const given = Buffer.from(String(headers['x-lean-lens-token'] || ''));
  const expected = Buffer.from(token);
  return given.length === expected.length && timingSafeEqual(given, expected);
}

export function serve(helper, port = DEFAULT_PORT) {
  const server = http.createServer((request, response) => {
    const origin = request.headers.origin;
    const fromExtension = origin && /^(?:chrome|moz)-extension:\/\//.test(origin);
    const send = (status, body) => {
      response.writeHead(status, {
        'Content-Type': 'application/json; charset=utf-8',
        'Cache-Control': 'no-store',
        ...(fromExtension ? { 'Access-Control-Allow-Origin': origin, Vary: 'Origin' } : {}),
      });
      response.end(body);
    };
    if (request.method === 'OPTIONS') {
      response.writeHead(fromExtension ? 204 : 403, fromExtension ? {
        'Access-Control-Allow-Origin': origin,
        'Access-Control-Allow-Methods': 'GET, POST',
        'Access-Control-Allow-Headers': 'content-type, x-lean-lens-token',
        'Access-Control-Max-Age': '600',
        Vary: 'Origin',
      } : {});
      response.end();
      return;
    }
    if (!authorized(request.headers, port, helper.config.token)) {
      send(401, JSON.stringify({ error: 'Not authorized: check the helper token in the extension options' }));
      return;
    }
    const chunks = [];
    let size = 0;
    request.on('data', (chunk) => {
      size += chunk.length;
      if (size > MAX_BODY_BYTES) request.destroy(); else chunks.push(chunk);
    });
    request.on('end', () => {
      let body = null;
      try {
        if (chunks.length) body = JSON.parse(Buffer.concat(chunks).toString('utf8'));
      } catch {
        send(400, JSON.stringify({ helper: HELPER_VERSION, error: 'The request body is not JSON' }));
        return;
      }
      const fail = (error) => send(500, JSON.stringify({ helper: HELPER_VERSION, error: error.message }));
      try {
        Promise.resolve(helper.handle(request.method, request.url, body)).then((result) => send(result.status, result.body), fail);
      } catch (error) {
        fail(error);
      }
    });
  });
  // It answers once it knows whether this system has a sandbox: until then `/status` would say
  // 'checking', which is neither the one nor the other to whoever asks.
  return helper.sandbox().then(() => new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(port, '127.0.0.1', () => resolve(server));
  }));
}

// ---------------------------------------------------------------------------------------------
// Command line.

const USAGE = `Lean Lens helper: real Lean hovers and proof states for the extension.

  node lean-lens-helper.mjs [options]                  start the helper
  node lean-lens-helper.mjs run --repo owner/repo --sha COMMIT [--pr N] File.lean …
                                                       elaborate files once, without the extension
  node lean-lens-helper.mjs clean [--all]              remove what the helper keeps on disk
                                                       (--all: the results of earlier runs too)
  node lean-lens-helper.mjs codespaces [--stop | --delete]
                                                       list, stop or delete the codespaces its settings name

Options
  --port N                  port on 127.0.0.1 (default ${DEFAULT_PORT})
  --allow owner/repo        allow a repository (remembered; can be repeated)
  --link owner/repo=PATH    take the commits being read from your checkout of a repository
                            instead of downloading them, and those of its dependencies, with
                            their builds, that are as the commit's manifest says and hold no
                            work of yours (remembered; the README says what is checked)
  --commits-only            take linked checkouts' commits, but none of their dependencies
                            (remembered for each link until it is given again without this)
  --keep-builds             keep each repository's copies and builds between runs (about 10 GB
                            each for a project that uses Mathlib). Without it they are removed
                            after --tidy-after minutes without a run, and when the helper stops
  --tidy-after MINUTES      how long an unused build stays (default ${DEFAULT_TIDY_MINUTES}; 0: until its run is over)
  --fetch-timeout MINUTES   how long fetching a project's dependencies may take before it is
                            stopped (default ${DEFAULT_FETCH_MINUTES})
  --copies N                how many copies of a repository are kept at a time (default ${DEFAULT_COPIES}).
                            Each pull request's own commits, and each other commit, run in a
                            copy of their own; with all N in use, the one used longest ago goes
  --codespaces              run Lean in GitHub Codespaces on your account instead of on this
                            machine: one codespace for each repository, made when you first
                            run Lean on it. Needs \`gh\`, signed in, with the codespace scope
  --here owner/repo         with --codespaces: run this repository on this machine all the same
                            (can be repeated). For one whose codespace cannot be set up
  --keep-codespaces         leave codespaces running when idle and when the helper stops
                            (not with --no-sandbox: each run's codespace is deleted after it)
  --codespace-machine NAME  the machine for codespaces it creates (default basicLinux32gb, two
                            cores; standardLinux32gb has four and uses the allowance twice as fast)
  --gh PATH                 the \`gh\` program to use
  --cache DIR               where settings, results and (unless --builds says otherwise) clones
                            and builds are kept
  --builds DIR              where clones and builds go instead: the large part, which is removed
                            again (see --keep-builds)
  --jobs N                  files elaborated at once
  --subverso URL-or-PATH    where to get SubVerso (default ${DEFAULT_SUBVERSO})
  --subverso-rev REV        SubVerso revision to build
  --clone-base URL          where repositories are cloned from (default ${DEFAULT_CLONE_BASE});
                            credentials in it (https://user:token@host/) go to git alone,
                            and a copy keeps the URL without them; not with --codespaces
  --no-sandbox              run a project's code with your own permissions and environment
                            (without this, no working sandbox means no run)
  --proxy-port-fallback     on macOS, with a git older than 2.47 or a curl older than 7.84,
                            fetch dependencies through a port of this machine rather than not
                            at all: a program a project's code left running could still reach
                            that port after the helper stops (see the README)
`;

async function clean(values) {
  const result = await cleanCache(values.cache, { results: values.all, force: values.force, buildsDir: values.builds });
  if (!result.removed.length) {
    console.log(`Nothing to remove in ${result.dir}.`);
  } else {
    console.log(`Removed ${formatBytes(result.bytes)} from ${result.dir}: ${result.removed.map((entry) => `${entry.what} (${formatBytes(entry.bytes)})`).join(', ')}.`);
    if (result.freed !== null && result.bytes > 100e6 && result.freed < result.bytes / 2) {
      console.log(`The disk gained about ${formatBytes(result.freed)}: the copy of a linked checkout shares its space with the original.`);
    }
  }
  if (result.toolchains.length) say(`Uninstalled the Lean versions the helper had installed: ${result.toolchains.join(', ')}.`);
  console.log(values.all ? 'The settings are kept.' : 'The settings and the results of earlier runs are kept (`clean --all` removes the results too).');
}

async function codespacesCommand(values) {
  const { createCodespaces } = await import('./codespaces.mjs');
  const cacheDir = path.resolve(values.cache || defaultCacheDir());
  const { config, update } = loadConfig(cacheDir);
  const spaces = createCodespaces({ config, update, run, log: say, gh: values.gh, recordsDir: path.join(cacheDir, 'codespaces') });
  const { ours, unsure } = await spaces.inventory();
  if (!ours.length && !unsure.length) console.log("There are no codespaces that this helper's settings name.");
  for (const space of ours) {
    if (space.busy && (values.delete || values.stop)) {
      // (Made for a run without a sandbox by a helper that is still running: it deletes it itself.)
      say(`Left alone: ${space.name} (${space.repository}) is in use by a running helper (process ${space.busy})`);
    } else if (values.delete) {
      await spaces.remove(space.name);
      say(`Deleted ${space.name} (${space.repository})`);
    } else if (values.stop && space.state !== 'Shutdown') {
      await spaces.stop(space.name);
      say(`Stopped ${space.name} (${space.repository})`);
    } else {
      say(`${space.name}  ${space.repository}  ${space.state}  last used ${space.lastUsedAt || 'never'}${space.busy ? `  (in use by a running helper, process ${space.busy})` : ''}`);
    }
  }
  // (Used by an earlier version of the helper, which may have taken it over by the name shown
  // for it: it need not be one a helper made, so it is never stopped or deleted here.)
  if (unsure.length) {
    console.log(`\nUsed by an earlier version of the helper, which may have taken ${unsure.length === 1 ? 'it' : 'them'} over from you by the name shown, so not stopped or deleted here:`);
    for (const space of unsure) say(`${space.name}  ${space.repository}  ${space.state}  last used ${space.lastUsedAt || 'never'}  (to delete: gh codespace delete -c ${space.name})`);
  }
}

async function main() {
  const { values, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      port: { type: 'string' }, cache: { type: 'string' }, builds: { type: 'string' }, jobs: { type: 'string' },
      allow: { type: 'string', multiple: true }, link: { type: 'string', multiple: true }, here: { type: 'string', multiple: true },
      subverso: { type: 'string' }, 'subverso-rev': { type: 'string' }, 'clone-base': { type: 'string' },
      repo: { type: 'string' }, sha: { type: 'string' }, pr: { type: 'string' }, 'no-sandbox': { type: 'boolean' },
      'keep-builds': { type: 'boolean' }, 'tidy-after': { type: 'string' }, all: { type: 'boolean' }, force: { type: 'boolean' },
      codespaces: { type: 'boolean' }, 'keep-codespaces': { type: 'boolean' }, gh: { type: 'string' }, 'codespace-machine': { type: 'string' },
      stop: { type: 'boolean' }, delete: { type: 'boolean' }, 'commits-only': { type: 'boolean' }, copies: { type: 'string' },
      'fetch-timeout': { type: 'string' }, 'proxy-port-fallback': { type: 'boolean' },
      help: { type: 'boolean', short: 'h' },
    },
  });
  if (values.help) { console.log(USAGE); return; }
  // What happens when the helper is told to stop (Ctrl-C, or the terminal closing).
  let stop = () => { stopCommands(); process.exit(130); };
  for (const signal of ['SIGINT', 'SIGTERM', 'SIGHUP']) process.on(signal, () => stop());

  if (positionals[0] === 'clean') { await clean(values); return; }
  if (positionals[0] === 'codespaces') { await codespacesCommand(values); return; }

  const helper = createHelper({
    cacheDir: values.cache, buildsDir: values.builds, jobs: values.jobs, subverso: values.subverso, subversoRev: values['subverso-rev'],
    cloneBase: values['clone-base'], sandbox: !values['no-sandbox'],
    keepBuilds: values['keep-builds'], tidyMinutes: values['tidy-after'], linkedBuilds: !values['commits-only'], copies: values.copies,
    fetchTimeout: values['fetch-timeout'], proxyPortFallback: values['proxy-port-fallback'],
    codespaces: values.codespaces ? (await import('./codespaces.mjs')).createCodespaces : null,
    gh: values.gh, keepCodespaces: values['keep-codespaces'], machine: values['codespace-machine'], here: values.here,
  });
  for (const repo of values.here || []) if (!isRepo(repo)) throw new Error(`--here takes owner/repo, not ${repo}`);
  stop = () => { helper.shutdown(); process.exit(130); };
  if (helper.remote) await helper.remote.check(); // `gh` is there and may use codespaces
  // Codespaces an earlier helper made for runs without a sandbox and did not get to delete.
  if (helper.remote) helper.remote.tidy();
  const sandboxLine = helper.remote
    ? `Lean runs in GitHub Codespaces on your account, ${values['no-sandbox'] ? 'without a sandbox (--no-sandbox): each run gets a new codespace, deleted after it' : 'one for each repository'}, and not on this machine${(values.here || []).length ? ` (except for ${values.here.join(', ')})` : ''}`
    : `Sandbox ${{
      seatbelt: "on: the project's code cannot read or change your files, and has no network except, while dependencies are fetched, https through the helper's proxy",
      bwrap: "on: the project's code sees none of your files, and has no network except while dependencies are fetched",
      none: 'not available on this system, so Lean will not run (on Linux, install bubblewrap; or start with --no-sandbox to run Lean with your permissions)',
      off: 'off (--no-sandbox): Lean runs with your permissions',
    }[await helper.sandbox()]}${!helper.remote && (await helper.sandbox()) === 'seatbelt'
      ? `.${proxyNote(await helper.fetchTools())}`.replace(/\.$/, '') : ''}`;
  for (const entry of values.link || []) {
    const split = entry.indexOf('=');
    if (split < 1) throw new Error(`--link takes owner/repo=PATH, not ${entry}`);
    helper.link(entry.slice(0, split), entry.slice(split + 1));
  }
  for (const repo of values.allow || []) helper.allow(repo);

  if (positionals[0] === 'run') {
    const paths = positionals.slice(1);
    if (!isRepo(values.repo) || !isSha(values.sha) || !paths.length || !paths.every(isLeanPath)) {
      throw new Error('run needs --repo owner/repo, --sha with a full commit hash, and Lean files');
    }
    helper.allow(values.repo);
    console.log(sandboxLine);
    helper.start({ repo: values.repo, sha: values.sha, pr: Number(values.pr) || null, paths });
    await new Promise((resolve) => {
      const poll = setInterval(() => {
        const state = helper.status(values.repo, values.sha).state;
        if (state === 'done' || state === 'error') { clearInterval(poll); resolve(); }
      }, 300);
    });
    let failed = helper.status(values.repo, values.sha).state === 'error';
    for (const file of paths) {
      const state = helper.fileState(values.repo, values.sha, file);
      say(`${file}: ${state.state}${state.error ? ` (${state.error})` : ''}`);
      if (state.state !== 'ready') failed = true;
    }
    if (failed) process.exitCode = 1;
    await helper.idle();
    helper.shutdown();
    return;
  }

  const port = Number(values.port) || DEFAULT_PORT;
  const server = await serve(helper, port).catch(async (error) => {
    if (error.code !== 'EADDRINUSE') throw error;
    // Who has the port? A helper started earlier answers, to this one's token when they share
    // their settings and with its own refusal when they don't.
    const other = await fetch(`http://127.0.0.1:${port}/status`, { headers: { 'X-Lean-Lens-Token': helper.config.token }, signal: AbortSignal.timeout(2000) })
      .then((response) => response.json()).catch(() => null);
    throw new Error(other && (other.name === 'lean-lens-helper' || /helper token/.test(other.error || ''))
      ? `A Lean Lens helper is already running on port ${port}. Stop that one first (Ctrl-C in its terminal), then start this one: two cannot share the address the extension talks to.`
      : `Port ${port} is in use by another program. Start the helper on another port with --port, and put the new address in the extension's options.`);
  });
  stop = () => {
    console.log(`\nStopping.${helper.remote
      ? (values['no-sandbox'] ? ' Deleting the codespace of a run under way, if there is one; the results stay here.'
        : helper.keepCodespaces ? '' : ' Stopping the codespaces that were used; the results stay here.')
      : (helper.keepBuilds ? '' : ' Removing the builds; the results stay.')}`);
    server.close();
    helper.shutdown();
    process.exit(0);
  };
  const minutes = `${helper.tidyMinutes} minute${helper.tidyMinutes === 1 ? '' : 's'}`;
  console.log(`Lean Lens helper is running.

  Address  http://127.0.0.1:${port}
  Token    ${helper.config.token}

Paste both into the extension's options, under "Real Lean".
${sandboxLine}.
Allowed repositories: ${helper.config.allow.length ? helper.config.allow.join(', ') : 'none yet (allow one from the extension, or with --allow owner/repo)'}
Kept in: ${helper.cacheDir} (${formatBytes(await sizeOf(helper.cacheDir))} now)${helper.buildsDir === helper.cacheDir ? '' : `\nBuilds go to: ${helper.buildsDir}`}
${helper.remote
    ? `Codespaces: ${values['no-sandbox']
      ? 'each run gets a new one, deleted when the run is over and when the helper stops (--no-sandbox). The results are kept here.'
      : helper.keepCodespaces
      ? 'left running (--keep-codespaces); GitHub stops an idle one by itself.'
      : `one is stopped ${helper.tidyMinutes ? `after ${minutes} without a run` : 'when its run is over'}, and when the helper stops. The results are kept here.`}`
    : `Builds: ${helper.keepBuilds
      ? 'kept between runs (--keep-builds). `clean` removes them.'
      : `a repository's copies (${helper.maxCopies} at most) and their builds are removed ${helper.tidyMinutes ? `after ${minutes} without a run` : 'when its run is over'}, and when the helper stops. The results stay.`}`}
`);
}

// Run as a program (not imported): compared by real path, since Node loads the file by its real
// path while the command line may name it through a link (`/var` on macOS is one).
if (process.argv[1] && realOrSame(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((error) => {
    console.error(printable(error.message));
    process.exitCode = 1;
  });
}

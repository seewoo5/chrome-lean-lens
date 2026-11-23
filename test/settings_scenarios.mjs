// The helper's settings (config.json) when more than one helper or command uses them: the cases
// a review of the settings' handling found. Each runs on temporary folders, without Lean (a
// `lake` that does nothing stands in), and without the network.
//
// run_tests.js runs them all. Alone, against any copy of the helper:
//   node -e "import('./test/settings_scenarios.mjs').then((m) => m.run({ helperDir: '…/helper', only: ['relink'] }))"

import assert from 'node:assert';
import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const tick = (ms = 0) => new Promise((resolve) => setTimeout(resolve, ms));

function git(cwd, ...args) {
  const result = spawnSync('git', ['-c', 'user.name=t', '-c', 'user.email=t@example.invalid', '-c', 'commit.gpgsign=false', '-c', 'init.defaultBranch=main',
    '-c', 'core.hooksPath=/dev/null', ...args], { cwd, encoding: 'utf8', env: { ...process.env, GIT_TERMINAL_PROMPT: '0' } });
  assert.strictEqual(result.status, 0, `git ${args.join(' ')}: ${result.stderr}`);
  return result.stdout.trim();
}

/**
 * A repository `o/s` with one dependency, `dep`, and two checkouts of the same commit of it, A
 * and B, each with `dep` as the manifest says and a build of it that says which checkout it is
 * in (`label A`, `label B`): what a run took from a checkout is told by that label.
 */
function fixture(root) {
  const up = path.join(root, 'up', 'dep');
  fs.mkdirSync(up, { recursive: true });
  git(up, 'init', '--quiet');
  fs.writeFileSync(path.join(up, '.gitignore'), '.lake\n');
  fs.writeFileSync(path.join(up, 'Dep.lean'), 'def dep := 0\n');
  git(up, 'add', '-A');
  git(up, 'commit', '--quiet', '-m', 'dep');
  const depRev = git(up, 'rev-parse', 'HEAD');
  const depUrl = 'https://example.invalid/o/dep.git';
  const project = path.join(root, 'project');
  fs.mkdirSync(project);
  git(project, 'init', '--quiet');
  fs.writeFileSync(path.join(project, 'lakefile.toml'), 'name = "s"\n');
  fs.writeFileSync(path.join(project, 'lean-toolchain'), 'test/lean:1\n');
  fs.writeFileSync(path.join(project, '.gitignore'), '.lake\n');
  fs.writeFileSync(path.join(project, 'A.lean'), 'def a := 1\n');
  fs.writeFileSync(path.join(project, 'lake-manifest.json'), JSON.stringify({ version: '1.1.0', packagesDir: '.lake/packages', packages: [{ name: 'dep', type: 'git', url: depUrl, rev: depRev }] }));
  git(project, 'add', '-A');
  git(project, 'commit', '--quiet', '-m', 'one');
  const sha = git(project, 'rev-parse', 'HEAD');
  fs.mkdirSync(path.join(root, 'remotes', 'o'), { recursive: true });
  git(root, 'clone', '--quiet', '--bare', project, path.join(root, 'remotes', 'o', 's.git'));
  const checkout = (name) => {
    const dir = path.join(root, `checkout-${name}`);
    git(root, 'clone', '--quiet', project, dir);
    const dep = path.join(dir, '.lake', 'packages', 'dep');
    git(root, 'clone', '--quiet', up, dep);
    git(dep, 'remote', 'set-url', 'origin', depUrl);
    fs.mkdirSync(path.join(dep, '.lake', 'build', 'lib'), { recursive: true });
    fs.writeFileSync(path.join(dep, '.lake', 'build', 'lib', 'Dep.olean'), `label ${name}`);
    return dir;
  };
  return { sha, A: checkout('A'), B: checkout('B'), project, cloneBase: pathToFileURL(path.join(root, 'remotes')).href };
}

export const scenarios = {
  /**
   * A running helper has the repository linked to A, commits only. A second helper links it to
   * B, sharing builds. The running helper's next run in a fresh copy takes B's builds (the link
   * as it is now, path and mode together), as a helper started next does; with B linked commits
   * only, it takes none.
   */
  async relink({ helper, root }) {
    const f = fixture(root);
    const cacheDir = path.join(root, 'cache');
    const options = {
      cacheDir, cloneBase: f.cloneBase, subverso: f.project, subversoRev: f.sha, keepBuilds: true, copies: 8, sandbox: false,
      lake: path.join(here, 'fixtures', 'fake-lake.mjs'), log: () => {},
    };
    const copies = () => JSON.parse(fs.readFileSync(path.join(cacheDir, 'state', helper.sha256('o/s').slice(0, 32), 'copies.json'), 'utf8'));
    /** Run A.lean in a fresh copy (pull request `pr`'s): the label of the build taken into it, or null. */
    const labelAfterRun = async (made, pr) => {
      const at = { pr, side: 'head' };
      made.start({ repo: 'o/s', sha: f.sha, ...at, paths: ['A.lean'] });
      for (let i = 0; made.status('o/s', f.sha, at).state === 'pending'; i++) { assert(i < 1500, 'the run never ended'); await tick(20); }
      await made.idle();
      const copy = copies().find((one) => one.context === `pr:${pr}`);
      assert(copy, `a copy for pull request ${pr}`);
      const built = path.join(cacheDir, 'repos', 'o', 's', copy.id, '.lake', 'packages', 'dep', '.lake', 'build', 'lib', 'Dep.olean');
      return fs.existsSync(built) ? fs.readFileSync(built, 'utf8') : null;
    };
    const running = helper.createHelper(options);
    try {
      running.allow('o/s');
      running.link('o/s', f.A, { commitsOnly: true });
      assert.strictEqual(await labelAfterRun(running, 1), null, 'linked to A commits only: nothing taken');
      const second = helper.createHelper(options);
      second.link('o/s', f.B, { commitsOnly: false });
      assert.strictEqual(await labelAfterRun(running, 2), 'label B', 'the running helper takes the link as it is now: B, sharing builds');
      const fresh = helper.createHelper(options);
      assert.strictEqual(await labelAfterRun(fresh, 3), 'label B', 'as a helper started next does');
      second.link('o/s', f.B, { commitsOnly: true });
      assert.strictEqual(await labelAfterRun(running, 4), null, 'B linked commits only: nothing taken');
      assert.strictEqual(await labelAfterRun(fresh, 5), null);
    } finally {
      running.shutdown();
    }
  },

  /**
   * Two helpers on one cache: after one has the link share builds, the other, which had it
   * commits only, asks for commits only again. That is what holds, for a helper started next too.
   */
  async explicitRestriction({ helper, root }) {
    const checkout = path.join(root, 'checkout');
    fs.mkdirSync(path.join(checkout, '.git'), { recursive: true });
    const options = { cacheDir: path.join(root, 'cache'), sandbox: false, log: () => {} };
    const older = helper.createHelper(options);
    older.link('o/s', checkout, { commitsOnly: true });
    const other = helper.createHelper(options);
    other.link('o/s', checkout, { commitsOnly: false });
    // (The older helper reads nothing in between: it asks for what it had seen before.)
    older.link('o/s', checkout, { commitsOnly: true });
    assert.strictEqual(helper.createHelper(options).sharesBuilds('o/s'), false, 'a helper started next takes only commits: the restriction asked for is kept');
    assert.strictEqual(other.sharesBuilds('o/s'), false, 'as the other helper does');
    assert.strictEqual(older.sharesBuilds('o/s'), false);
  },

  /**
   * Saving a change fails (the folder cannot be written: EACCES). Neither the settings on disk
   * nor what the helper does changes; and a later save of something else does not write it.
   */
  async failedSave({ helper, root }) {
    if (process.getuid && process.getuid() === 0) return; // (root writes anyway)
    const checkout = path.join(root, 'checkout');
    fs.mkdirSync(path.join(checkout, '.git'), { recursive: true });
    const cacheDir = path.join(root, 'cache');
    const file = path.join(cacheDir, 'config.json');
    const options = { cacheDir, sandbox: false, log: () => {} };
    const running = helper.createHelper(options);
    running.link('o/s', checkout, { commitsOnly: true });
    const before = fs.readFileSync(file);
    fs.chmodSync(cacheDir, 0o500);
    try {
      assert.throws(() => running.link('o/s', checkout, { commitsOnly: false }), (error) => error.code === 'EACCES' || /EACCES/.test(error.message), 'the save fails');
      assert.strictEqual(running.sharesBuilds('o/s'), false, 'and the helper still takes only commits');
      assert(fs.readFileSync(file).equals(before), 'the file is as it was');
    } finally {
      fs.chmodSync(cacheDir, 0o700);
    }
    running.allow('o/other');
    assert.strictEqual(running.sharesBuilds('o/s'), false, 'a later save of something else does not write the change that failed');
    assert.strictEqual(helper.createHelper(options).sharesBuilds('o/s'), false, 'nor does a helper started next see it');
    assert(JSON.parse(fs.readFileSync(file, 'utf8')).allow.includes('o/other'));
  },

  /**
   * A settings file that is there and cannot be read (not JSON, or not readable) is an error, for
   * a change as for a helper starting: it is left as it is, token included, and nothing is made
   * in its place.
   */
  async unreadable({ helper, root }) {
    const checkout = path.join(root, 'checkout');
    fs.mkdirSync(path.join(checkout, '.git'), { recursive: true });
    const cacheDir = path.join(root, 'cache');
    const file = path.join(cacheDir, 'config.json');
    const options = { cacheDir, sandbox: false, log: () => {} };
    const running = helper.createHelper(options);
    running.allow('o/s');
    running.link('o/s', checkout, { commitsOnly: true });
    const token = running.config.token;
    const good = fs.readFileSync(file);
    const cut = good.subarray(0, Math.floor(good.length / 2)); // (as a write cut short by another program would leave it)
    for (const [what, spoil] of [['not JSON', () => fs.writeFileSync(file, cut)], ['not readable', () => fs.chmodSync(file, 0o000)]]) {
      if (what === 'not readable' && process.getuid && process.getuid() === 0) continue;
      spoil();
      const bytes = () => { const mode = fs.statSync(file).mode; fs.chmodSync(file, 0o600); const read = fs.readFileSync(file); fs.chmodSync(file, mode & 0o777); return read; };
      const spoiled = bytes();
      assert.throws(() => running.allow('o/new'), /settings/, `${what}: a change is refused`);
      assert.throws(() => running.link('o/s', checkout, { commitsOnly: false }), /settings/, `${what}: a link too`);
      assert.throws(() => helper.createHelper(options), /settings/, `${what}: a helper does not start on them`);
      assert(bytes().equals(spoiled), `${what}: the file is left as it is`);
      assert.deepStrictEqual(fs.readdirSync(cacheDir).filter((name) => name.startsWith('config.json')), ['config.json'], `${what}: nothing beside it`);
      fs.chmodSync(file, 0o600);
      fs.writeFileSync(file, good);
    }
    const after = helper.createHelper(options);
    assert.strictEqual(after.config.token, token, 'the token is the one there was');
    assert(after.config.allow.includes('o/s') && !after.config.allow.includes('o/new'), 'and so are the allowed repositories');
    assert.strictEqual(after.sharesBuilds('o/s'), false, 'and the link');
  },

  /**
   * The lock is its owner's until it lets go, however long it has had it: one whose owner lives
   * is not taken away for its age (a paused writer that resumed would write over a newer file).
   * A writer waits for it for a while, then gives up and changes nothing. One whose owner has
   * ended is removed.
   */
  async liveLock({ helper, root }) {
    const cacheDir = path.join(root, 'cache');
    const file = path.join(cacheDir, 'config.json');
    const lock = `${file}.lock`;
    const waitMs = 400;
    const writer = helper.createHelper({ cacheDir, sandbox: false, log: () => {}, settingsLockWaitMs: waitMs });
    // (The owner: a process that is alive, and has had the lock for a minute.)
    const owner = spawn('sleep', ['60'], { stdio: 'ignore' });
    await new Promise((resolve) => owner.on('spawn', resolve));
    try {
      const held = JSON.stringify({ pid: owner.pid, owner: 'paused' });
      fs.writeFileSync(lock, held);
      const longAgo = new Date(Date.now() - 60 * 1000);
      fs.utimesSync(lock, longAgo, longAgo);
      const before = fs.readFileSync(file);
      const started = Date.now();
      assert.throws(() => writer.allow('o/blocked'), new RegExp(`process ${owner.pid}`), 'the writer gives up, saying who holds the lock');
      const waited = Date.now() - started;
      assert(waited >= waitMs - 50 && waited < waitMs + 5000, `after its time to wait (${waited} ms)`);
      assert.strictEqual(fs.readFileSync(lock, 'utf8'), held, 'the lock is still its owner\'s');
      assert(fs.readFileSync(file).equals(before), 'and nothing was written');
      assert(!writer.config.allow.includes('o/blocked'));
      owner.kill('SIGKILL');
      await new Promise((resolve) => owner.on('exit', resolve));
      writer.allow('o/after');
      assert(JSON.parse(fs.readFileSync(file, 'utf8')).allow.includes('o/after'), 'a lock whose owner has ended is removed');
      assert(!fs.existsSync(lock), 'and the writer let go of its own');
    } finally {
      owner.kill('SIGKILL');
    }
  },
};

/** Run the scenarios (`only`: some of them, by name), each in a temporary folder of its own. */
export async function run({ helperDir = path.join(here, '..', 'helper'), only = null } = {}) {
  const helper = await import(pathToFileURL(path.join(helperDir, 'lean-lens-helper.mjs')).href);
  const failed = [];
  for (const [name, scenario] of Object.entries(scenarios)) {
    if (only && !only.includes(name)) continue;
    const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), `lean-lens-settings-${name}-`)));
    try {
      await scenario({ helper, root });
    } catch (error) {
      failed.push(`${name}: ${error.message}`);
    } finally {
      try { fs.chmodSync(path.join(root, 'cache'), 0o700); } catch { /* not there */ }
      fs.rmSync(root, { recursive: true, force: true });
    }
  }
  return failed;
}

// The one road to the network that a project's code gets on macOS while its dependencies are
// fetched: a proxy of the helper's own, on this machine, that only makes https connections
// to other machines.
//
// The sandbox cannot draw that line itself. In its rules a host is `*` or `localhost` and
// nothing else. So it cannot refuse the local network or any other range of addresses, it
// cannot hold a connection to the address a name was checked at, and it says nothing of what
// it refused. Nor did the one line it can draw hold where it was needed. With
// `(remote tcp "*:P")` allowed and `(remote ip "localhost:*")` refused, a program listening
// on this machine at that same port P was reached from the sandbox on 17 of 30 ports tried
// (macOS 26; high ports standing in for 443, which takes root to listen on). So the code is
// allowed one thing only, to reach this proxy, and the proxy decides where a connection may
// go. It looks the name up itself, refuses an address that is this machine or on a network
// this machine is on, and connects to the very address it checked.
//
// The proxy is not on the network at all. It listens on a socket that is a file (a Unix
// domain socket), in a folder of the helper's own, and the sandbox's rule names that file:
// the code can make no TCP connection whatever, not even to this machine. A port would be a
// number that someone else can come to hold: once the helper is gone, whatever listened there
// next would be within reach of a program the code left running, whose sandbox goes on
// allowing that number. The file goes with the helper, and nobody comes to listen at a path
// with a random name in a folder that only the user's own programs could make again.
//
// It speaks SOCKS5, which is what curl (7.84 and later) and git (2.47 and later) can speak
// through such a socket, when `ALL_PROXY` and the like name it as
// `socks5h://name:password@localhost/path/of/the/socket`. The client says a host's name and a
// port and the proxy connects there. What goes through a connection is not read and not logged.
//
// An older git drops the path from that address and tries port 1080 of this machine instead.
// For it the proxy can listen on a port after all (`tcp`), with the weakness described, when
// the reader asks for that (`--proxy-port-fallback`); otherwise the helper fetches nothing.
//
// The proxy also decides when: it serves a step of a run while that step lasts, and nobody
// afterwards (see `startFetchProxy`).

import { createHash, randomBytes } from 'node:crypto';
import dns from 'node:dns';
import { mkdtempSync, realpathSync, rmSync } from 'node:fs';
import net from 'node:net';
import { networkInterfaces, tmpdir } from 'node:os';
import path from 'node:path';

const HTTPS_PORT = 443;
// More tunnels at once than a fetch of dependencies opens (Mathlib's `cache get` runs curl with
// a few dozen connections), and few enough that the code cannot use up the helper's sockets.
const MAX_TUNNELS = 128;
// A tunnel that carries nothing for this long is closed.
const IDLE_MS = 2 * 60 * 1000;
const CONNECT_TIMEOUT_MS = 20 * 1000;
// A connection that has not said what it wants after this long is closed.
const SILENT_MS = 15 * 1000;
// Connections at once to the proxy, tunnels and others.
const MAX_CONNECTIONS = 1024;
// The name that goes with a session's password. It says nothing: the password is what counts.
const PROXY_USER = 'lean-lens';
// Refusals are logged, a few of them: the code decides how many there are.
const REFUSALS_LOGGED = 12;
// The longest path a socket can have (the system's limit is 104 bytes on macOS, 108 on Linux).
const MAX_SOCKET_PATH = 100;
// What a client says before its connection is made is short: more than this is not SOCKS5.
const MAX_GREETING = 1024;

// SOCKS5 (RFC 1928, and RFC 1929 for the name and password), as far as it is used here.
const SOCKS = 5;
const AUTH_PASSWORD = 2;
const AUTH_NONE_ACCEPTABLE = 0xff;
const REPLY = { ok: 0, failure: 1, notAllowed: 2, hostUnreachable: 4, refused: 5, commandNotSupported: 7 };
const reply = (code) => Buffer.from([SOCKS, code, 0, 1, 0, 0, 0, 0, 0, 0]);

/** The four bytes of an IPv4 address written the plain way (`192.0.2.1`), or null. */
function ipv4Bytes(text) {
  const match = /^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/.exec(text);
  if (!match) return null;
  const bytes = match.slice(1).map(Number);
  return bytes.every((byte) => byte <= 255) ? bytes : null;
}

/** The sixteen bytes of an IPv6 address, or null. An address with a zone (`fe80::1%en0`) is not one. */
function ipv6Bytes(text) {
  if (!net.isIPv6(text) || text.includes('%')) return null;
  // The last 32 bits may be written as an IPv4 address (`::ffff:192.0.2.1`): as two groups then.
  const lastColon = text.lastIndexOf(':');
  const dotted = ipv4Bytes(text.slice(lastColon + 1));
  const hex = dotted
    ? `${text.slice(0, lastColon + 1)}${((dotted[0] << 8) | dotted[1]).toString(16)}:${((dotted[2] << 8) | dotted[3]).toString(16)}`
    : text;
  const groups = (part) => (part ? part.split(':').map((group) => Number.parseInt(group, 16)) : []);
  let words;
  if (hex.includes('::')) {
    const [left, right] = hex.split('::').map(groups);
    if (left.length + right.length > 7) return null;
    words = [...left, ...new Array(8 - left.length - right.length).fill(0), ...right];
  } else {
    words = groups(hex);
  }
  if (words.length !== 8 || words.some((word) => !(word >= 0 && word <= 0xffff))) return null;
  return words.flatMap((word) => [word >> 8, word & 0xff]);
}

/** Why an IPv4 address (four bytes) is not another machine out on the internet, or null when it is one. */
function ipv4Refusal([a, b, c]) {
  if (a === 0) return 'this network (0.0.0.0/8)';
  if (a === 127) return 'this machine (loopback)';
  if (a === 10 || (a === 172 && b >= 16 && b <= 31) || (a === 192 && b === 168)) return 'a private network';
  if (a === 100 && b >= 64 && b <= 127) return 'a carrier\'s private network (100.64.0.0/10)';
  if (a === 169 && b === 254) return 'the local link';
  if (a === 192 && b === 0 && c === 0) return 'a reserved range (192.0.0.0/24)';
  if (a === 198 && (b === 18 || b === 19)) return 'a reserved range (198.18.0.0/15)';
  if (a >= 224 && a <= 239) return 'a multicast address';
  if (a >= 240) return 'a reserved range (240.0.0.0/4)';
  return null;
}

/**
 * Why a connection to an address is refused, or null when the address is another machine out
 * on the internet. Refused: this machine (loopback, the unspecified address, its own
 * addresses), the networks it is on, private networks (10/8, 172.16/12, 192.168/16,
 * 100.64/10, fc00::/7), the local link, multicast, reserved ranges, and any IPv6 address that
 * stands for another one (`::ffff:127.0.0.1`, NAT64, 6to4, Teredo). Whatever is not an
 * address at all is refused too.
 *
 * `own` is this machine's network interfaces: addresses (`192.0.2.7`), or addresses with the
 * length of their network's prefix (`192.0.2.7/24`), which stands for that whole network. A
 * local network need not have private addresses: a machine with a public address shares its
 * subnet with its neighbours, and with IPv6 that is the usual case.
 */
export function refusalFor(address, own = []) {
  const text = String(address);
  const bytes = ipv4Bytes(text) || ipv6Bytes(text);
  if (!bytes) return 'not an address';
  const inner = embedded(bytes);
  const general = inner.length === 4 ? ipv4Refusal(inner) : ipv6Refusal(inner);
  if (general) return general;
  for (const entry of own) {
    const [theirs, length] = String(entry).split('/');
    const other = ipv4Bytes(theirs) || ipv6Bytes(theirs.split('%')[0]);
    if (!other) continue;
    const base = embedded(other);
    if (base.length !== inner.length) continue;
    if (base.every((byte, i) => byte === inner[i])) return 'this machine';
    // (Not a prefix so short that it is no local network: an interface that routes
    // everything, as a VPN's may, would otherwise have every address refused.)
    const prefix = Number(length);
    if (!Number.isInteger(prefix) || prefix < (base.length === 4 ? 8 : 16) || prefix > base.length * 8) continue;
    const within = base.every((byte, i) => {
      const bits = Math.min(8, Math.max(0, prefix - i * 8));
      const mask = (0xff << (8 - bits)) & 0xff;
      return (byte & mask) === (inner[i] & mask);
    });
    if (within) return 'on a network this machine is on';
  }
  return null;
}

/** The same for an IPv6 address (sixteen bytes) that carries no IPv4 address. */
function ipv6Refusal(v6) {
  if (v6.every((byte) => byte === 0)) return 'the unspecified address';
  if (v6.slice(0, 15).every((byte) => byte === 0) && v6[15] === 1) return 'this machine (loopback)';
  if ((v6[0] & 0xfe) === 0xfc) return 'a private network (fc00::/7)';
  if (v6[0] === 0xfe && (v6[1] & 0xc0) === 0x80) return 'the local link';
  if (v6[0] === 0xff) return 'a multicast address';
  // Addresses out on the internet are all in 2000::/3. The rest is reserved.
  if ((v6[0] & 0xe0) !== 0x20) return 'a reserved range';
  // Teredo (2001::/32) reaches an IPv4 address named inside it, through a relay.
  if (v6[0] === 0x20 && v6[1] === 0x01 && v6[2] === 0 && v6[3] === 0) return 'a tunnel to another address (Teredo)';
  return null;
}

/**
 * The IPv4 address an IPv6 address stands for, as four bytes, when it is one of the forms that
 * carry one: IPv4-mapped (`::ffff:a.b.c.d`), IPv4-compatible (`::a.b.c.d`), NAT64
 * (`64:ff9b::a.b.c.d`) and 6to4 (`2002:AABB:CCDD::`). Otherwise the bytes as given.
 */
function embedded(bytes) {
  if (bytes.length !== 16) return bytes;
  const zero = (from, to) => bytes.slice(from, to).every((byte) => byte === 0);
  if (zero(0, 10) && bytes[10] === 0xff && bytes[11] === 0xff) return bytes.slice(12);
  if (zero(0, 12) && !(zero(12, 15) && bytes[15] <= 1)) return bytes.slice(12);
  if (bytes[0] === 0x00 && bytes[1] === 0x64 && bytes[2] === 0xff && bytes[3] === 0x9b && zero(4, 12)) return bytes.slice(12);
  if (bytes[0] === 0x20 && bytes[1] === 0x02) return bytes.slice(2, 6);
  return bytes;
}

/** This machine's network interfaces, each as its address with its network's prefix length (`192.0.2.7/24`). */
const ownNetworks = () => Object.values(networkInterfaces()).flat().filter(Boolean).map((entry) => entry.cidr || entry.address);

/** What a `CONNECT` request names: `{host, port}` from `host:port` or `[v6]:port`, or null. */
export function targetOf(authority) {
  const match = /^(?:\[([0-9A-Fa-f:.]+)\]|([A-Za-z0-9._-]+)):(\d{1,5})$/.exec(String(authority || ''));
  if (!match) return null;
  const host = match[1] || match[2];
  if (host.length > 253) return null;
  return { host, port: Number(match[3]) };
}

// Text for a line of the helper's log: short, and with nothing in it that a terminal would
// act on.
const plain = (text) => String(text).replace(/[^\x20-\x7e]/g, '?').slice(0, 120);

/** What is written down for a refused request that names no host and port that can be read. */
export const UNREADABLE_TARGET = '(a request that names no host and port)';

/**
 * What is written down of a request that was refused: the host and the port it names
 * (`example.com:80`), and nothing else. What a request asks for is the project's code's to
 * choose, and goes to the terminal and into the error the extension shows: a host that is
 * not letters, digits, dots and dashes, or an address, is not written down at all.
 */
export function refusedTarget(asked) {
  const target = targetOf(asked);
  if (!target) return UNREADABLE_TARGET;
  return `${target.host.includes(':') ? `[${target.host}]` : target.host}:${target.port}`;
}

const digest = (text) => createHash('sha256').update(text).digest('hex');

/**
 * What a client asks for once it has given its password, read from the bytes it sent:
 * `{asked, command, rest}` (`asked` as `host:port` or `[v6]:port`, `rest` what it sent after),
 * null while there is not enough of it yet, or `{bad: true}` when it is not a SOCKS5 request.
 */
function requestOf(bytes) {
  if (bytes.length < 5) return null;
  if (bytes[0] !== SOCKS) return { bad: true };
  const kind = bytes[3];
  const length = kind === 1 ? 4 : kind === 4 ? 16 : kind === 3 ? 1 + bytes[4] : -1;
  if (length < 0) return { bad: true };
  if (bytes.length < 4 + length + 2) return null;
  const address = bytes.subarray(4, 4 + length);
  const port = bytes.readUInt16BE(4 + length);
  const host = kind === 1 ? [...address].join('.')
    // (An IPv6 address in its usual short form, `[::1]`: the URL parser writes it so.)
    : kind === 4 ? new URL(`http://[${Array.from({ length: 8 }, (_, i) => address.readUInt16BE(2 * i).toString(16)).join(':')}]/`).host
      : address.subarray(1).toString('latin1');
  return { asked: `${host}:${port}`, command: bytes[1], rest: bytes.subarray(4 + length + 2) };
}

/**
 * Start the proxy: on a socket that is a file, in a new folder of its own that only this user
 * can enter, or with `tcp` on a port the system picks, on 127.0.0.1 and with the same number
 * on ::1. (A sandbox's rule for a port names it on `localhost`, which is both. Left free on
 * ::1, that port could be taken by some other program, which the code would then reach.)
 *
 * The proxy is started once and stays where it is for as long as the helper runs. What comes
 * and goes is who may use it: `session()` opens it for one step of one run and gives the
 * address to hand to that step's programs, with a name and a password in it that no other
 * step gets. Closing the session ends its connections and makes the password worthless. That
 * is what takes the network away when a step is over. A program the step left running cannot
 * be found for certain (it may have left its process group, and macOS has nothing to list
 * what is in a sandbox), and its sandbox still lets it reach the proxy. But the proxy answers
 * nothing to a password of a step that is over, and a later step's password it cannot read:
 * that one is in the environment of processes of another sandbox. And when the helper stops,
 * the socket is removed, and there is nothing left that such a program can reach. (With `tcp`
 * there is: the port, and whoever listens there next.)
 *
 * To a session's programs it answers a request to connect to port 443 of a host by
 * connecting there when that is another machine out on the internet (see `refusalFor`), and
 * everything else with a refusal.
 *
 * @param {object} options
 *   `tcp`: listen on a port rather than on a socket file;
 *   `log`: where it is noted that a program used a password no longer good;
 *   `allowTarget(host, port)`: for tests only, a target that is let through whatever it is;
 *   `lookup`, `own`, `firstPort` (the port tried first), `maxTunnels` (of one session at a
 *   time), `idleMs`, `connectTimeoutMs`, `silentMs`, `folder` (where the socket's own folder
 *   is made): for tests too.
 * @returns a promise of `{socket, port, both, session, close}`: `socket` is the file's path
 *   (its real one, which is what a sandbox's rule must name) and `port` null, or with `tcp`
 *   the other way round, and `both` whether it listens on ::1 as well.
 *   `session({log})` gives `{url, refusals, close}`: `log` is where its refusals are noted,
 *   `refusals()` the first few connections it refused, as `{target, why}` (the target as
 *   `refusedTarget` gives it).
 */
export function startFetchProxy({ tcp = false, log = () => {}, allowTarget = null, lookup = dns.promises.lookup, own = ownNetworks, firstPort = 0, maxTunnels = MAX_TUNNELS, idleMs = IDLE_MS, connectTimeoutMs = CONNECT_TIMEOUT_MS, silentMs = SILENT_MS, folder = tmpdir() } = {}) {
  // Every connection, to end them all when the proxy stops.
  const sockets = new Set();
  // The sessions that are open, each under the digest of the name and password it was given.
  const sessions = new Map();
  let staleNoted = false;

  const refused = (session, asked, why) => {
    const target = refusedTarget(asked);
    session.refusals += 1;
    if (session.first.length < 5) session.first.push({ target: plain(target), why: plain(why) });
    if (session.refusals <= REFUSALS_LOGGED) session.log(`The project's code asked for a connection to ${plain(target)}, which was refused: ${why}`);
    if (session.refusals === REFUSALS_LOGGED) session.log('(Further refusals during this step are not listed.)');
  };

  /** A server that answers as the proxy does. */
  const makeServer = () => {
    const server = net.createServer(serve);
    // No more connections than a few steps at once make: the proxy stays open between
    // steps, where a program left running can still connect to it.
    server.maxConnections = MAX_CONNECTIONS;
    // (The proxy alone does not keep the helper running.)
    server.unref();
    return server;
  };

  /** Where a connection may go: `{addresses}`, in the order to try them, or `{refusal}`. */
  async function resolve(host, port) {
    const exempt = Boolean(allowTarget && allowTarget(host, port));
    if (port !== HTTPS_PORT && !exempt) return { refusal: 'only port 443 (https) is fetched' };
    const networks = own();
    let found;
    if (net.isIP(host)) {
      found = [{ address: host }];
    } else {
      try {
        found = await lookup(host, { all: true });
      } catch {
        return { refusal: 'the name was not found', code: REPLY.hostUnreachable };
      }
    }
    // The addresses that may be reached. They are the ones connected to: the name is not
    // looked up a second time, when it could give another answer.
    let why = 'the name has no address';
    const addresses = [];
    for (const { address } of found) {
      const refusal = exempt ? null : refusalFor(address, networks);
      if (!refusal) addresses.push(address); else why = `${address} is ${refusal}`;
    }
    return addresses.length ? { addresses } : { refusal: why };
  }

  /** One connection to the proxy: who it is, what it wants, and then the tunnel. */
  function serve(client) {
    sockets.add(client);
    client.on('close', () => sockets.delete(client));
    client.on('error', () => client.destroy());
    // None is kept that does not say what it wants, and in time: `silentMs` from when it
    // connected, however much it has sent by then. (Not from its last byte: a program could
    // then hold a connection for hours by sending one byte at a time, and enough of those
    // are all the connections there are.)
    const deadline = setTimeout(() => client.destroy(), silentMs);
    client.on('close', () => clearTimeout(deadline));
    let bytes = Buffer.alloc(0);
    let session = null;
    // What is waited for: the ways it can say who it is, its name and password, its request.
    let stage = 'methods';
    const take = (count) => { bytes = bytes.subarray(count); };
    const read = (chunk) => {
      bytes = Buffer.concat([bytes, chunk]);
      if (bytes.length > MAX_GREETING) { client.destroy(); return; }
      if (stage === 'methods') {
        // A client that speaks something else: closed without a word.
        if (bytes[0] !== SOCKS) { client.destroy(); return; }
        if (bytes.length < 2 || bytes.length < 2 + bytes[1]) return;
        const offered = bytes.subarray(2, 2 + bytes[1]);
        take(2 + bytes[1]);
        if (!offered.includes(AUTH_PASSWORD)) { client.end(Buffer.from([SOCKS, AUTH_NONE_ACCEPTABLE])); return; }
        client.write(Buffer.from([SOCKS, AUTH_PASSWORD]));
        stage = 'password';
      }
      if (stage === 'password') {
        if (bytes.length < 2 || bytes.length < 3 + bytes[1] || bytes.length < 3 + bytes[1] + bytes[2 + bytes[1]]) return;
        const end = 3 + bytes[1] + bytes[2 + bytes[1]];
        session = bytes[0] === 1 ? sessions.get(digest(bytes.subarray(1, end))) || null : null;
        take(end);
        if (!session) {
          // A password that is none of the open sessions': most likely one of a step that is
          // over, sent by a program that step left running. Said once: that program decides
          // how often.
          if (!staleNoted) {
            staleNoted = true;
            log('A program asked the fetching proxy for a connection outside the step it was started for, and was refused. (Further ones are not listed.)');
          }
          client.end(Buffer.from([1, 1]));
          return;
        }
        // From here on the connection is its session's, and ends with it.
        session.sockets.add(client);
        client.on('close', () => session.sockets.delete(client));
        client.write(Buffer.from([1, 0]));
        stage = 'request';
      }
      if (stage === 'request') {
        const request = requestOf(bytes);
        if (!request) return;
        client.removeListener('data', read);
        // (What it sends from here on is the tunnel's, once there is one.)
        client.pause();
        clearTimeout(deadline);
        stage = 'tunnel';
        if (request.bad) { client.destroy(); return; }
        tunnel(session, client, request);
      }
    };
    client.on('data', read);
  }

  function tunnel(session, client, { asked, command, rest }) {
    const answer = (code) => client.end(reply(code));
    if (command !== 1) { refused(session, asked, 'only connections out are made'); answer(REPLY.commandNotSupported); return; }
    const target = targetOf(asked);
    if (!target) { refused(session, asked, 'not a host and a port'); answer(REPLY.notAllowed); return; }
    if (session.tunnels >= maxTunnels) { answer(REPLY.failure); return; }
    session.tunnels += 1;
    let counted = true;
    const release = () => { if (counted) { counted = false; session.tunnels -= 1; } };
    client.on('close', release);
    // (Looking a name up and connecting take their own time: see `connectTimeoutMs`.)
    client.setTimeout(0);
    resolve(target.host, target.port).then(({ addresses, refusal, code }) => {
      if (client.destroyed) return;
      if (refusal) {
        refused(session, asked, refusal);
        answer(code || REPLY.notAllowed);
        return;
      }
      // One address after the other, as curl and git do themselves when a name has several
      // (IPv6 first, say, on a network that has none): the next one when a connection cannot
      // be made, and only after the last one the word that none could.
      const attempt = (index) => {
        if (client.destroyed) return;
        if (index >= addresses.length) { answer(REPLY.refused); return; }
        const remote = net.connect({ host: addresses[index], port: target.port });
        sockets.add(remote);
        let connected = false;
        let moved = false;
        const next = () => {
          if (moved) return;
          moved = true;
          remote.destroy();
          attempt(index + 1);
        };
        const stop = () => { remote.destroy(); client.destroy(); };
        const whenClientCloses = () => remote.destroy();
        client.on('close', whenClientCloses);
        remote.setTimeout(connectTimeoutMs, next);
        remote.on('error', () => { if (connected) client.destroy(); else next(); });
        remote.on('close', () => {
          sockets.delete(remote);
          client.removeListener('close', whenClientCloses);
          if (connected) client.destroy();
        });
        remote.on('connect', () => {
          // (The session ended while the connection was being made: its side is gone.)
          if (client.destroyed) { remote.destroy(); return; }
          connected = true;
          client.write(reply(REPLY.ok));
          if (rest.length) remote.write(rest);
          remote.removeAllListeners('timeout');
          remote.setTimeout(idleMs, stop);
          client.setTimeout(idleMs, stop);
          remote.pipe(client);
          client.pipe(remote);
        });
      };
      attempt(0);
    }, () => client.destroy());
  }

  const listen = (server, ...where) => new Promise((done, fail) => {
    server.once('error', fail);
    server.listen(...where, () => { server.removeListener('error', fail); done(server.address()); });
  });
  const shut = (server) => { try { server.close(); } catch { /* it never listened */ } };

  /** Listen on both loopback addresses with one port number: `{servers, port, both}`. */
  async function openPort() {
    for (let tries = 0; ; tries++) {
      const first = makeServer();
      const { port } = await listen(first, tries ? 0 : firstPort, '127.0.0.1');
      const second = makeServer();
      try {
        await listen(second, port, '::1');
        return { servers: [first, second], port, both: true };
      } catch (error) {
        shut(second);
        // A machine without IPv6: nobody else can listen there either.
        if (error.code === 'EADDRNOTAVAIL' || error.code === 'EAFNOSUPPORT') return { servers: [first], port, both: false };
        shut(first);
        // The number is taken on ::1 (`EADDRINUSE`): another one, a few times over.
        if (error.code !== 'EADDRINUSE' || tries >= 20) throw error;
      }
    }
  }

  /** Listen on a socket file in a new folder: `{servers, socket, own}` (`own`: the folder). */
  async function openSocket() {
    // (`mkdtemp` makes the folder for this user alone, under a name nobody can guess.)
    const made = realpathSync(mkdtempSync(path.join(folder, 'lean-lens-')));
    const socket = path.join(made, 'proxy');
    try {
      if (Buffer.byteLength(socket) > MAX_SOCKET_PATH) throw new Error(`The path for the fetching proxy's socket is too long (${socket}): the temporary folder's path has to be shorter`);
      // (It goes into the proxy's URL as it is, so it may hold no character a URL would read.)
      if (!/^[A-Za-z0-9/._-]+$/.test(socket)) throw new Error(`The path for the fetching proxy's socket (${socket}) has characters a proxy URL cannot carry: the temporary folder's path may use only letters, digits and / . _ -`);
      const server = makeServer();
      await listen(server, socket);
      return { servers: [server], socket, made };
    } catch (error) {
      rmSync(made, { recursive: true, force: true });
      throw error;
    }
  }

  return (tcp ? openPort() : openSocket()).then(({ servers, port = null, both = false, socket = null, made = null }) => ({
    socket,
    port,
    both,
    /** Open the proxy for one step: see above. */
    session({ log: sessionLog = () => {} } = {}) {
      const password = randomBytes(24).toString('base64url');
      // (As the client sends them: each with its length before it.)
      const key = digest(Buffer.concat([Buffer.from([PROXY_USER.length]), Buffer.from(PROXY_USER), Buffer.from([password.length]), Buffer.from(password)]));
      const session = { log: sessionLog, sockets: new Set(), tunnels: 0, refusals: 0, first: [] };
      sessions.set(key, session);
      return {
        // (`socks5h`: the proxy looks names up, not the client, which has no way to.)
        url: `socks5h://${PROXY_USER}:${password}@${socket ? `localhost${socket}` : `127.0.0.1:${port}`}`,
        refusals: () => session.first.slice(),
        /** End the step's connections, and its way to make new ones. */
        close() {
          sessions.delete(key);
          for (const client of session.sockets) client.destroy();
        },
      };
    },
    /** Stop the proxy, and the connections through it. Its socket is gone from then on. */
    close() {
      sessions.clear();
      servers.forEach(shut);
      for (const each of sockets) each.destroy();
      if (made) rmSync(made, { recursive: true, force: true });
    },
  }));
}

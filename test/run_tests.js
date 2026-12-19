/**
 * Automated test suite for the Lean Lens Chrome extension.
 * Tests tokenizer, PR diff scanner, builtins database, and HTML rendering.
 */

const assert = require('assert');
const fs = require('fs');
const path = require('path');
const vm = require('vm');

console.log("=== Running Lean Lens Test Suite ===\n");

// Setup minimal DOM simulation in VM context
const context = {
  console: console,
  addEventListener: () => {},
  document: {},
  Node: { TEXT_NODE: 3, ELEMENT_NODE: 1 },
  setTimeout: setTimeout,
  clearTimeout: clearTimeout,
  Date: Date
};
context.window = context;
context.self = context; // the service worker reaches shared scripts through `self`

function loadScript(relPath) {
  const fullPath = path.join(__dirname, '..', relPath);
  const code = fs.readFileSync(fullPath, 'utf8');
  vm.runInNewContext(code, context);
}

// 1. Test Builtins Database
console.log("1. Testing Builtins Database...");
loadScript('content/builtins_db.js');
const builtins = context.VersoBuiltins;
assert(builtins, "VersoBuiltins should be defined");

// Test tactics
const simp = builtins.get("simp");
assert(simp && simp.kind === "tactic", "simp should be recognized as tactic");
assert(simp.docstring.includes("simplifier"), "simp docstring should be detailed");

const rw = builtins.get("rw");
assert(rw && rw.kind === "tactic", "rw should be recognized as tactic");

const omega = builtins.get("omega");
assert(omega && omega.kind === "tactic", "omega should be recognized as tactic");

// Test types
const nat = builtins.get("Nat");
assert(nat && nat.kind === "inductive", "Nat should be recognized as inductive type");

const finsetSum = builtins.get("Finset.sum");
assert(finsetSum && finsetSum.name === "Finset.sum", "Finset.sum should be found");

// Builtins should NOT contain arbitrary Mathlib domain definitions (they should be resolved dynamically)
assert(!builtins.get("ZeroAtFilter"), "ZeroAtFilter should NOT be hardcoded into builtins");
assert(!builtins.get("BoundedAtFilter"), "BoundedAtFilter should NOT be hardcoded into builtins");

console.log("   ✓ Builtins DB verified: contains only core tactics and prelude primitives.\n");

// 2. Test Tokenizer Logic
console.log("2. Testing Lean Tokenizer...");
loadScript('content/lean_tokenizer.js');
const tokenizer = context.LeanTokenizer;
assert(tokenizer, "LeanTokenizer should be defined");

function mockTextNode(text) {
  return {
    nodeType: 3,
    nodeValue: text
  };
}

// Extract simple token
const res1 = tokenizer.extractTokenAt(mockTextNode("lemma continuous_extend_dense (hd : Dense s)"), 8);
assert(res1 && res1.token === "continuous_extend_dense", `Expected continuous_extend_dense, got ${res1?.token}`);

// Extract dotted token
const res2 = tokenizer.extractTokenAt(mockTextNode("  Finset.sum s (fun i => f i)"), 4);
assert(res2 && res2.token === "Finset", `Expected Finset, got ${res2?.token}`);
assert(res2.subToken === "Finset", `Expected subToken Finset, got ${res2.subToken}`);

const res3 = tokenizer.extractTokenAt(mockTextNode("  Finset.sum s (fun i => f i)"), 11);
assert(res3 && res3.token === "Finset.sum", `Expected Finset.sum, got ${res3?.token}`);
assert(res3.subToken === "sum", `Expected subToken sum, got ${res3.subToken}`);

// Reject pure number
const resNum = tokenizer.extractTokenAt(mockTextNode("  have h : 12345 = 12345 := rfl"), 13);
assert(resNum === null, "Pure numbers should return null");

// Token with prime
const resPrime = tokenizer.extractTokenAt(mockTextNode("  have h' : x' = y' := rfl"), 9);
assert(resPrime && resPrime.token === "h'", `Expected h', got ${resPrime?.token}`);

// Extract token from full line across dots
const lineSnippet = "  lemma foo (h : FunctionsBoundedAtImInfty.easy_lemma f)";
// Index 25 is on "FunctionsBoundedAtImInfty"
const tokenNamespace = tokenizer.extractTokenFromLine(lineSnippet, 25);
assert(tokenNamespace && tokenNamespace.token === "FunctionsBoundedAtImInfty",
  `Expected FunctionsBoundedAtImInfty, got ${tokenNamespace?.token}`);

// Index 45 is on "easy_lemma"
const tokenLemma = tokenizer.extractTokenFromLine(lineSnippet, 45);
assert(tokenLemma && tokenLemma.token === "FunctionsBoundedAtImInfty.easy_lemma",
  `Expected FunctionsBoundedAtImInfty.easy_lemma, got ${tokenLemma?.token}`);

// Test fine-grained token extraction on dot chains (ZeroAtFilter.neg)
const dotLine = "  exact ZeroAtFilter.neg h";
// Hovering over "ZeroAtFilter" (index 12)
const hoverBase = tokenizer.extractTokenFromLine(dotLine, 12);
assert(hoverBase && hoverBase.token === "ZeroAtFilter", `Expected ZeroAtFilter, got ${hoverBase?.token}`);
assert(hoverBase.subToken === "ZeroAtFilter", `Expected subToken ZeroAtFilter, got ${hoverBase?.subToken}`);

// Hovering over "neg" (index 22)
const hoverLemma = tokenizer.extractTokenFromLine(dotLine, 22);
assert(hoverLemma && hoverLemma.token === "ZeroAtFilter.neg", `Expected ZeroAtFilter.neg, got ${hoverLemma?.token}`);
assert(hoverLemma.subToken === "neg", `Expected subToken neg, got ${hoverLemma?.subToken}`);

console.log("   ✓ Tokenizer verified: extracts simple, dotted, and fine-grained chain tokens.\n");

/**
 * A small DOM of elements `el(tag, attrs, children, text)` (`text` before the children), with
 * `closest`, `matches`, `querySelector(All)` for compound selectors (`td.blob-code`,
 * `[role="region"][aria-labelledby]`, `[data-diff-type="deletion"]`) and the element ids in `byId`.
 */
function miniDom() {
  const matches = (el, sel) => sel.split(',').some((one) => {
    const parts = one.trim().match(/^[a-z][\w-]*|\.[\w-]+|#[\w-]+|\[[\w-]+(?:[*$^]?="[^"]*")?\]/g) || [];
    return parts.length > 0 && parts.join('') === one.trim() && parts.every((p) => {
      if (p[0] === '.') return (el.className || '').split(/\s+/).includes(p.slice(1));
      if (p[0] === '#') return el.id === p.slice(1);
      if (p[0] === '[') {
        const [, name, op, value] = p.match(/^\[([\w-]+)(?:([*$^]?=)"([^"]*)")?\]$/);
        const v = el.attrs[name];
        if (v === undefined) return false;
        return !op || (op === '=' ? v === value : op === '*=' ? v.includes(value) : op === '$=' ? v.endsWith(value) : v.startsWith(value));
      }
      return el.tagName === p.toUpperCase();
    });
  });
  const byId = {};
  const el = (tag, attrs = {}, children = [], text = '') => {
    const below = () => children.flatMap((c) => [c, ...c.descendants()]);
    const sibling = (k) => (e.parentElement ? e.parentElement.children[e.parentElement.children.indexOf(e) + k] || null : null);
    const e = {
      nodeType: 1, tagName: tag.toUpperCase(), attrs, id: attrs.id || '', className: attrs.class || '', parentElement: null, children,
      classList: { contains: (c) => (attrs.class || '').split(/\s+/).includes(c) },
      get textContent() { return text + children.map((c) => c.textContent).join(''); },
      get previousElementSibling() { return sibling(-1); },
      get nextElementSibling() { return sibling(1); },
      descendants: below,
      getAttribute: (name) => (name in attrs ? attrs[name] : null),
      hasAttribute: (name) => name in attrs,
      matches: (sel) => matches(e, sel),
      closest(sel) { for (let n = e; n; n = n.parentElement) if (matches(n, sel)) return n; return null; },
      querySelectorAll: (sel) => below().filter((d) => matches(d, sel)),
      querySelector: (sel) => below().find((d) => matches(d, sel)) || null,
      contains(other) { for (let n = other; n; n = n.parentElement) if (n === e) return true; return false; }
    };
    if (attrs.id) byId[attrs.id] = e;
    for (const c of children) c.parentElement = e;
    return e;
  };
  return { el, byId };
}

// Where a hover may start: a Lean file's lines and Markdown's code, not the rest of the page
// (a review comment's "Add review comment" button showed `Lean.MacroScopesView.review`).
{
  const { el, byId } = miniDom();
  const saved = { document: context.document, location: context.location };
  context.document = { getElementById: (id) => byId[id] || null };
  const lean = (element, pathname = '/o/r/pull/7/changes') => {
    context.location = { pathname };
    return tokenizer.isInsideLeanContext(element);
  };

  // The newer diff view: a labelled region per file, its line numbers and code in `code`.
  const newerFile = (path) => {
    const code = el('span', { class: 'pl-k' }, [], 'theorem');
    const marker = el('span', { class: 'diff-text-marker' }, [], '+');
    const number = el('code', {}, [], '12');
    const plus = el('button', { 'aria-label': 'Comment on line' });
    const button = el('span', { class: 'label' }, [], 'Add review comment');
    const prose = el('p', {}, [], 'Leave a comment');
    const name = el('code', {}, [], `\u200e${path}\u200e`);
    const region = el('div', { role: 'region', 'aria-labelledby': `h-${path}` }, [
      el('h3', { id: `h-${path}` }, [el('a', {}, [name])]),
      // (On a pull request the table is in a `div.blob-wrapper.data.file`, which names no file.)
      el('div', { class: 'blob-wrapper data file' }, [el('table', { role: 'grid' }, [el('tbody', {}, [
        el('tr', { class: 'diff-line-row' }, [
          el('td', { class: 'diff-line-number', role: 'gridcell' }, [number]),
          el('td', { class: 'diff-text-cell', role: 'gridcell' }, [
            plus, el('code', { class: 'diff-text addition' }, [marker, el('div', { class: 'diff-text-inner' }, [code])])
          ])
        ]),
        el('tr', {}, [el('td', { colspan: '4' }, [el('form', {}, [prose, el('textarea'), el('button', {}, [button])])])])
      ])])])
    ]);
    return { region, code, marker, number, plus, button, prose, name };
  };
  const nf = newerFile('Mathlib/Foo.lean');
  assert(lean(nf.code) && lean(nf.marker), 'a Lean file\'s code in the newer diff is Lean');
  assert(!lean(nf.button), 'a review comment\'s button is not Lean');
  assert(!lean(nf.prose), 'a review comment form\'s prose is not Lean');
  assert(!lean(nf.number), 'a line\'s number (a `code`) is not Lean');
  assert(!lean(nf.plus), 'a line\'s comment button is not Lean');
  assert(!lean(nf.name), 'a file\'s name in its header (a `code`) is not Lean');
  assert(!lean(newerFile('lake-manifest.json').code), 'a JSON file\'s lines are not Lean');
  assert(lean(newerFile('Mathlib/My File.lean').code), 'a file the page names unclearly is taken as Lean');

  // A pull request's /changes view: the newer diff with hashed class names, its cells marked by
  // `data-diff-cell` (Lean-Korea/TeX-LEAN PR 513 showed no hovers at all).
  const prFile = (path) => {
    const code = el('span', { class: 'pl-k' }, [], 'import');
    const marker = el('span', { class: 'diffTextMarker__-vA2jp', 'data-diff-text-marker': 'true' }, [], '+');
    const hunk = el('div', { class: 'diffTextInner__YYVuoH', 'data-diff-text-inner': 'true' }, [], '@@ -1,6 +1,8 @@');
    const number = el('td', { class: 'newDiffLineNumber__zAip2k', 'data-diff-cell': 'line-number', 'data-line-number': '1' }, [], '1');
    const button = el('span', {}, [], 'Add review comment');
    el('div', { role: 'region', 'aria-labelledby': `pr-${path}` }, [
      el('h3', { id: `pr-${path}` }, [el('a', {}, [el('code', {}, [], `\u200e${path}\u200e`)])]),
      el('table', { role: 'grid' }, [el('tbody', {}, [
        el('tr', {}, [el('td', { class: 'diffHunkCell__gY06Xn', 'data-diff-cell': 'hunk' }, [el('code', { class: 'diffHunkText__ekEQZU' }, [hunk])])]),
        el('tr', {}, [
          el('td', { 'data-diff-cell': 'empty' }), number,
          el('td', { class: 'diffTextCell__iDACzF', 'data-diff-cell': 'text', 'data-line-number': '1' }, [
            el('code', { class: 'diffText__zi7oZU', 'data-diff-type': 'addition' }, [marker,
              el('div', { class: 'diffTextInner__YYVuoH', 'data-diff-text-inner': 'true' }, [code])])
          ])
        ]),
        el('tr', {}, [el('td', { colspan: '3' }, [el('form', {}, [el('button', {}, [button])])])])
      ])])
    ]);
    return { code, marker, hunk, number, button };
  };
  const pf = prFile('Formal/DF_0/DF_0_1.lean');
  assert(lean(pf.code) && lean(pf.marker) && lean(pf.hunk), 'a Lean file\'s code in a pull request\'s /changes view is Lean');
  assert(!lean(pf.number) && !lean(pf.button), 'its line numbers and a review comment\'s button are not Lean');
  assert(!lean(prFile('lakefile.toml').code), 'its TOML file\'s lines are not Lean');

  // The classic diff view: the file named by `data-tagsearch-path`, a comment form in its table.
  const classicFile = (path) => {
    const code = el('span', { class: 'pl-k' }, [], 'theorem');
    const button = el('button', { class: 'btn btn-primary' }, [], 'Add review comment');
    const prose = el('p', {}, [], 'Markdown is supported');
    const header = el('span', { class: 'Truncate' }, [], path);
    const file = el('div', { class: 'file', 'data-tagsearch-path': path }, [
      el('div', { class: 'file-header' }, [header]),
      el('table', { class: 'diff-table' }, [el('tbody', {}, [
        el('tr', {}, [el('td', { class: 'blob-num', 'data-line-number': '12' }),
          el('td', { class: 'blob-code blob-code-addition' }, [el('span', { class: 'blob-code-inner' }, [code])])]),
        el('tr', { class: 'inline-comments' }, [el('td', { class: 'line-comments' }, [el('form', {}, [prose, button])])])
      ])])
    ]);
    return { file, code, button, prose, header, num: file.children[1].children[0].children[0].children[0] };
  };
  const cf = classicFile('Mathlib/Foo.lean');
  assert(lean(cf.code, '/o/r/pull/7/files'), 'a Lean file\'s code in the classic diff is Lean');
  for (const k of ['button', 'prose', 'header', 'num']) assert(!lean(cf[k], '/o/r/pull/7/files'), `the classic diff's ${k} is not Lean`);
  assert(!lean(classicFile('README.md').code, '/o/r/pull/7/files'), 'a Markdown file\'s lines are not Lean');

  // Markdown: code blocks (unless in another language) and inline code, not prose or buttons.
  const leanBlock = el('span', {}, [], 'simp');
  const plainBlock = el('code', {}, [], 'simp');
  const shellBlock = el('span', {}, [], 'lake');
  const inline = el('code', {}, [], 'Nat.succ');
  const prose = el('p', {}, [inline], 'Use ');
  const copy = el('button', { 'aria-label': 'Copy' });
  el('div', { class: 'markdown-body' }, [
    el('div', { class: 'highlight highlight-source-lean4' }, [el('pre', {}, [leanBlock])]),
    el('div', { class: 'snippet-clipboard-content' }, [el('pre', {}, [plainBlock]), copy]),
    el('div', { class: 'highlight highlight-source-shell' }, [el('pre', {}, [shellBlock])]),
    prose
  ]);
  assert(lean(leanBlock) && lean(plainBlock) && lean(inline), 'Markdown\'s Lean code, unmarked blocks and inline code are Lean');
  assert(!lean(shellBlock), 'a shell block is not Lean');
  assert(!lean(prose) && !lean(copy), 'Markdown\'s prose and its copy button are not Lean');

  // A file page: the textarea over a Lean file's code; elsewhere, nothing but code.
  const area = el('textarea', { id: 'read-only-cursor-text-area' });
  assert(lean(area, '/o/r/blob/main/Foo.lean') && !lean(area, '/o/r/blob/main/README.md'), 'a file page\'s code is Lean for a Lean file');
  assert(!lean(el('span', {}, [], 'review')), 'text outside code is not Lean');
  assert(!lean(null), 'no element is not Lean');

  context.document = saved.document;
  if (saved.location === undefined) delete context.location;
  else context.location = saved.location;
  console.log("   ✓ Hovers start only in Lean code: not on GitHub's buttons, forms, headers or line numbers.\n");
}

// 3. Test PR Scanner Logic
console.log("3. Testing PR Scanner Regex & Declaration Parser...");
loadScript('content/pr_scanner.js');
const prScanner = context.LeanPRScanner;
assert(prScanner, "LeanPRScanner should be defined");

// Mock container with rows
const mockRows = [
  { textContent: "+/-- Extension lemma for continuous maps on dense subspaces. -/", classList: { contains: () => false }, getAttribute: () => null },
  { textContent: "+lemma continuous_extend_dense (hd : Dense s) (hf : Continuous f) : Continuous (Dense.extend hd f) := by", classList: { contains: () => false }, getAttribute: () => "123" },
  { textContent: "+  intro x", classList: { contains: () => false }, getAttribute: () => "124" },
  { textContent: "+/-- Lift a dense subspace homomorphism. -/", classList: { contains: () => false }, getAttribute: () => null },
  { textContent: "+def DenseSubspace.lift (s : Finset Nat) : Real :=", classList: { contains: () => false }, getAttribute: () => "46" }
];

const mockContainer = {
  querySelectorAll: (selector) => mockRows
};

prScanner.scanDiffLines(mockContainer, "Mathlib/Topology/Maps.lean");

const foundLemma = prScanner.find("continuous_extend_dense");
assert(foundLemma, "PR scanner should find continuous_extend_dense");
assert(foundLemma.kind === "lemma", `Expected kind lemma, got ${foundLemma.kind}`);
assert(foundLemma.docstring.includes("Extension lemma"), `Docstring mismatch: ${foundLemma.docstring}`);
assert(foundLemma.lineNumber === 123, `Line number mismatch: ${foundLemma.lineNumber}`);

const foundDef = prScanner.find("DenseSubspace.lift");
assert(foundDef, "PR scanner should find DenseSubspace.lift");
assert(foundDef.kind === "def", `Expected kind def, got ${foundDef.kind}`);
assert(foundDef.docstring.includes("Lift a dense subspace"), `Docstring mismatch: ${foundDef.docstring}`);

console.log("   ✓ PR Scanner verified: successfully parses PR declarations, kinds, and docstrings.\n");

// 4. Test Lean Syntax Highlighter
console.log("4. Testing Lean Syntax Highlighter (highlightLean)...");
// Create mock DOM elements for tooltip_view
context.document.getElementById = () => null;
context.document.createElement = () => ({
  addEventListener: () => {},
  querySelector: () => ({ addEventListener: () => {} }),
  querySelectorAll: () => []
});
context.document.body = { appendChild: () => {} };

loadScript('content/goal_diff.js');
loadScript('content/tooltip_view.js');
const tooltipView = context.VersoTooltipView;
assert(tooltipView, "VersoTooltipView should be defined");

// Test the exact snippet from user's report
const testSig = "def Continuous [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop";
const highlighted = tooltipView.highlightLean(testSig);

console.log("   Highlighted output:", highlighted);
assert(!highlighted.startsWith('="v-kw">'), `Bug detected! Starts with plain text ="v-kw">: ${highlighted}`);
assert(!highlighted.includes('<span class<span'), `Bug detected! Nested broken span tags found: ${highlighted}`);
assert(highlighted.includes('<span class="v-kw">def</span>'), "def should be wrapped in valid v-kw span");
assert(highlighted.includes('<span class="v-inst">[TopologicalSpace α]</span>'), "Instance argument should be wrapped in v-inst span");
assert(highlighted.includes('<span class="v-sym">:</span>'), "Colon should be wrapped in v-sym span");
assert(highlighted.includes('<span class="v-sym">→</span>'), "Arrow should be wrapped in v-sym span");

// An attribute is not an instance argument.
const attributed = tooltipView.highlightLean('@[expose] public section\n@[simp] theorem t [Group G] : True');
assert(attributed.includes('<span class="v-attr">@[expose]</span>') && attributed.includes('<span class="v-attr">@[simp]</span>'), attributed);
assert(attributed.includes('<span class="v-inst">[Group G]</span>'), attributed);

console.log("   ✓ Syntax Highlighter verified: perfectly renders Lean keywords, binders, and symbols.\n");

// 5. Test Loogle Dynamic Hit Selection
console.log("5. Testing Dynamic Loogle Hit Resolution...");
const mockLoogleHits = [
  { name: "Filter.ZeroAtFilter.neg", type: "lemma ...", module: "Mathlib.Order.Filter.ZeroAndBoundedAtFilter" },
  { name: "Filter.ZeroAtFilter", type: "def Filter.ZeroAtFilter ...", module: "Mathlib.Order.Filter.ZeroAndBoundedAtFilter" },
  { name: "Filter.ZeroAtFilter.add", type: "lemma ...", module: "Mathlib.Order.Filter.ZeroAndBoundedAtFilter" },
  { name: "Filter.BoundedAtFilter", type: "def Filter.BoundedAtFilter ...", module: "Mathlib.Order.Filter.ZeroAndBoundedAtFilter" }
];

// Load the real selection logic from the service worker (stubbing the chrome API).
// A working in-memory chrome.storage and a captured message listener (exercised in section 17).
const fakeStorage = {};
const workerListeners = [];
const storageAccessLevels = [];
// Who sends a message: the extension's own options page, or the content script in a GitHub tab.
const EXTENSION_PAGE = { id: 'lean-lens-test', url: 'chrome-extension://lean-lens-test/options/options.html' };
const GITHUB_TAB = { id: 'lean-lens-test', url: 'https://github.com/o/r/pull/7/files', tab: { id: 1 } };
// An in-memory storage area (`chrome.storage.local`, `.session`) over `kept`.
const fakeArea = (kept) => ({
  get: (keys, cb) => {
    const out = {};
    const wanted = keys === null ? Object.keys(kept) : [].concat(keys);
    wanted.forEach(k => { if (k in kept) out[k] = JSON.parse(JSON.stringify(kept[k])); });
    if (cb) cb(out);
  },
  set: (obj, cb) => { Object.assign(kept, JSON.parse(JSON.stringify(obj))); if (cb) cb(); },
  remove: (keys, cb) => { [].concat(keys).forEach(k => delete kept[k]); if (cb) cb(); },
  clear: (cb) => { Object.keys(kept).forEach(k => delete kept[k]); if (cb) cb(); }
});
// The extension's own IndexedDB, as far as the worker uses it: databases of stores of values, in
// `kept`, with requests and transactions that end later, as the real ones do.
const fakeIndexedDB = (kept, trouble = {}) => ({
  open(name) {
    const opening = {};
    if (trouble.silent) return opening; // a database that never answers
    if (trouble.failing) { setTimeout(() => opening.onerror && opening.onerror(), 0); return opening; }
    setTimeout(() => {
      const isNew = !kept[name];
      if (isNew) kept[name] = {};
      const stores = kept[name];
      opening.result = {
        createObjectStore: (store) => { stores[store] = {}; },
        close() {},
        transaction(store) {
          if (!stores[store]) throw new Error(`no object store ${store}`);
          const transaction = {};
          const request = (act) => { const made = {}; setTimeout(() => { made.result = act(); }, 0); return made; };
          transaction.objectStore = () => ({
            get: (key) => request(() => (key in stores[store] ? JSON.parse(JSON.stringify(stores[store][key])) : undefined)),
            put: (value, key) => request(() => { stores[store][key] = JSON.parse(JSON.stringify(value)); return key; }),
            delete: (key) => request(() => { delete stores[store][key]; })
          });
          setTimeout(() => setTimeout(() => transaction.oncomplete && transaction.oncomplete(), 0), 0);
          return transaction;
        }
      };
      if (isNew && opening.onupgradeneeded) opening.onupgradeneeded();
      if (opening.onsuccess) opening.onsuccess();
    }, 0);
    return opening;
  }
});
const fakePrivate = {};
context.indexedDB = fakeIndexedDB(fakePrivate);
context.chrome = {
  runtime: {
    id: 'lean-lens-test',
    getURL: (file) => `chrome-extension://lean-lens-test/${file}`,
    onMessage: { addListener: (fn) => workerListeners.push(fn) }
  },
  storage: { local: Object.assign(fakeArea(fakeStorage), {
    setAccessLevel: (options) => { storageAccessLevels.push(options.accessLevel); return Promise.resolve(); }
  }) }
};
loadScript('background/service_worker.js');
/**
 * Another worker, started on what a browser has kept: `local` (`chrome.storage.local`), `idb`
 * (the extension's IndexedDB; null where the browser has none for it) and `session`
 * (`chrome.storage.session`; null where there is none). `setAccessLevel` is there only when
 * asked for: Firefox has none. `installed` says the worker starts because the extension was
 * installed ('install') or updated ('update'). Resolves messages sent as the options page, or as `sender`.
 */
function startWorker({ local = {}, idb = {}, trouble = {}, session = {}, setAccessLevel = false, fetch = null, clock = { ahead: 0 }, installed = null } = {}) {
  const listeners = [];
  const installs = [];
  class WorkerDate extends Date { static now() { return Date.now() + clock.ahead; } } // `clock.ahead`: milliseconds the worker's clock is ahead
  // (The worker's seconds pass as hundredths here, so that its time limits can be waited for.)
  const worker = { console, setTimeout: (fn, ms) => setTimeout(fn, ms >= 1000 ? ms / 100 : ms), clearTimeout, Date: WorkerDate, URL, AbortController, addEventListener: () => {} };
  worker.self = worker;
  if (idb) worker.indexedDB = fakeIndexedDB(idb, trouble);
  if (fetch) worker.fetch = fetch;
  worker.chrome = {
    runtime: { id: 'lean-lens-test', getURL: (file) => `chrome-extension://lean-lens-test/${file}`, onMessage: { addListener: (fn) => listeners.push(fn) }, onInstalled: { addListener: (fn) => installs.push(fn) } },
    storage: Object.assign({ local: Object.assign(fakeArea(local), setAccessLevel ? { setAccessLevel: () => Promise.resolve() } : {}) },
      session ? { session: fakeArea(session) } : {})
  };
  vm.runInNewContext(fs.readFileSync(path.join(__dirname, '..', 'background/service_worker.js'), 'utf8'), worker);
  if (installed) installs.forEach((fn) => fn({ reason: installed })); // `installed`: 'install' or 'update', when the worker starts for that
  return (message, sender = EXTENSION_PAGE) => new Promise((resolve) => listeners[0](message, sender, resolve));
}
const selectLoogleHit = context.selectLoogleHit;
assert(typeof selectLoogleHit === "function", "selectLoogleHit should be defined by service_worker.js");

const resolvedZero = selectLoogleHit(mockLoogleHits, "ZeroAtFilter", "ZeroAtFilter").hit;
assert(resolvedZero.name === "Filter.ZeroAtFilter", `Expected Filter.ZeroAtFilter, got ${resolvedZero?.name}`);

const resolvedNeg = selectLoogleHit(mockLoogleHits, "ZeroAtFilter.neg", "neg").hit;
assert(resolvedNeg.name === "Filter.ZeroAtFilter.neg", `Expected Filter.ZeroAtFilter.neg, got ${resolvedNeg?.name}`);

const resolvedBounded = selectLoogleHit(mockLoogleHits, "BoundedAtFilter", "BoundedAtFilter").hit;
assert(resolvedBounded.name === "Filter.BoundedAtFilter", `Expected Filter.BoundedAtFilter, got ${resolvedBounded?.name}`);

// Regression: mathlib4#45928, `hl.sortedLE.pairwise` must not resolve to List.Perm.pairwise.
const pairwiseHits = [
  { name: "List.Pairwise" },
  { name: "List.Perm.pairwise" },
  { name: "Array.Perm.pairwise" },
  { name: "List.IsChain.pairwise" },
  { name: "List.SortedLE.pairwise" },
  { name: "List.SortedGE.pairwise" }
];
const sortedLE = selectLoogleHit(pairwiseHits, "sortedLE.pairwise", "pairwise");
assert(sortedLE && sortedLE.hit && sortedLE.hit.name === "List.SortedLE.pairwise",
  `Expected List.SortedLE.pairwise, got ${JSON.stringify(sortedLE)}`);

// If the qualifier matches nothing in the hit list, never pick an arbitrary `.pairwise`.
const noQualifier = selectLoogleHit(pairwiseHits.filter(h => h.name !== "List.SortedLE.pairwise"), "sortedLE.pairwise", "pairwise");
assert(noQualifier && !noQualifier.hit && noQualifier.candidates.length === 4,
  `Expected 4 ambiguous candidates, got ${JSON.stringify(noQualifier)}`);

// Bare token with several suffix matches is ambiguous, not a guess.
const barePairwise = selectLoogleHit(pairwiseHits, "pairwise", "pairwise");
assert(barePairwise && !barePairwise.hit && barePairwise.candidates.length === 5,
  `Expected bare pairwise to be ambiguous, got ${JSON.stringify(barePairwise)}`);

// Case matters for the last segment: `Pairwise` is not `pairwise`.
const pascal = selectLoogleHit(pairwiseHits, "Pairwise", "Pairwise");
assert(pascal && pascal.hit && pascal.hit.name === "List.Pairwise", `Expected List.Pairwise, got ${JSON.stringify(pascal)}`);

// No relevant hit at all → null (previously fell back to hits[0]).
assert(selectLoogleHit(mockLoogleHits, "Continuous", "Continuous") === null, "Unrelated hits should give null");

const amb = context.buildAmbiguousResult("sortedLE.pairwise", noQualifier.candidates);
assert(amb.ambiguous && amb.name === "pairwise" && amb.docstring.includes("List.Perm.pairwise"), "Ambiguous result should list candidates");

console.log("   ✓ Dynamic Resolution verified: accurately resolves unqualified and dot-notation tokens to base Mathlib definitions.\n");

// 6. Receiver type inference for dot notation
console.log("6. Testing receiver type inference (binder_context)...");
loadScript('content/lean_terms.js');
loadScript('content/binder_context.js');
loadScript('content/term_hover.js');
const bc = context.VersoBinderContext;
assert(bc, "VersoBinderContext should be defined");

const prLines = [
  "theorem _root_.List.toFinset_sort [DecidableEq α] {l : List α} (hl : l.Nodup) :",
  "  rw [← h]",
  "  exact pairwise_sort _ r",
  "",
  "theorem _root_.List.SortedLT.sort_toFinset [LinearOrder α] {l : List α} (hl : l.SortedLT) :",
  "    l.toFinset.sort (· ≤ ·) = l :=",
  "  (List.toFinset_sort _ hl.nodup).2 hl.sortedLE.pairwise"
];
const prCtx = bc.declarationContext(prLines, prLines.length - 1);
assert(!prCtx.includes("l.Nodup"), "Context must stop at the enclosing declaration");
assert.strictEqual(bc.findBinderType("hl", prCtx), "l.SortedLT");
assert.strictEqual(bc.findBinderType("l", prCtx), "List α");
assert.strictEqual(bc.inferReceiverNamespace("hl", prCtx), "List.SortedLT", "hl.nodup → List.SortedLT.nodup");
assert.strictEqual(bc.inferReceiverNamespace("l", prCtx), "List", "l.toFinset → List.toFinset");

const cases = [
  ["theorem foo (hab : a ≤ b) : a < c :=", "hab", "LE.le"],
  ["theorem foo {s : Set α} (hs : s.Nonempty) :", "hs", "Set.Nonempty"],
  ["theorem foo (hf : Continuous f) (hg : Differentiable ℝ g) :", "hg", "Differentiable"],
  ["theorem foo (h₁ h₂ : Nat.Prime p) :", "h₂", "Nat.Prime"],
  ["theorem foo (h : ∀ x, p x) :", "h", null],
  ["theorem foo (h : P ∧ Q) :", "h", "And"],
  ["theorem foo (n : ℕ) :", "n", "Nat"],
  ["example : True := by\n  have hx : x ∈ s := by simp\n  exact hx.out", "hx", "Membership.mem"],
  ["theorem foo (h : a = b) : True := by\n  have h : Continuous f := sorry\n  exact h.comp", "h", "Continuous"],
  ["theorem foo (x : α) :", "y", null],
  // Bundled-map notations (mathlib4#45917: `g.compLinearMap`)
  ["def compLinearMap (g : (Π i, M₂ i) →ₘₛₗ[σ₂₃] N₃) (f : Π i, M₁ i →ₛₗ[σ₁₂] M₂ i) :", "g", "MultilinearMap"],
  ["def compLinearMap (g : (Π i, M₂ i) →ₘₛₗ[σ₂₃] N₃) (f : Π i, M₁ i →ₛₗ[σ₁₂] M₂ i) :", "f", null],
  ["theorem foo (m : Π i, M₁ i) :", "m", null],
  ["theorem foo (f : M →ₗ[R] N) :", "f", "LinearMap"],
  ["theorem foo (e : M ≃ₗ[R] N) :", "e", "LinearEquiv"],
  ["theorem foo (f : R →+* S) :", "f", "RingHom"],
  ["theorem foo (f : G →* H) :", "f", "MonoidHom"],
  ["theorem foo (e : α ≃ β) :", "e", "Equiv"],
  ["theorem foo (f : α ↪o β) :", "f", "OrderEmbedding"],
  ["theorem foo (f : E →L[𝕜] F) :", "f", "ContinuousLinearMap"],
  ["theorem foo (f : L →ₗ⁅R⁆ L') :", "f", "LieHom"],
  ["theorem foo (f : C(X, Y)) :", "f", "ContinuousMap"],
  ["theorem foo (f : α → β) :", "f", null],
  ["theorem foo (f : M →ₗ[R] N → P) :", "f", "LinearMap"],
  ["theorem foo (f : M →ₓ[R] N) :", "f", null],
  ["theorem foo (h : a ↔ b) :", "h", "Iff"],
  ["theorem compLinearMap_injective (f : Π i, M₁ i →ₛₗ[σ₁₂] M₂ i) (hf : ∀ i, Surjective (f i)) :\n    Injective fun g : (Π i, M₂ i) →ₘₛₗ[σ₂₃] N₃ => g.compLinearMap f", "g", "MultilinearMap"],
  ["theorem foo : ∀ x y : ℕ, x.succ = y", "y", "Nat"],
  ["theorem foo (x : ℤ) : ∃ x : ℕ, x.succ = 0", "x", "Nat"]
];
for (const [text, name, expected] of cases) {
  const got = bc.inferReceiverNamespace(name, text);
  assert.strictEqual(got, expected, `${name} in ${JSON.stringify(text)}: expected ${expected}, got ${got}`);
}

// A partial namespace matching several declarations is ambiguous, not a guess.
const monoHits = [{ name: "Set.Nonempty.mono" }, { name: "Finset.Nonempty.mono" }];
const mono = selectLoogleHit(monoHits, "Nonempty.mono", "mono");
assert(mono && !mono.hit && mono.candidates.length === 2, `Expected ambiguous Nonempty.mono, got ${JSON.stringify(mono)}`);
assert.strictEqual(selectLoogleHit(monoHits, "Set.Nonempty.mono", "mono").hit.name, "Set.Nonempty.mono");

// The service-worker selector resolves the typed token exactly.
const nodupHits = [{ name: "List.Sublist.nodup" }, { name: "List.Perm.nodup" }, { name: "List.SortedLT.nodup" }];
assert.strictEqual(selectLoogleHit(nodupHits, "List.SortedLT.nodup", "nodup").hit.name, "List.SortedLT.nodup");

console.log("   ✓ Receiver inference verified: hl.nodup with (hl : l.SortedLT) resolves in List.SortedLT.\n");

// 7. File scope (namespace / section / open) for bare identifiers
console.log("7. Testing file-scope resolution (scopeAt)...");
const scopeAt = context.scopeAt;
assert(typeof scopeAt === "function", "scopeAt should be defined by service_worker.js");
const leanFile = [
  "import Mathlib.Foo",                       // 1
  "/-! # Doc",                                // 2
  "open Nope -/",                             // 3  (inside block comment)
  "open Fin Function Finset Set",             // 4
  "section Meta",                             // 5
  "open Lean Meta",                           // 6
  "end Meta",                                 // 7
  "namespace MultilinearMap",                 // 8
  "-- open Commented",                        // 9
  "section",                                  // 10
  "open Finset (sum prod)",                   // 11
  "open scoped BigOperators",                 // 12
  "theorem cons_add (m : ∀ i : Fin n, M i.succ) :", // 13
  "    f (cons (x + y) m) = 0 := by",         // 14
  "end",                                      // 15
  "open Real in",                             // 16
  "theorem _root_.List.foo_bar : True := by", // 17
  "  exact trivial",                          // 18
  "theorem Nested.baz : True := trivial",     // 19
  "end MultilinearMap",                       // 20
  "theorem top : True := trivial"             // 21
].join("\n");
const ns = (line) => JSON.parse(JSON.stringify(scopeAt(leanFile, line).map(o => o.only ? `${o.ns}(${o.only.join(" ")})` : o.ns)));
assert.deepStrictEqual(ns(14), ["MultilinearMap", "Finset(sum prod)", "Fin", "Function", "Finset", "Set"]);
assert.deepStrictEqual(ns(18), ["List", "MultilinearMap", "Real", "Fin", "Function", "Finset", "Set"]);
assert.deepStrictEqual(ns(19), ["MultilinearMap.Nested", "MultilinearMap", "Fin", "Function", "Finset", "Set"]);
assert.deepStrictEqual(ns(21), ["Fin", "Function", "Finset", "Set"]);
assert(!ns(14).includes("Nope") && !ns(14).includes("Commented") && !ns(14).includes("Lean") && !ns(14).includes("BigOperators"),
  "Comments, closed sections and `open scoped` must not contribute names");
{
  // An `open` may go on on the next lines, and end in `in`; several may stand before a declaration.
  const text = ["open Real", "  Nat Finset", "", "open Set", "  Filter in", "theorem a : True := trivial", "open Complex in", "open scoped Topology in", "open Function in", "theorem b : True := trivial"].join("\n");
  const opened = (line) => [...scopeAt(text, line)].map(o => o.ns);
  assert.deepStrictEqual(opened(6), ["Set", "Filter", "Real", "Nat", "Finset"]);
  assert.deepStrictEqual(opened(10), ["Function", "Complex", "Real", "Nat", "Finset"], "for that declaration only, the latest first");
  assert.deepStrictEqual(opened(3), ["Real", "Nat", "Finset"]);
  assert.deepStrictEqual(JSON.parse(JSON.stringify(scopeAt("open Real UpperHalfPlane hiding I re\nopen Nat", 2))), [{ ns: "Nat", only: null, origin: "open" },
    { ns: "Real", only: null, origin: "open" }, { ns: "UpperHalfPlane", only: null, origin: "open", hiding: ["I", "re"] }]);
}
console.log("   ✓ File scope verified: namespaces, sections, opens, `open … in`, and declaration namespaces.\n");

// 8. Local variable tooltips and `variable` declarations (mathlib4#45909)
console.log("8. Testing local variables and PR scanning in the newer diff view...");
const declText = [
  "private theorem le_mul_exp_of_forall_abs_lt {b c e C : ℝ} (hb : 0 < b)",
  "    (h : ∀ s : ℝ, |s| < b → C ≤ c * Real.exp (e * s)) : C ≤ c * Real.exp (e * b) := by",
  "  have htend : Filter.Tendsto (fun s : ℝ => c * Real.exp (e * s))",
  "      (nhdsWithin b (Set.Iio b)) (nhds (c * Real.exp (e * b))) :=",
  "    (ContinuousAt.tendsto (h := by fun_prop)).mono_left nhdsWithin_le_nhds",
  "  filter_upwards [self_mem_nhdsWithin] with s hs1 hs2",
  "  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, ∀ z : ℂ, H z = 0 := sorry",
  "  rcases le_total (0 : ℝ) s with h' | h'",
  "  set y := b + 1 with hy",
  "  intro z hz"
].join("\n");
const lv = (n) => { const r = bc.localVariableInfo(n, declText); return r && r.typeSignature; };
assert.strictEqual(lv("hb"), "hb : 0 < b");
assert.strictEqual(lv("C"), "C : ℝ");
assert.strictEqual(lv("h"), "h : ∀ s : ℝ, |s| < b → C ≤ c * Real.exp (e * s)");
assert.strictEqual(lv("htend"), "htend : Filter.Tendsto (fun s : ℝ => c * Real.exp (e * s)) (nhdsWithin b (Set.Iio b)) (nhds (c * Real.exp (e * b)))");
assert.strictEqual(lv("hs2"), "hs2 : _");
assert.strictEqual(lv("H"), "H : ℂ → ℂ");
assert.strictEqual(lv("hH"), "hH : _");
assert.strictEqual(lv("h'"), "h' : _");
assert.strictEqual(lv("y"), "y := b + 1");
assert.strictEqual(lv("hz"), "hz : _");
assert.strictEqual(lv("Real"), null, "constants are not locals");
assert.strictEqual(lv("Filter.Tendsto"), null, "dotted names are not locals");

const varFile = [
  "open Complex Real",
  "variable {T : ℝ} [hT : Fact (0 < T)]",
  "public section",
  "variable {f : AddCircle T → ℂ}",
  "  (g : ℂ → ℂ)",
  "theorem foo : True := trivial",
  "end",
  "theorem bar : True := trivial"
].join("\n");
const vars = (line) => JSON.parse(JSON.stringify(context.variablesAt(varFile, line).map(v => v.line)));
assert.deepStrictEqual(vars(6), [2, 4], "both variable commands in scope inside the section");
assert.deepStrictEqual(vars(8), [2], "`end` closes `public section`'s variables");
assert.strictEqual(bc.findBinderType("g", context.variablesAt(varFile, 6)[1].text), "ℂ → ℂ", "indented continuation lines belong to `variable`");

// PR scanner: newer view, cells only, deleted lines skipped, multi-line signatures.
const cell = (text, opts = {}) => ({
  textContent: text,
  classList: { contains: () => false },
  getAttribute: (a) => (a === 'data-code-marker' ? (opts.deleted ? '-' : null) : null),
  closest: (sel) => (sel === '[data-line-number]' && opts.line ? { getAttribute: () => String(opts.line) } : null)
});
const reactRows = [
  cell("/-- A value dominated by `c * exp (e * s)` ... -/", { line: 60 }),
  cell("private theorem le_mul_exp_of_forall_abs_lt {b c e C : ℝ} (hb : 0 < b)", { line: 62 }),
  cell("    (h : ∀ s : ℝ, |s| < b → C ≤ c * Real.exp (e * s)) : C ≤ c * Real.exp (e * b) := by", { line: 63 }),
  cell("theorem old_name_deleted : True := trivial", { deleted: true }),
  cell("theorem norm_fourierCoeff_le_of_shift {f : AddCircle T → ℂ} {g : ℂ → ℂ} {M a : ℝ}", { line: 136 }),
  cell("    (hg : True) :", { line: 137 }),
  cell("    ‖fourierCoeff f k‖ ≤ M := by", { line: 138 })
];
prScanner.reset();
prScanner.scanDiffLines({ querySelectorAll: (sel) => (sel === '.diff-text-inner' ? reactRows : []) }, "Mathlib/Analysis/Fourier/StripDecay.lean");
const lm = prScanner.find("le_mul_exp_of_forall_abs_lt");
assert(lm && lm.lineNumber === 62, `le_mul_exp_of_forall_abs_lt should be indexed at line 62, got ${lm && lm.lineNumber}`);
assert(lm.typeSignature.includes("C ≤ c * Real.exp (e * b)"), `Signature should span lines: ${lm.typeSignature}`);
const nf = prScanner.find("norm_fourierCoeff_le_of_shift");
assert(nf && nf.typeSignature.endsWith("‖fourierCoeff f k‖ ≤ M"), `Multi-line signature: ${nf && nf.typeSignature}`);
assert(!prScanner.find("old_name_deleted"), "Deleted lines must not be indexed");

// A pull request's /changes view: the newer diff with hashed class names, marked by attributes
// (as Lean-Korea/TeX-LEAN PR 513 has it). Its lines are read, its deleted lines told apart, and
// a line's `+`/`-` is not part of its columns.
{
  const { el } = miniDom();
  const spans = {};
  const line = (type, number, text, key) => {
    const word = el('span', { class: 'pl-k' }, [], text.split(' ')[0]);
    spans[key] = word;
    const code = el('code', type ? { class: 'diffText__zi7oZU', 'data-diff-type': type } : { class: 'diffText__zi7oZU' }, [
      ...(type ? [el('span', { class: 'diffTextMarker__-vA2jp', 'data-diff-text-marker': 'true' }, [], type === 'deletion' ? '-' : '+')] : []),
      el('div', { class: 'diffTextInner__YYVuoH', 'data-diff-text-inner': 'true' }, [word, el('span', {}, [], text.slice(word.textContent.length))])
    ]);
    const side = type === 'deletion' ? 'left' : 'right';
    return el('tr', { class: 'diffLineRow__K43czL' }, [
      el('td', { 'data-diff-cell': side === 'left' ? 'line-number' : 'empty', 'data-diff-side': 'left' }, [], side === 'left' ? String(number) : ''),
      el('td', { 'data-diff-cell': side === 'right' ? 'line-number' : 'empty', 'data-diff-side': 'right' }, [], side === 'right' ? String(number) : ''),
      el('td', { class: 'diffTextCell__iDACzF', 'data-diff-cell': 'text', 'data-diff-side': side, 'data-line-number': String(number) }, [code])
    ]);
  };
  const region = el('div', { role: 'region', 'aria-labelledby': 'heading-pr' }, [
    el('table', { role: 'grid' }, [el('tbody', {}, [
      el('tr', {}, [el('td', { 'data-diff-cell': 'hunk' }, [el('code', { class: 'diffHunkText__ekEQZU' }, [
        el('div', { class: 'diffTextInner__YYVuoH', 'data-diff-text-inner': 'true' }, [], '@@ -1,3 +1,4 @@')])])]),
      line(null, 1, 'import Mathlib', 'context'),
      line('deletion', 2, 'theorem old_thm : True := trivial', 'deleted'),
      line('addition', 2, 'theorem new_thm (n : ℕ) : n = n := rfl', 'added'),
      line('addition', 3, 'theorem next_thm : 1 = 1 := rfl', 'next')
    ])])
  ]);
  const cellOf = (key) => spans[key].closest('td');

  prScanner.reset();
  prScanner.scanDiffLines(region, 'Formal/DF_0/DF_0_1.lean');
  const added = prScanner.find('new_thm');
  assert(added && added.lineNumber === 2, `/changes view: new_thm should be indexed at line 2, got ${added && added.lineNumber}`);
  assert(prScanner.find('next_thm') && prScanner.find('next_thm').lineNumber === 3, '/changes view: next_thm at line 3');
  assert(!prScanner.find('old_thm'), '/changes view: a deleted line is not indexed');

  const codeOf = (key) => spans[key].closest('code');
  assert.strictEqual(tokenizer.markerLength(codeOf('added')), 1, '/changes view: the `+` is not a column of the line');
  assert.strictEqual(tokenizer.markerLength(codeOf('deleted')), 1, '/changes view: the `-` is not a column of the line');
  assert.strictEqual(tokenizer.markerLength(codeOf('context')), 0, '/changes view: an unchanged line has no marker');

  const lines = (key) => { const d = bc.internal.domLineEls(spans[key]); return d && { idx: d.idx, text: d.els.map(d.text) }; };
  assert.deepStrictEqual(JSON.parse(JSON.stringify(lines('added'))), {
    idx: 1, text: ['import Mathlib', 'theorem new_thm (n : ℕ) : n = n := rfl', 'theorem next_thm : 1 = 1 := rfl']
  }, '/changes view: the new side\'s lines, without the deleted one or markers');
  assert.deepStrictEqual(JSON.parse(JSON.stringify(lines('deleted'))), {
    idx: 0, text: ['theorem old_thm : True := trivial']
  }, '/changes view: a deleted line is read with the deleted lines');
  assert.deepStrictEqual(JSON.parse(JSON.stringify(bc.internal.lineFor(cellOf('deleted')))), { line: 2, side: 'left' });
  prScanner.reset();
}

console.log("   ✓ Local variables, `variable` scope, and newer-view PR scanning verified.\n");

// 9. Tactic docs and tactic position
console.log("9. Testing tactic docs parsing and tactic position...");
const sampleTactics =
  '<div id="Mathlib.Meta.FunProp.funPropTacStx"><div id="userName-fun_prop"><h2>fun_prop</h2>' +
  '<p><p><code>fun_prop</code> solves a goal of the form <code>P f</code> &amp; more.</p>' +
  '<ul><li><code>fun_prop (disch := tac)</code> uses <code>tac</code>.</li></ul>' +
  '<pre><code class="language-lean">example : <a href="x">Continuous</a> (fun x : ℝ ↦ x) := by fun_prop\n</code></pre></p>' +
  '<dl><dt>Tags:</dt><dd></dd><dt>Defined in module:</dt><dd><a href="./M.html">Mathlib.Tactic.FunProp.Elab</a></dd></dl></div></div>' +
  '<div id="Other.fun_prop2"><div id="userName-fun_prop"><h2>fun_prop</h2><p>duplicate</p><dl></dl></div></div>' +
  '<div id="convSeq"><div id="userName-conv => _"><h2>conv =&gt; _</h2><p>not an identifier</p><dl></dl></div></div>';
const tdocs = context.parseTacticDocs(sampleTactics);
assert.deepStrictEqual(JSON.parse(JSON.stringify(Object.keys(tdocs))), ["fun_prop"], "one entry per identifier-like tactic name");
assert.strictEqual(tdocs.fun_prop.module, "Mathlib.Tactic.FunProp.Elab");
assert(tdocs.fun_prop.doc.startsWith("`fun_prop` solves a goal of the form `P f` & more."), tdocs.fun_prop.doc);
assert(tdocs.fun_prop.doc.includes("- `fun_prop (disch := tac)` uses `tac`."), "list items become Markdown bullets");
assert(tdocs.fun_prop.doc.includes("```lean\nexample : Continuous (fun x : ℝ ↦ x) := by fun_prop\n```"), "code blocks keep text, drop links");

const tp = (prefix) => tokenizer.isTacticPosition(prefix);
assert(tp("    "), "start of an indented line");
assert(tp("+    "), "start of an added diff line");
assert(tp("  have h := by "), "after `by`");
assert(tp("  · "), "after a focusing dot");
assert(tp("  constructor <;> "), "after `<;>`");
assert(tp("  try ("), "inside a combinator");
assert(tp("  (ContinuousAt.tendsto (h := by "), "nested `by`");
assert(!tp("  exact "), "argument position");
assert(!tp("  rw ["), "inside a rewrite list");
assert(!tp("  simpa using "), "after `using`");
assert(!tp("    have h2 : |"), "absolute-value bars are not tactic separators");
assert(tp("  first | "), "`first | tac`");
assert(tp("  first | simp | "), "later `first` alternatives");
console.log("   ✓ Tactic docs parsing and tactic-position detection verified.\n");

// 10. Receivers that are terms: `(f a).field`, `h.f₁.f₂.field`
console.log("10. Testing term receivers (conclusionOf / parenReceiver)...");
const concl = (t) => bc.conclusionOf(t);
assert.strictEqual(concl(" {X : Type u_1} [TopologicalSpace X] {f : X → Y} {x : X} (h : ContinuousAt f x) : Filter.Tendsto f (nhds x) (nhds (f x))"),
  "Filter.Tendsto f (nhds x) (nhds (f x))");
assert.strictEqual(concl("∀ s : ℝ, |s| < b → C ≤ c * Real.exp (e * s)"), "C ≤ c * Real.exp (e * s)");
assert.strictEqual(concl(" {l : List α} (h : l.SortedLT) : l.SortedLE"), "l.SortedLE");
assert.strictEqual(concl("(f : M →ₗ[R] N) : M →ₗ[R] N"), "M →ₗ[R] N", "bundled arrows are not premises");
assert.strictEqual(bc.typeHead(concl(" {l : List α} (h : l.SortedLT) : l.SortedLE"),
  (v) => bc.typeHead(bc.findBinderType(v, " {l : List α} (h : l.SortedLT) : l.SortedLE"), null)), "List.SortedLE");

assert.strictEqual(bc.parenReceiver("    (ContinuousAt.tendsto (h := by fun_prop))."), "ContinuousAt.tendsto (h := by fun_prop)");
assert.strictEqual(bc.parenReceiver("  exact (foo\n    (bar x))."), "foo\n    (bar x)", "receivers may span lines");
assert.strictEqual(bc.parenReceiver("  exact foo."), null);
assert.strictEqual(bc.applicationHead("ContinuousAt.tendsto (h := by fun_prop)"), "ContinuousAt.tendsto");
assert.strictEqual(bc.applicationHead("@hf.comp _ hg"), "hf.comp");
assert.strictEqual(bc.typeHead(bc.conclusionOf(bc.findBinderType("h", declText)), null), "LE.le", "(h s hs).le uses h's conclusion");
console.log("   ✓ Term receivers verified.\n");

// 11. Anonymous projections `h.1`, `h.2`
console.log("11. Testing anonymous projections...");
const proj = (t, n) => { const r = bc.projectionType(t, n); return r && r.type; };
assert.strictEqual(proj("0 ≤ y ∧ y ≤ s", 1), "0 ≤ y");
assert.strictEqual(proj("A ∧ B ∧ C", 2), "B ∧ C", "∧ is right-associative");
assert.strictEqual(proj("a ≤ b ↔ c ≤ d", 2), "c ≤ d → a ≤ b");
assert.strictEqual(proj("∃ H : ℂ → ℂ, ∀ z, H z = 0", 1), "ℂ → ℂ");
assert.strictEqual(proj("∃ H : ℂ → ℂ, ∀ z, H z = 0", 2), "∀ z, H z = 0");
assert.strictEqual(proj("α × (β × γ)", 2), "β × γ");
assert.strictEqual(proj("{x : ℝ // 0 < x}", 2), "0 < x");
assert.strictEqual(proj("y ∈ Set.uIcc (0 : ℝ) s", 1), "(0 : ℝ) ⊓ s ≤ y");
assert.strictEqual(proj("x ∈ Icc a b", 2), "x ≤ b");
assert.strictEqual(proj("x ∈ s ∩ t", 2), "x ∈ t");
assert.strictEqual(proj("Continuous f", 1), null, "unknown shapes defer to the structure lookup");

const uIccDecl = [
  "private theorem abs_le_abs_of_mem_uIcc' {s y : ℝ} (hy : y ∈ Set.uIcc (0 : ℝ) s) :",
  "    |y| ≤ |s| := by",
  "  rcases le_total (0 : ℝ) s with h | h",
  "  · rw [Set.uIcc_of_le h] at hy",
  "    rw [abs_of_nonneg h]",
  "    exact (abs_le).mpr ⟨by linarith [hy.1], hy.2⟩"
].join("\n");
// `hy` is rewritten before use: the projection is resolved by replaying the rewrite (section 14).
const p1 = bc.projectionInfo("hy.1", uIccDecl);
assert.strictEqual(p1.typeSignature, "hy.1 : _", "provisional until the rewrite is replayed");
assert(p1.replay && p1.docstring.includes("rw [Set.uIcc_of_le h] at hy"), "names the rewrite it applies");
assert(bc.localVariableInfo("hy", uIccDecl).replay, "hovering hy itself also replays the rewrite");
assert.strictEqual(bc.projectionInfo("hz.1", uIccDecl), null, "unknown bases are not projections");
assert.strictEqual(bc.projectionInfo("hy.le", uIccDecl), null, "named fields are not anonymous projections");
const needs = bc.projectionInfo("e.1", "theorem foo (e : α ≃ β) : True := by\n  exact e.1");
assert(needs.structureNeeded && needs.structureNeeded.index === 1, "structures ask the worker for `mk` fields");
assert.deepStrictEqual(JSON.parse(JSON.stringify(bc.laterChanges("h", "(h : P)\n  simp at h ⊢\n  norm_num at *\n  exact h", 0))),
  ["simp at h ⊢", "norm_num at *"]);
console.log("   ✓ Anonymous projections verified.\n");

// 12. Regressions from sweeping real PRs (hover every identifier)
console.log("12. Testing regressions found by sweeping real PRs...");
const tok = (line, word, nth = 0) => {
  let at = -1;
  for (let k = 0; k <= nth; k++) at = line.indexOf(word, at + 1);
  return tokenizer.extractTokenFromLine(line, at);
};
assert.strictEqual(tok("  · rw [Set.uIcc_of_le h] at hy", "uIcc_of_le").token, "Set.uIcc_of_le", "short namespaces are not stripped");
assert.strictEqual(tok("  exact hl.nodup", "nodup").token, "nodup", "lowercase receivers are stripped");
assert.strictEqual(tok("theorem _root_.List.SortedLT.foo :", "SortedLT").chainUpToCursor, "List.SortedLT", "`_root_.` is dropped");
assert.strictEqual(tok("theorem _root_.List.SortedLT.foo :", "_root_"), null);
assert.strictEqual(tok("  simpa [hx] using hy.smul x⁻¹", "x⁻¹").token, "x", "superscripts are notation");
assert.strictEqual(tok("  refine foo ?_", "?_"), null, "holes are not names");
assert.strictEqual(tok("  := fast_instance% FunLike", "fast_instance"), null, "elaborators are not names");
const arrowTok = tok("def f : R →ₙ* R →o R where", "ₙ");
assert(arrowTok.arrowNotation && arrowTok.token === "→ₙ*", `arrow notation is read whole: ${arrowTok.token}`);
assert.strictEqual(tok("def f : R →ₚ[S] R where", "ₚ").token, "→ₚ[_]");
assert.strictEqual(bc.typeHead("A →ₙ* B", null), "MulHom");
assert.strictEqual(bc.typeHead("R →ₚ[S] R", null), "PositiveLinearMap");

// Binders
assert.strictEqual(bc.findBinderType("z", "(hg : DifferentiableOn ℂ g {z : ℂ | |z.im| < a})"), "ℂ", "set-builder binder type ends at ` | `");
assert.strictEqual(bc.localVariableInfo("v", "def map (f : X) : Y where\n  carrier := f '' { v | ∀ i, v i ∈ p i }").typeSignature, "v : _");
const ascr = "theorem map_nonempty (f : X) (p : Π i, Submodule R (M i)) :\n    (map f p : Set N).Nonempty := by\n  exact (p i).zero_mem";
assert.strictEqual(bc.findBinderType("p", ascr), "Π i, Submodule R (M i)", "type ascriptions in the statement are not binders");
assert.strictEqual(bc.localVariableInfo("h₁", "theorem coe_mk (f : X → N) (h₁ h₂) : True := by\n  exact h₁").typeSignature, "h₁ : _", "untyped header binders");
assert.strictEqual(bc.findBinderType("h", "def cantorRec (o : Ordinal) : C o :=\n  if h : o = 0 then h ▸ zero else foo"), "o = 0", "`if h : P then`");
assert.strictEqual(bc.findBinderType("ha", "  · intro a\n    by_cases ha : a ∈ f.support\n    exact ha"), "a ∈ f.support", "`by_cases h : P`");
assert.strictEqual(bc.findBinderType("IH'", "  have IH' (e') : f e' < b := by\n    exact IH'"), "∀ (e'), f e' < b", "`have h (x) : T`");
assert.strictEqual(bc.localVariableInfo("o", "theorem foo : True := by\n  ext o a\n  exact o").typeSignature, "o : _", "`ext` binders");
assert.strictEqual(bc.findBinderType("h₁", "structure M where\n  (h₁ : ∀ (m : Π i, M i) (i : ι),"), "∀ (m : Π i, M i) (i : ι),", "binders spanning lines");

// Types
assert.strictEqual(bc.typeHead("Injective fun g : (Π i, M₂ i) →ₘₛₗ[σ₂₃] N₃ => g.compLinearMap f", null), "Injective", "operators inside a lambda don't count");
assert.strictEqual(bc.typeHead("Differentiable 𝕜 fun x => Complex.exp (f x)", null), "Differentiable", "`=>` is not `>`");
assert.strictEqual(bc.typeHead("((cantorNF b o).map Prod.fst).SortedGT", null), "SortedGT", "`(term).Field` gives a partial namespace");
assert.strictEqual(bc.codomainOf("Rˣ →* R ≃o R"), "R ≃o R");
assert.strictEqual(bc.structureBeingBuilt("def map (f : X) (p : Y) : SubMulAction R M where\n  carrier := f '' s"), "SubMulAction");
assert.strictEqual(bc.structureBeingBuilt("theorem map (f : X) : SubMulAction R\n    "), null, "its statement is not over");
assert.strictEqual(bc.structureBeingBuilt("theorem map (f : X) : f = g := by\n  refine foo { "), null, "an equation has no fields to give");
assert.strictEqual(bc.namedArgFunction("  have hb := le_mul_exp_of_forall_abs_lt (b := a) (c := M) ("), "le_mul_exp_of_forall_abs_lt");
assert.strictEqual(bc.namedArgFunction("  have hb := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)\n      ("), "norm_integral_le_of_norm_le_const");

// PR declarations: qualified suffixes never fall back to a sibling's short name.
prScanner.reset();
prScanner.scanDiffLines({ querySelectorAll: (sel) => (sel === '.diff-text-inner' ? [
  cell("theorem _root_.List.SortedLT.sort_toFinset [LinearOrder α] {l : List α} (hl : l.SortedLT) : True := by", { line: 99 }),
  cell("theorem _root_.List.SortedGT.sort_toFinset [LinearOrder α] {l : List α} (hl : l.SortedGT) : True := by", { line: 103 }),
  cell("alias CNF.eval := cantorEval", { line: 350 })
] : []) }, "Mathlib/Data/Finset/Sort.lean");
assert.strictEqual(prScanner.find("SortedGT.sort_toFinset").lineNumber, 103);
assert.strictEqual(prScanner.find("sortedGT.sort_toFinset").lineNumber, 103, "qualifiers compare case-insensitively");
assert.strictEqual(prScanner.find("SortedEQ.sort_toFinset"), null);
assert.strictEqual(prScanner.find("CNF.eval").kind, "alias", "`alias` declarations are indexed");

// Scope origins: the current namespace is marked so it can win over `open`ed ones.
const orig = JSON.parse(JSON.stringify(context.scopeAt("namespace Finset\nopen Multiset Nat\ntheorem _root_.List.foo : True := by\n  exact pairwise_sort _ r", 4)));
assert.deepStrictEqual(orig.map(o => `${o.ns}:${o.origin}`), ["List:namespace", "Finset:namespace", "Multiset:open", "Nat:open"]);
console.log("   ✓ Sweep regressions verified.\n");

// 13. Inferring types of locals without a written type
console.log("13. Testing local type inference...");
const lt = (name, text) => { const r = bc.localVariableInfo(name, text); return r && r.typeSignature; };
const hvert = [
  "theorem foo {s : ℝ} : True := by",
  "  have hvert : ∀ y ∈ Set.uIcc (0 : ℝ) s,",
  "      g ((T : ℂ) + (y : ℂ) * Complex.I) = g ((y : ℂ) * Complex.I) := by",
  "    intro y hy"
].join("\n");
assert.strictEqual(lt("y", hvert), "y : ℝ", "element type of an interval with a typed endpoint");
assert.strictEqual(lt("hy", hvert), "hy : y ∈ Set.uIcc (0 : ℝ) s");
const hsub = "theorem foo : True := by\n  have hsub : Set.uIcc (0 : ℝ) T ×ℂ Set.uIcc (0 : ℝ) s ⊆ {z : ℂ | |z.im| < a} := by\n    intro z hz";
assert.strictEqual(lt("z", hsub), "z : ℂ", "`⊆` goals: element type");
assert.strictEqual(lt("hz", hsub), "hz : z ∈ Set.uIcc (0 : ℝ) T ×ℂ Set.uIcc (0 : ℝ) s");
const hbound = "theorem foo : True := by\n  have hbound : ∀ s : ℝ, |s| < a → ‖c‖ ≤ M * Real.exp (e * s) := by\n    intro t hsb";
assert.strictEqual(lt("t", hbound), "t : ℝ");
assert.strictEqual(lt("hsb", hbound), "hsb : |t| < a", "renamed binders are substituted");
const stmt = "theorem bar (f : ℕ → ℕ) : ∀ n : ℕ, ∀ m, n ≤ m → f n ≤ f m := by\n  intro a\n  intro b hab";
assert.strictEqual(lt("a", stmt), "a : ℕ", "intro on the declaration statement");
assert.strictEqual(lt("hab", stmt), "hab : a ≤ b", "consecutive intro lines");
assert.strictEqual(lt("b", stmt), "b : _", "untyped ∀ binders stay unknown");
const termFun = "theorem baz : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 2 :=\n  fun x hx => by positivity";
assert.strictEqual(lt("hx", termFun), "hx : 0 ≤ x", "term-mode `fun`");
const notGoal = "theorem q : ¬ P := by\n  intro hp";
assert.strictEqual(lt("hp", notGoal), "hp : P");
const afterRw = "theorem r : ∀ x, P x := by\n  rw [foo]\n  intro x hx";
assert.strictEqual(lt("hx", afterRw), "hx : _", "goals changed by earlier tactics are not guessed");

// Destructuring local terms
const obt = [
  "theorem t (h : ∃ x : ℝ, 0 < x ∧ x < 1) (h' : A ↔ B) : True := by",
  "  obtain ⟨x, hx0, hx1⟩ := h",
  "  rcases h' with ⟨mp, mpr⟩",
  "  set y := x + 1 with hy"
].join("\n");
assert.strictEqual(lt("x", obt), "x : ℝ");
assert.strictEqual(lt("hx0", obt), "hx0 : 0 < x");
assert.strictEqual(lt("hx1", obt), "hx1 : x < 1");
assert.strictEqual(lt("mpr", obt), "mpr : B → A");
assert.strictEqual(lt("hy", obt), "hy : y = x + 1");
const alt = "theorem u (h : a < b ∨ b < a) : True := by\n  rcases h with h1 | h2\n  · exact h1\n  · exact h2";
assert.strictEqual(lt("h2", alt), "h2 : b < a");
const ev = "theorem v (hf : ∀ᶠ x in l, 0 < f x) : True := by\n  filter_upwards [hf] with y hy";
assert.strictEqual(lt("hy", ev), "hy : 0 < f y");
// Constant terms are deferred to the worker, with the bullet they're used in.
const cst = "theorem w {b : Ordinal} : True := by\n  obtain hb | hb := le_or_gt b 1\n  · simp\n  · have := hb";
const pend = bc.localVariableInfo("hb", cst).inferNeeded;
assert(pend && pend.term === "le_or_gt b 1" && pend.caseIdx === 2, JSON.stringify(pend));
// Receivers use inferred types.
assert.strictEqual(bc.inferReceiverNamespace("hx0", obt), "LT.lt");
console.log("   ✓ Local type inference verified.\n");

// 14. Replaying `rw … at h` (async: collected and awaited before the final verdict)
console.log("14. Testing rewrite replay...");
const asyncChecks = [];
const roundTrip = ["y ∈ Set.uIcc (0 : ℝ) s", "|x| < 1", "a * b * c = 1", "c * (a * b) = 1", "¬a = b", "∀ x ∈ s, f x = 0",
  "‖f x - g x‖ ≤ ε", "(f ∘ g) x = f (g x)", "x⁻¹ * x = 1", "↑n + 1 = ↑(n + 1)", "-(a - b) = b - a", "x ∈ {z : ℂ | |z.im| < a}",
  "‖fourierCoeff f k‖ ≤ M * Real.exp (-(2 * π * a / T) * |(k : ℝ)|)", "a ≤ b ∧ b ≤ c → a ≤ c"];
for (const t of roundTrip) assert.strictEqual(bc.showTerm(bc.parseTerm(t)), t, `parse/print round trip: ${t}`);
assert.strictEqual(bc.parseTerm("x +"), null, "malformed terms don't parse");

const SIGS = {
  "Set.uIcc_of_le": "{α : Type u_1} [Lattice α] {a b : α} (h : a ≤ b) : Set.uIcc a b = Set.Icc a b",
  "Set.uIcc_of_ge": "{α : Type u_1} [Lattice α] {a b : α} (h : b ≤ a) : Set.uIcc a b = Set.Icc b a",
  "mul_comm": "{G : Type u_1} [CommMagma G] (a b : G) : a * b = b * a",
  "sub_nonneg": "{α : Type u_1} [AddGroup α] [LE α] [AddRightMono α] {a b : α} : 0 ≤ a - b ↔ b ≤ a",
  "abs_of_nonneg": "{α : Type u_1} [Lattice α] [AddGroup α] {a : α} [AddLeftMono α] (h : 0 ≤ a) : |a| = a",
  "Nat.succ_eq_add_one": "(n : ℕ) : n.succ = n + 1",
  "add_zero": "{M : Type u} [AddZeroClass M] (a : M) : a + 0 = a",
  "add_comm": "{G : Type u_1} [AddCommMagma G] (a b : G) : a + b = b + a",
  "div_eq_iff": "{G₀ : Type u_3} [GroupWithZero G₀] {a b c : G₀} (hb : b ≠ 0) : a / b = c ↔ a = c * b"
};
const sigOf = async (n) => SIGS[n] || null;
const replayed = (text, name) => {
  const info = name.includes(".") ? bc.projectionInfo(name, text) : bc.localVariableInfo(name, text);
  if (!info.replay) return Promise.resolve(info.typeSignature);
  return bc.replayChanges(info.replay.baseType, info.replay.changes, text, sigOf).then(r => bc.describeReplay(info, r).typeSignature);
};
const expectReplay = (text, name, want, why) =>
  asyncChecks.push(replayed(text, name).then(got => assert.strictEqual(got, want, why)));

const uIccFull = uIccDecl + "\n  · rw [Set.uIcc_of_ge h] at hy\n    rw [abs_of_nonpos h]\n    exact (abs_le).mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩";
expectReplay(uIccDecl, "hy", "hy : y ∈ Set.Icc (0 : ℝ) s", "rw with a lemma (Lean: hy : y ∈ Set.Icc 0 s)");
expectReplay(uIccDecl, "hy.1", "hy.1 : (0 : ℝ) ≤ y", "projection after the rewrite");
expectReplay(uIccFull, "hy", "hy : y ∈ Set.Icc s (0 : ℝ)", "only the rewrite in the current `·` case applies");
expectReplay("example (a b c : ℕ) (h : a = b + c) (hb : b = 2) : a = 2 + c := by\n  rw [hb] at h\n  exact h", "h", "h : a = 2 + c", "local equation");
expectReplay("example (x y : ℝ) (h : x * y = 1) : True := by\n  rw [mul_comm] at h\n  trivial", "h", "h : y * x = 1", "first instance fixes the variables");
expectReplay("example (a b c : ℝ) (h : a * b * c = 1) : True := by\n  nth_rw 1 [mul_comm] at h\n  trivial", "h", "h : c * (a * b) = 1", "outermost instance first, parentheses where needed");
expectReplay("example (a b : ℝ) (h : a ≤ b) : True := by\n  rw [← sub_nonneg] at h\n  trivial", "h", "h : 0 ≤ b - a", "reversed iff");
expectReplay("example (x : ℝ) (h : |x| < 1) (hx : 0 ≤ x) : x < 1 := by\n  rw [abs_of_nonneg hx] at h\n  exact h", "h", "h : x < 1", "hypothesis argument fixes variables");
expectReplay("example (a : ℝ) (h : 2 * a = 4) : True := by\n  rw [show (2 : ℝ) * a = a * 2 by ring] at h\n  trivial", "h", "h : a * 2 = 4", "`show … by` rules");
expectReplay("example (n : ℕ) (h : n.succ = 5) : True := by\n  rw [Nat.succ_eq_add_one] at h\n  trivial", "h", "h : n + 1 = 5", "dot notation in the lemma");
expectReplay("example (a b : ℝ) (h : a + b = b + a + 0) : True := by\n  rw [add_zero, add_comm] at h\n  trivial", "h", "h : b + a = b + a", "several rules in order");
expectReplay("example (f : ℕ → ℕ) (hf : ∀ n, f n = n + 1) (h : f 3 = 4) : True := by\n  rw [hf 3] at h\n  trivial", "h", "h : 3 + 1 = 4", "local ∀-equation with an argument");
expectReplay("example (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) : True := by\n  simp only [Set.mem_Icc] at h\n  trivial", "h", "h : x ∈ Set.Icc (0:ℝ) 1  -- outdated", "simp can't be replayed: flagged, not presented as current");
expectReplay("example (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) : True := by\n  simp only [Set.mem_Icc] at h\n  exact h.1", "h.1", "h.1 : _  -- outdated", "projections of an outdated type are unknown");
expectReplay("example (a b : ℕ) (h : a = b) (hb : b = 2) : True := by\n  have : a = 2 := by rw [hb] at h; exact h\n  exact trivial", "h", "h : a = b", "a rewrite inside a nested `by` doesn't leak out");
expectReplay("example (p q : Prop) (hpq : p ↔ q) (hp : p ∧ True) : q := by\n  rw [hpq] at hp\n  exact hp.1", "hp", "hp : q ∧ True", "rewriting with an iff");
expectReplay("example (x : ℝ) (h : x = 1) : True := by\n  change x = 1 at h\n  trivial", "h", "h : x = 1", "`change … at h`");
expectReplay("example (a b c : ℝ) (hc : c ≠ 0) (h : a / c = b) : True := by\n  rw [div_eq_iff hc] at h\n  trivial", "h", "h : a = b * c",
  "the lemma's own variables can't capture locals with the same names (Lean: a = b * c)");
assert.deepStrictEqual(JSON.parse(JSON.stringify(bc.hypothesisChanges("hy", "(hy : P)\n  rw [a] at hy hz ⊢\n  -- rw [b] at hy\n  norm_num at *\n  exact hy", 0).map(c => c.kind))),
  ["rw", "opaque"], "comments are ignored; `at *` counts");

// 15. Checked against Lean on PR 45909: binders, `have h := lemma args`, ranges, big operators
console.log("15. Testing cases from checking PR 45909 against Lean...");
// Big-operator bodies use Mathlib's precedences (∑ body: 67), so `+ f n` is outside the sum.
assert.strictEqual(bc.parseTerm("∑ x ∈ Finset.range n, f x + f n").k, "bin", "∑ x ∈ s, f x + f n = (∑ …) + f n");
assert.strictEqual(bc.showTerm(bc.parseTerm("∑ x ∈ Finset.range n, (f x + f n)")), "∑ x ∈ Finset.range n, (f x + f n)");
// Binders match up to annotations and renaming; ranges match as terms.
const intA = bc.parseTerm("∫ y in (0 : ℝ)..s, g ((y : ℂ) * Complex.I)");
const intB = bc.parseTerm("∫ y : ℝ in (0:ℝ)..s, g ((y:ℂ) * Complex.I)");
const intC = bc.parseTerm("∫ (t : ℝ) in 0..s, g (↑t * Complex.I)");
assert(bc.matchTerm(intA, intB, new Set(), new Map()) && bc.matchTerm(intA, intC, new Set(), new Map()), "same integral, different spelling");
assert(!bc.matchTerm(intA, bc.parseTerm("∫ y in (0 : ℝ)..T, g ((y : ℂ) * Complex.I)"), new Set(), new Map()), "different range");
// `a..b` ranges are substituted; field accesses are not.
assert.strictEqual(bc.replaceWord("x in a..b, f x", "b", "T"), "x in a..T, f x");
assert.strictEqual(bc.replaceWord("x.b + b", "b", "T"), "x.b + T");

const hrectDecl = [
  "theorem foo : True := by",
  "  have hrect' : (∫ x : ℝ in (0:ℝ)..T, g ((x:ℂ)))",
  "      + Complex.I • (∫ y : ℝ in (0:ℝ)..s, g ((T:ℂ) + (y:ℂ) * Complex.I)) = 0 := by",
  "    simpa using hrect",
  "  have hvert_int : ∫ y in (0 : ℝ)..s, g ((T : ℂ) + (y : ℂ) * Complex.I)",
  "      = ∫ y in (0 : ℝ)..s, g ((y : ℂ) * Complex.I) :=",
  "    intervalIntegral.integral_congr (fun y hy => hvert y hy)",
  "  rw [hvert_int] at hrect'",
  "  linear_combination hrect'"
].join("\n");
expectReplay(hrectDecl, "hrect'", "hrect' : (∫ x : ℝ in (0:ℝ)..T, g (x : ℂ)) + Complex.I • (∫ y in (0 : ℝ)..s, g ((y : ℂ) * Complex.I)) = 0",
  "rewriting an integral spelled differently in the hypothesis (Lean agrees)");

// `have hb := lemma (a := …) … (f := fun x => …)`: instantiate and beta-reduce, as Lean does.
const NORM_INT = "{E : Type u_5} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b C : ℝ} {f : ℝ → E} (h : ∀ x ∈ Set.uIoc a b, ‖f x‖ ≤ C) : ‖∫ (x : ℝ) in a..b, f x‖ ≤ C * |b - a|";
const haveDecl = [
  "theorem foo : True := by",
  "    have hb := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)",
  "      (C := M * Real.exp (2 * π * k * s / T))",
  "      (f := fun x : ℝ => H ((x : ℂ) + (s : ℂ) * Complex.I))",
  "      (fun x _ => hpoint x)",
  "    rwa [sub_zero, abs_of_pos hT.out] at hb"
].join("\n");
const hbInfo = bc.localVariableInfo("hb", haveDecl);
assert(hbInfo.inferNeeded && hbInfo.inferNeeded.term.startsWith("norm_integral_le_of_norm_le_const (a := (0 : ℝ))"), "the whole multi-line term is read");
asyncChecks.push(bc.inferPending(hbInfo.inferNeeded, haveDecl, async () => NORM_INT).then(r => assert.strictEqual(r.typeSignature,
  "hb : ‖∫ (x : ℝ) in (0 : ℝ)..T, H ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ M * Real.exp (2 * π * k * s / T) * |T - (0 : ℝ)|",
  "Lean: ‖∫ (x : ℝ) in 0..T, H (↑x + ↑s * Complex.I)‖ ≤ M * rexp (2 * π * ↑k * s / T) * |T - 0|")));
// A local function applied to arguments: `have hb := hbound (-s) (by …)`.
const localApp = "theorem foo : True := by\n  have hbound : ∀ s : ℝ, |s| < a → ‖c‖ ≤ M * Real.exp (e * s) := by\n    intro s hsb\n    exact sorry\n  have hb := hbound (-s) (by rwa [abs_neg])\n  exact hb";
assert.strictEqual(bc.localVariableInfo("hb", localApp).typeSignature, "hb : ‖c‖ ≤ M * Real.exp (e * -s)");

// 16. Non-Mathlib PRs (AxiomMath/RogersRamanujan#3): files read at the PR's commit
console.log("16. Testing project indexing for collapsed diffs and non-Mathlib repos...");
const src = [
  "module",
  "public import RogersRamanujan.NumberTheory.QTheory.Defs",
  "public import Mathlib.Analysis.Normed.Ring.Basic",
  "/-! # Module doc",
  "theorem notReal : True := trivial -/",
  "namespace QTheory",
  "/-- Pentagonal sum. -/",
  "theorem hasSum_qPochhammerInf_self {R : Type*} [CommRing R]",
  "    {q : R} (hq : IsTopologicallyNilpotent q := by simp) :",
  "    HasSum (fun k : ℤ ↦ q ^ k) (q; q)_∞ := by",
  "  simp",
  "section",
  "theorem _root_.enormAt_X : enormAt φ q X = ‖q‖ₑ := rfl",
  "end",
  "@[deprecated (since := \"2026-11-12\")] alias old_name := hasSum_qPochhammerInf_self",
  "end QTheory"
].join("\n");
const scanned = JSON.parse(JSON.stringify(prScanner.scanSource(src, "RogersRamanujan/NumberTheory/QTheory/Pentagonal.lean")));
assert.deepStrictEqual(scanned.map(d => d.name), ["QTheory.hasSum_qPochhammerInf_self", "enormAt_X", "QTheory.old_name"], "namespaces qualify names; comments are skipped");
assert(scanned[0].typeSignature.endsWith(": HasSum (fun k : ℤ ↦ q ^ k) (q; q)_∞"), `a default value inside a binder doesn't end the signature: ${scanned[0].typeSignature}`);
assert.strictEqual(scanned[0].docstring, "Pentagonal sum.");
assert.strictEqual(scanned[0].module, "RogersRamanujan.NumberTheory.QTheory.Pentagonal");
prScanner.reset();
prScanner.declarations.set("enormAt_X", { name: "enormAt_X", element: {}, source: "pr_diff" });
prScanner.addDeclarations(scanned);
assert.strictEqual(prScanner.find("enormAt_X").source, "pr_diff", "declarations read from the page keep priority");
assert.strictEqual(prScanner.find("hasSum_qPochhammerInf_self").name, "QTheory.hasSum_qPochhammerInf_self", "short names find fetched declarations");
assert.strictEqual(prScanner.find("QTheory.hasSum_qPochhammerInf_self").lineNumber, 8);

{
  // What a structure extends is no part of its signature as Lean prints it: told below, and its fields are found through it.
  const decls = JSON.parse(JSON.stringify(prScanner.scanSource([
    "/-- Both. -/", "structure Both (d : ℕ) (R : Type*) extends Packing (d + 1), toPair : Pair R ℕ, Lone : Type where", "  last : ℕ",
    "class Plain (α : Type*) extends Lone", "abbrev Three := Both 3 ℕ", "def three : Both 3 ℕ := by", "private theorem mine : True := trivial", "axiom bad : False"
  ].join("\n"), "S.lean")));
  const find = (name) => decls.find(d => d.name === name);
  assert.strictEqual(find("Both").typeSignature, "Both.{u_1} (d : ℕ) (R : Type u_1) : Type");
  assert.strictEqual(find("Both").docstring, "Both.\n\n*Extends `Packing (d + 1)`, `Pair R ℕ`, `Lone`.*");
  assert.deepStrictEqual(decls.filter(d => /^Both\../.test(d.name)).map(d => [d.name, d.lineNumber]), [["Both.toPacking", 2], ["Both.toPair", 2], ["Both.toLone", 2], ["Both.last", 3]]);
  assert(find("Both.toPair").typeSignature.endsWith("(self : Both d R) : Pair R ℕ"), find("Both.toPair").typeSignature);
  assert.deepStrictEqual(["Both", "Plain", "Three", "three"].map(n => find(n).parents), [["Packing", "Pair", "Lone"], ["Lone"], ["Both"], []]);
  assert.deepStrictEqual([find("mine").private, find("three").private, find("bad").kind], [true, false, "axiom"]);

  // In a pull request, what its page shows is gone to by a click: that entry stays, for the declaration it is.
  prScanner.reset();
  const onPage = { name: "size", kind: "def", element: {}, source: "pr_diff", filePath: "A.lean", lineNumber: 5, signature: ": ℕ", typeSignature: "def size : ℕ" };
  prScanner.declarations.set("size", onPage);
  const file = (name, lineNumber, filePath = "A.lean") => ({ name, declaredAs: "size", shortName: "size", kind: "def", filePath, lineNumber, signature: `(n : ℕ) : ${name}`, typeSignature: `def ${name}`, source: "project" });
  prScanner.addDeclarations([file("X.size", 5), file("Y.size", 2, "B.lean")]);
  assert.strictEqual(prScanner.exactly("X.size"), onPage, "the page's entry");
  assert.strictEqual(onPage.typeSignature, "def X.size", "with the signature that the whole file tells");
  assert.strictEqual(prScanner.exactly("Y.size").filePath, "B.lean", "another file's has no line on the page");
  const again = { ...onPage, signature: ": ℕ", typeSignature: "def size : ℕ" };
  prScanner.declarations.set("size", again); // (read from the page again, as GitHub shows more of it)
  assert.deepStrictEqual([prScanner.exactly("X.size"), again.typeSignature], [again, "def X.size"]);
  prScanner.addDeclarations([file("Z.size", 9)]);
  assert.strictEqual(prScanner.exactly("Z.size").lineNumber, 9, "nor has another of that file's");
  assert.strictEqual(prScanner.exactly("X.size"), again);
  assert.strictEqual(prScanner.exactly("W.size"), null, "a name Lean gives is that name, not one that ends like it");
  // The nearest file's keeps a name; a declaration of just that name comes before one that only ends so.
  prScanner.reset();
  prScanner.addDeclarations([{ ...file("X.size", 1, "Near.lean"), declaredAs: "X.size" }, { ...file("X.size", 2, "Far.lean"), declaredAs: "X.size" }]);
  assert.deepStrictEqual([prScanner.find("X.size").filePath, prScanner.find("size").name], ["Near.lean", "X.size"]);
  prScanner.addDeclarations([file("size", 3, "Far.lean")]);
  assert.strictEqual(prScanner.find("size").name, "size");
  prScanner.reset();
}

// Tokens that aren't names: `∑'`, notation suffixes, simp options.
assert.strictEqual(tok("  ∑' n : ℤ, f n", "'"), null);
assert.strictEqual(tok("  enormAt φ q (a; g)_N ≠ ⊤", "_N"), null);
assert.strictEqual(tok("  simp +contextual [coeff_X_pow]", "contextual"), null);
assert.strictEqual(bc.localVariableInfo("m", "def evalAt (f : R⟦X⟧) : 𝕜 := ∑' m, φ (f.coeff m)").typeSignature, "m : _", "`∑'` binds its variable");
// Notation types and heads.
assert.strictEqual(bc.typeHead("ℝ≥0∞", null), "ENNReal");
assert.strictEqual(bc.typeHead("(Polynomial ℤ)⟦X⟧", null), "PowerSeries");
assert.strictEqual(bc.typeHead("R[X]", null), "Polynomial");
assert.strictEqual(bc.typeHead("(∀ᶠ (x : α) in l, ∀ i ∈ I, p i x) ↔ ∀ i ∈ I, ∀ᶠ (x : α) in l, p i x", null), "Iff", "binders inside parentheses don't hide a top-level ↔");
// The receiver fills its parameter, matched as a term (also instance parameters).
assert.strictEqual(bc.receiverResultType("{p : Prop} [self : Fact p] : p", "Fact (0 < T)"), "0 < T");
// (the type once the field is applied to its remaining arguments: `h.mpr hq : P x`)
assert.strictEqual(bc.receiverResultType("{a b : Prop} (self : a ↔ b) : b → a", "P x ↔ Q x"), "P x");
// `have h (i : ℕ) := lemma …` has a ∀ type.
const paramHave = "theorem t (ha : 0 < a) : True := by\n  have hag (i : ℕ) := hpos ha i\n  exact trivial";
asyncChecks.push(bc.inferPending(bc.localVariableInfo("hag", paramHave).inferNeeded, paramHave,
  async () => "{a : ℝ} (ha : 0 < a) (i : ℕ) : 0 < a ^ i").then(r => assert.strictEqual(r.typeSignature, "hag : ∀ (i : ℕ), 0 < a ^ i")));

// The worker follows in-repo imports (not Mathlib's) and marks the PR's own files.
const fakeFiles = {
  "RogersRamanujan/A.lean": "import RogersRamanujan.B\nimport Mathlib.Data.Nat.Basic\ntheorem a_thm : True := trivial",
  "RogersRamanujan/B.lean": "public import RogersRamanujan.C\nnamespace QTheory\ntheorem b_thm : True := trivial\nend QTheory",
  "RogersRamanujan/C.lean": "def c_def : ℕ := 0"
};
const realGetFileText = context.getFileText;
// The parts of a file's URL come from the page: each stays one part, and none can lead elsewhere.
assert.strictEqual(context.githubPath('o', 'r', 'main', 'A', 'B ?#%.lean'), 'o/r/main/A/B%20%3F%23%25.lean');
assert.strictEqual(context.githubPath('..%2F', 'x/y'), '..%252F/x%2Fy');
for (const bad of [['o', '..'], ['o', '.'], ['o', ''], ['o', null]]) assert.strictEqual(context.githubPath(...bad), null, `refused: ${bad}`);
asyncChecks.push(Promise.all([
  realGetFileText({ owner: 'o', repo: 'r', sha: '..', side: 'right', path: '../../settings/x.lean' }),
  realGetFileText({ owner: 'o', repo: 'r', sha: 'abc', side: 'right', path: 'A/../../../settings.lean' }),
  realGetFileText({ owner: '..', repo: 'r', sha: 'abc', side: 'right', path: 'A.lean' }),
  context.getPrRevision('o', 'r', '1/../../x'),
]).then(answers => assert.deepStrictEqual(answers, [null, null, null, null], 'a page cannot point the worker at other URLs')));
const fetched = [];
context.getFileText = async (ref) => { fetched.push(ref.path); return fakeFiles[ref.path] || null; };
/** The parts in which the worker gives a project's declarations, as a page asks for them. */
const projectParts = async (request) => {
  const parts = [];
  let more;
  do {
    const res = JSON.parse(JSON.stringify(await context.projectDeclarations(Object.assign({ more }, request))));
    parts.push(res.declarations);
    more = res.more;
  } while (more);
  return parts;
};
const named = (d) => `${d.name}${d.inPR ? "*" : ""}`;
asyncChecks.push((async () => {
  const parts = await projectParts({ owner: "AxiomMath", repo: "RogersRamanujan", sha: "abc", paths: ["RogersRamanujan/A.lean"] });
  assert.deepStrictEqual(parts.flat().map(named), ["a_thm*", "QTheory.b_thm", "c_def"]);
  assert.deepStrictEqual(parts[0].map(named), ["a_thm*"], "the page's own file comes first, without waiting for what it imports");
  assert(!fetched.some(p => p.startsWith("Mathlib/")), "Mathlib imports are left to Loogle");
  // A file page's file (a branch's): nothing in it is "changed".
  assert.deepStrictEqual((await projectParts({ owner: "AxiomMath", repo: "RogersRamanujan", ref: "feat/x", sha: "abc", paths: ["RogersRamanujan/C.lean"] })).flat().map(named), ["c_def"]);
  // What holds at a line of one, for a page to find which declaration a name means there.
  fakeFiles["RogersRamanujan/D.lean"] = "namespace QTheory\nvariable {q : ℕ}\ntheorem d_thm : True := trivial";
  const place = await new Promise((resolve) => workerListeners[0]({ action: "FILE_SCOPE", fileRef: { owner: "AxiomMath", repo: "RogersRamanujan", sha: "abc", path: "RogersRamanujan/D.lean", line: 3 } }, GITHUB_TAB, resolve));
  assert.deepStrictEqual([[...place.scope].map(s => [s.ns, s.origin]), [...place.variables].map(v => [v.name, v.type])], [[["QTheory", "namespace"]], [["q", "ℕ"]]]);
  // After the worker was stopped the id of a part says nothing: the project is read from the start.
  const again = await context.projectDeclarations({ owner: "AxiomMath", repo: "RogersRamanujan", sha: "abc", paths: ["RogersRamanujan/A.lean"], more: "gone" });
  assert.strictEqual(again.declarations[0].name, "a_thm");

  // A project whose sources are in a folder (`srcDir = "Lean"`): its modules are found there, and
  // are called what an import calls them. `Lean.…` is Lean's, whatever that folder is called.
  const inFolder = {
    "Lean/Conductor/Count.lean": "module\n\npublic import Conductor.Rows\nimport Lean.Elab.Command\nimport Mathlib.Tactic.Ring\nnamespace Conductor\ntheorem count (h : Input) : True := trivial\nend Conductor",
    "Lean/Conductor/Rows.lean": "public import Conductor.Input\ntheorem rows : True := trivial",
    "Lean/Conductor/Input.lean": "/-- An input. -/\ndef Conductor.Input : Prop := True",
    "Lean/Conductor.lean": "import Conductor.Count", "Lean/Elab.lean": "", "lakefile.toml": ""
  };
  const sha = "d".repeat(40);
  const asked = [];
  const realFetchText = context.fetchText;
  fetched.length = 0;
  context.getFileText = async (ref) => { fetched.push(ref.path); return inFolder[ref.path] || null; };
  context.fetchText = async (url) => { asked.push(url); return url.includes("/tree-list/") ? JSON.stringify({ paths: Object.keys(inFolder) }) : null; };
  try {
    const found = (await projectParts({ owner: "o", repo: "conductor", ref: "main", sha, paths: ["Lean/Conductor/Count.lean"] })).flat();
    assert.deepStrictEqual(found.map(d => [d.name, d.module, d.filePath, d.lineNumber]), [
      ["Conductor.count", "Conductor.Count", "Lean/Conductor/Count.lean", 7],
      ["rows", "Conductor.Rows", "Lean/Conductor/Rows.lean", 2],
      ["Conductor.Input", "Conductor.Input", "Lean/Conductor/Input.lean", 2]]);
    assert.deepStrictEqual(fetched, ["Lean/Conductor/Count.lean", "Lean/Conductor/Rows.lean", "Lean/Conductor/Input.lean"], "and no file is asked for that is not there");
    assert.deepStrictEqual(asked, [`https://github.com/o/conductor/tree-list/${sha}`], "the list of files is asked for once");
  } finally {
    context.fetchText = realFetchText;
    context.getFileText = realGetFileText;
  }
})());

// Which of a repository's files a module is. The layouts are those of real repositories.
{
  const layout = (...paths) => ({
    all: new Set(paths.filter(p => p.endsWith('.lean'))),
    byName: paths.filter(p => p.endsWith('.lean')).reduce((m, p) => { const n = p.split('/').pop(); return m.set(n, [...(m.get(n) || []), p]); }, new Map()),
    projects: paths.filter(p => /(^|\/)lakefile\.(lean|toml)$/.test(p)).map(p => p.replace(/[^/]*$/, ''))
  });
  const find = context.moduleFile;
  const top = layout('lakefile.toml', 'PFR.lean', 'PFR/Main.lean', 'PFR/Mathlib/Data/Set/Card.lean', 'PFR/Tactic/Aesop.lean');
  assert.strictEqual(find('PFR.Main', 'PFR.lean', top), 'PFR/Main.lean');
  assert.strictEqual(find('PFR.Mathlib.Data.Set.Card', 'PFR/Main.lean', top), 'PFR/Mathlib/Data/Set/Card.lean');
  assert.strictEqual(find('Mathlib.Data.Set.Card', 'PFR/Mathlib/Data/Set/Card.lean', top), null, "Mathlib's file, not what the project adds to it");
  assert.strictEqual(find('Aesop', 'PFR/Main.lean', top), null);
  assert.strictEqual(find('PFR.Gone', 'PFR/Main.lean', top), null, 'a file that is not there is not asked for');
  const folder = layout('lakefile.toml', 'Lean/Checks.lean', 'Lean/Conductor.lean', 'Lean/Conductor/Basic.lean');
  assert.strictEqual(find('Conductor.Basic', 'Lean/Conductor.lean', folder), 'Lean/Conductor/Basic.lean');
  assert.strictEqual(find('Conductor', 'Lean/Checks.lean', folder), 'Lean/Conductor.lean');
  assert.strictEqual(find('Lean.Elab', 'Lean/Conductor/Basic.lean', folder), null);
  // Several source folders in one project, and tests named like what they test.
  const many = layout('lakefile.lean', 'src/verso/Verso.lean', 'src/verso/Verso/Doc.lean', 'src/manual/VersoManual.lean', 'src/manual/VersoManual/Basic.lean',
    'src/tests/VersoTests.lean', 'src/tests/VersoTests/VersoManual.lean', 'src/tests/VersoTests/Doc.lean');
  assert.strictEqual(find('Verso.Doc', 'src/manual/VersoManual/Basic.lean', many), 'src/verso/Verso/Doc.lean');
  assert.strictEqual(find('VersoManual', 'src/tests/VersoTests/Doc.lean', many), 'src/manual/VersoManual.lean');
  assert.strictEqual(find('Aesop', 'AesopTest/Aesop.lean', layout('lakefile.toml', 'Aesop.lean', 'Aesop/Main.lean', 'AesopTest/Aesop.lean')), 'Aesop.lean');
  // Lake projects of their own below the first: each has its own `Util`, or uses the first's.
  const nested = layout('lakefile.toml', 'Util.lean', 'a/lakefile.toml', 'a/A.lean', 'a/Util.lean', 'b/lakefile.toml', 'b/B.lean', 'b/C.lean');
  assert.strictEqual(find('Util', 'a/A.lean', nested), 'a/Util.lean');
  assert.strictEqual(find('Util', 'b/B.lean', nested), 'Util.lean');
  assert.strictEqual(find('C', 'b/B.lean', nested), 'b/C.lean');
  assert.strictEqual(find('«my-lib».«A.B»', 'x/Main.lean', layout('x/my-lib/A.B.lean')), 'x/my-lib/A.B.lean');
  // No list of the files: the folder of the importing file's own library, or the top.
  assert.strictEqual(find('Conductor.Basic', 'Lean/Conductor/Count.lean', null), 'Lean/Conductor/Basic.lean');
  assert.strictEqual(find('Batteries.Data.Fin', 'Batteries/Data/List.lean', null), 'Batteries/Data/Fin.lean');
  assert.strictEqual(find('DifferentProofs.Basic', 'DifferentProofsBlueprint/Ch1.lean', null), 'DifferentProofs/Basic.lean');
  assert.strictEqual(find('Mathlib.Order.Basic', 'A/B.lean', null), null);
  assert.deepStrictEqual([...context.importsOf('module\n\npublic import A.B\nmeta import C\nimport all «my-lib».D -- why\npublic meta import Δ.x₁')], ['A.B', 'C', '«my-lib».D', 'Δ.x₁']);
}

/** A GitHub page with the content scripts in it: `worker(message, answer)` is the worker, `log` what is shown. */
function lensPage(pathname, worker) {
  const log = [];
  const listeners = {};
  const page = {
    console, setTimeout, clearTimeout, location: { pathname },
    document: { addEventListener: (type, f) => { listeners[type] = f; }, getElementById: () => null, querySelector: () => null, querySelectorAll: () => [], body: {} },
    Node: { ELEMENT_NODE: 1, TEXT_NODE: 3 }, MutationObserver: function () { this.observe = () => {}; },
    chrome: { runtime: { onMessage: { addListener: () => {} }, lastError: null, sendMessage: (message, cb) => worker(message, cb || (() => {})) },
      storage: { local: { get: (k, cb) => cb({}), set: () => {} } } }
  };
  page.window = page; page.self = page; page.addEventListener = () => {};
  page.VersoTooltipView = {
    isPinned: false, isVisible: () => false, clearHideTimer: () => {}, scheduleHide: () => {},
    showLoading: (token, rect, shade, what) => log.push(`${token}: ${what}`),
    show: (data) => log.push(data.kind === 'namespace' || data.ambiguous ? data.docstring : `${data.name} at ${data.filePath}:${data.lineNumber}`), hide: () => log.push('hidden')
  };
  vm.createContext(page);
  for (const f of ['content/builtins_db.js', 'content/lean_tokenizer.js', 'content/lean_terms.js', 'content/binder_context.js', 'content/term_hover.js', 'content/pr_scanner.js', 'content/content.js']) {
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', f), 'utf8'), page);
  }
  return { page, log, listeners };
}
const wait = (ms = 0) => new Promise((resolve) => setTimeout(resolve, ms));

// A page hovered while the project's files are still being read, in parts.
asyncChecks.push((async () => {
  const sha = 'e'.repeat(40);
  const asked = []; // PROJECT_DECLARATIONS, each answered when the test says so
  const lookups = [];
  const { page, log } = lensPage(`/o/r/blob/${sha}/Lean/A.lean`, (message, cb) => {
    if (message.action === 'PROJECT_DECLARATIONS') asked.push({ message, answer: cb });
    else if (message.action === 'LOOKUP_TOKEN') { lookups.push(message.token); cb(null); }
    else cb(null);
  });
  for (let k = 0; k < 40 && !asked.length; k++) await wait(50); // (the page is read a moment after it loads)
  assert.strictEqual(JSON.stringify(asked.map(a => a.message)), JSON.stringify([{ action: 'PROJECT_DECLARATIONS', sha, paths: ['Lean/A.lean'], owner: 'o', repo: 'r', ref: sha }]));
  page.VersoBinderContext.contextFromDom = () => 'theorem t : near deep nowhere := by';
  const hover = (token, fullChain = token) => {
    log.length = 0;
    page.VersoContentInternals.hovering(token);
    page.VersoContentInternals.triggerHoverLookup({ token, subToken: token, chainUpToCursor: token, fullChain, linePrefix: '  x ', lineSuffix: '', boundingRect: {}, shade: [], textNode: {}, column: 2 });
  };
  const decl = (name, lineNumber) => ({ name, declaredAs: name, shortName: name, kind: 'def', typeSignature: name, filePath: 'Lean/B.lean', lineNumber, source: 'project' });

  hover('deep');
  await wait(260);
  assert.deepStrictEqual(log, ["deep: Reading the project's files..."], 'a hover that has to wait says so');
  asked[0].answer({ declarations: [decl('near', 3)], more: 'x1' });
  await wait(5);
  assert.strictEqual(asked.length, 2, 'the next part is asked for');
  assert.strictEqual(asked[1].message.more, 'x1');
  assert.strictEqual(log.length, 1, 'and the hover goes on waiting');
  hover('near');
  assert.deepStrictEqual(log, ['near at Lean/B.lean:3'], 'a name of the first part is there while the others are read');
  hover('deep');
  asked[1].answer({ declarations: [decl('deep', 70)], more: 'x1' });
  await wait(5);
  assert.deepStrictEqual(log, ['deep at Lean/B.lean:70'], 'shown with the part it is in');
  await wait(200);
  assert.strictEqual(log.length, 1, 'and no sign of waiting comes after it');
  hover('nowhere');
  assert.deepStrictEqual(lookups, [], 'a name the project may still have is not looked up elsewhere yet');
  asked[2].answer({ declarations: [] });
  await wait(5);
  assert.deepStrictEqual([...lookups, ...log], ['nowhere', 'hidden'], 'then it is, and the card goes when it is found nowhere');
  assert.strictEqual(asked.length, 3);
  // The first part of `Local.deep`, in the project's `namespace Conductor`: the namespace `Conductor.Local`.
  page.LeanPRScanner.addDeclarations([decl('Conductor.Local.other', 1), decl('Conductor.Local.deep', 2), decl('Conductor.Localized.x', 3)]);
  hover('Local', 'Local.deep');
  assert.deepStrictEqual(log, ['A namespace of this project. Some of its declarations:\n\n- `Conductor.Local.deep`\n- `Conductor.Local.other`']);
  page.VersoContentInternals.hovering(null);
})());

// Which declaration a name means depends on where it is written. (The two files compile, and what is
// expected here is what Lean's `.ilean` of `P/Main.lean` says each name is.)
asyncChecks.push((async () => {
  const base = [
    'namespace Outer',
    '/-- Outer\'s. -/',
    'def size : Nat := 1',
    'protected def length : Nat := 2',
    'private def hidden : Nat := 3',
    'namespace Inner',
    'def size : Nat := 4',
    'def depth : Nat := 5',
    'end Inner',
    'end Outer',
    '',
    'namespace Other',
    'def size : Nat := 6',
    'def hidden : Nat := 7',
    'def weight : Nat := 8',
    'end Other',
    '',
    '/-- A packing. -/',
    'structure Packing (d : Nat) where',
    '  /-- Its centers. -/',
    '  centers : List Nat',
    '  radius : Nat',
    '',
    'theorem Packing.symm {d : Nat} (P : Packing d) : P.radius = P.radius := rfl',
    'theorem BitVec.mine (x : BitVec 8) : x = x := rfl',
    'axiom sizeℤ! : Outer.size = 1'
  ];
  const main = [
    'import P.Base',
    '',
    '/-- A periodic one. -/',
    'structure Periodic (d : Nat) extends Packing d where',
    '  lattice : Nat',
    '',
    'abbrev Standard := Periodic 3',
    '',
    'namespace Outer',
    'theorem outside : size = 1 := rfl',
    'theorem fromTop : _root_.Other.size = 6 := rfl',
    'theorem part : Inner.depth = 5 := rfl',
    'namespace Inner',
    'theorem inside : size = 4 := rfl',
    'end Inner',
    'open Inner in',
    'theorem opened : depth = 5 := rfl',
    'end Outer',
    '',
    'section',
    'open Outer',
    '  Other',
    'theorem unhidden : hidden = 7 := rfl',
    'theorem early : weight = 8 := rfl',
    'end',
    '',
    'open Other (weight) in',
    'theorem listed : weight = 8 := rfl',
    '',
    'open Outer List in',
    'theorem guarded (l : List Nat) : length l = length l := rfl',
    '',
    'theorem fields (P : Periodic 2) (S : Standard) : P.centers = P.toPacking.centers ∧ S.radius = S.radius := ⟨rfl, rfl⟩',
    '',
    'theorem own (P : Packing 2) : P.radius = P.radius := P.symm',
    '',
    'theorem library (a b : Nat) (h : a = b) : b = a := h.symm',
    'theorem either (a b : Nat) (h : a = b) : b = a := (id h).symm',
    'theorem rare (P : Packing 2) : (id P).radius = P.radius := rfl',
    'theorem bits (x : BitVec 8) : x = x := BitVec.mine x',
    '',
    'namespace Other',
    'theorem continued : Outer.size + 5 =',
    '    size := rfl',
    'theorem wrapped : Nat.le',
    '    size',
    '    size := Nat.le_refl 6',
    'theorem within : True := by',
    '  have : Outer.size + 5 =',
    '      size := rfl',
    '  trivial',
    'end Other',
    '',
    'def made : Periodic 2 where',
    '  centers := []',
    '  radius := Outer.size',
    '  lattice := 1',
    '',
    'theorem marked : Outer.size = 1 := sizeℤ!',
    '',
    'open Other in',
    'open Outer hiding size in',
    'theorem without : size = 6 := rfl',
    '',
    'open Outer Inner in',
    'theorem chained : depth = 5 := rfl',
    '',
    'namespace Outer',
    'mutual',
    'def even : Nat → Bool',
    '  | 0 => true',
    '  | n + 1 => odd n',
    'def odd : Nat → Bool',
    '  | 0 => false',
    '  | n + 1 => even n',
    'end',
    'theorem later : size = 1 := rfl',
    'theorem last (h : odd 1 = even 0) : even 0 = odd 1 := h.symm',
    'end Outer',
    '',
    'def weight : Nat := 9'
  ];
  const texts = { 'P/Base.lean': base.join('\n'), 'P/Main.lean': main.join('\n') };
  const sha = 'f'.repeat(40);
  const loogle = [];
  const scopes = [];
  let library = {};
  const { page, log, listeners } = lensPage(`/o/r/blob/${sha}/P/Main.lean`, (message, cb) => {
    if (message.action === 'PROJECT_DECLARATIONS') {
      const all = ['P/Main.lean', 'P/Base.lean'].flatMap((file) => prScanner.scanSource(texts[file], file));
      cb({ declarations: message.repo === 'r' ? JSON.parse(JSON.stringify(all)) : [] });
    } else if (message.action === 'FILE_SCOPE') {
      const { path: file, line } = message.fileRef;
      scopes.push(line);
      setTimeout(() => cb(JSON.parse(JSON.stringify({ scope: scopeAt(texts[file], line), variables: prScanner.variablesAt(texts[file], line) }))));
    } else if (message.action === 'LOOKUP_TOKEN') {
      loogle.push(message.token);
      cb(library[message.token] ? { success: true, data: library[message.token] } : null);
    } else cb(null);
  });
  page.VersoBinderContext.contextFromDom = (node) => page.VersoBinderContext.declarationContext(node.lines, node.line - 1);
  page.VersoBinderContext.fileRefFromDom = (node) => ({ owner: 'o', repo: 'r', ref: sha, sha, side: 'right', path: 'P/Main.lean', line: node.line });
  for (let k = 0; k < 40 && !page.LeanPRScanner.read.size; k++) await wait(50);
  /** Hovers the `nth` `word` of a line: what is shown last, and what Loogle was asked for. */
  const hover = async (line, word, nth = 1) => {
    const text = main[line - 1];
    const at = [...text.matchAll(new RegExp(`(?<![\\p{L}_])${word}(?![\\p{L}_])`, 'gu'))][nth - 1].index;
    const t = page.LeanTokenizer.extractTokenFromLine(text, at);
    log.length = 0;
    loogle.length = 0;
    scopes.length = 0;
    page.VersoContentInternals.hovering(t.token);
    page.VersoContentInternals.triggerHoverLookup({ token: t.token, subToken: t.subToken, chainUpToCursor: t.chainUpToCursor, fullChain: t.fullChain,
      tacticPosition: page.LeanTokenizer.isTacticPosition(text.slice(0, t.start)), linePrefix: text.slice(0, t.start), tokenText: text.slice(t.start, t.end), lineSuffix: text.slice(t.end),
      column: t.subStart, columnEnd: t.subEnd, boundingRect: {}, shade: [], textNode: { line, lines: main } });
    await wait(10);
    assert(scopes.length <= 1, 'what holds at the line is asked for once');
    return { shown: log[log.length - 1], asked: [...loogle] };
  };
  const at = (name) => {
    const [file, lines] = name[0] === '/' ? ['P/Main.lean', main] : ['P/Base.lean', base];
    const [full, line] = name.replace('/', '').split(' < ');
    return `${full} at ${file}:${lines.indexOf(line) + 1}`;
  };
  const SIZE = { outer: 'Outer.size < def size : Nat := 1', inner: 'Outer.Inner.size < def size : Nat := 4', other: 'Other.size < def size : Nat := 6' };
  const DEPTH = 'Outer.Inner.depth < def depth : Nat := 5';
  const WEIGHT = 'Other.weight < def weight : Nat := 8';
  const CENTERS = 'Packing.centers <   centers : List Nat';
  const RADIUS = 'Packing.radius <   radius : Nat';
  for (const [line, word, nth, meant, why] of [
    [10, 'size', 1, SIZE.outer, 'the namespace around it'],
    [14, 'size', 1, SIZE.inner, 'the innermost one first'],
    [11, 'size', 1, SIZE.other, '`_root_`'],
    [12, 'depth', 1, DEPTH, 'a name that starts in a namespace around it'],
    [17, 'depth', 1, DEPTH, 'an `open` of a name from the namespace around it'],
    [23, 'hidden', 1, 'Other.hidden < def hidden : Nat := 7', "not another file's `private` one; and an `open` goes on on the next line"],
    [24, 'weight', 1, WEIGHT, 'not one that is declared further down'],
    [27, 'weight', 1, WEIGHT, 'a name listed by an `open`'],
    [28, 'weight', 1, WEIGHT, 'opened by that name only'],
    [33, 'centers', 1, CENTERS, 'a field of what the structure extends'],
    [33, 'toPacking', 1, '/Periodic.toPacking < structure Periodic (d : Nat) extends Packing d where', 'the projection to it'],
    [33, 'centers', 2, CENTERS, 'and a field after that'],
    [33, 'radius', 1, RADIUS, 'a field of what a type is an abbreviation of'],
    [35, 'symm', 1, 'Packing.symm < theorem Packing.symm {d : Nat} (P : Packing d) : P.radius = P.radius := rfl', "the project's, by the type of what is before it"],
    [39, 'radius', 1, RADIUS, 'a name few types have, of a term whose type is not known'],
    [44, 'size', 1, SIZE.other, 'the last line of a statement is no field'],
    [47, 'size', 1, SIZE.other, 'nor is it after a line without an operator'],
    [50, 'size', 1, SIZE.other, 'nor is that of a `have`'],
    [55, 'centers', 1, CENTERS, 'a field being given'],
    [56, 'radius', 1, RADIUS, 'and the next'],
    [57, 'lattice', 1, '/Periodic.lattice <   lattice : Nat', "and the structure's own"],
    [59, 'sizeℤ!', 1, 'sizeℤ! < axiom sizeℤ! : Outer.size = 1', 'an axiom, and a name with `ℤ` and `!`'],
    [62, 'size', 1, SIZE.outer, 'a name an `open` leaves out'],
    [63, 'size', 1, SIZE.other, 'which is not meant then'],
    [66, 'depth', 1, DEPTH, 'an `open` of a name from the one before it'],
    [77, 'size', 1, SIZE.outer, 'after the `end` of a `mutual`'],
    [78, 'even', 1, '/Outer.even < def even : Nat → Bool', 'and one declared in it'],
    [72, 'odd', 1, '/Outer.odd < def odd : Nat → Bool', 'which know each other'],
    [75, 'even', 1, '/Outer.even < def even : Nat → Bool', 'both ways']
  ]) {
    const { shown, asked } = await hover(line, word, nth);
    assert.deepStrictEqual([shown, asked], [at(meant), []], `${why}: ${main[line - 1].trim()}`);
  }

  // Names the library has too are asked of Loogle; the project's is what is left, or one of several.
  assert.deepStrictEqual(await hover(31, 'length', 1), { shown: 'hidden', asked: ['length'] }, '`Outer.length` is `protected`: not meant by `length`');
  assert.deepStrictEqual((await hover(37, 'symm')).asked, ['Eq.symm'], "a library type's own field");
  library = { 'Eq.symm': { name: 'Eq.symm', filePath: 'Init', lineNumber: 1 } };
  assert.strictEqual((await hover(37, 'symm')).shown, 'Eq.symm at Init:1');
  const either = await hover(38, 'symm');
  assert.strictEqual(either.asked.length, 1, 'a name many types have, of a term whose type is not known');
  assert.strictEqual(either.shown, at('Packing.symm < theorem Packing.symm {d : Nat} (P : Packing d) : P.radius = P.radius := rfl'), "the project's when Loogle has none");
  library = { [either.asked[0]]: { name: 'symm', kind: 'ambiguous', ambiguous: true, docstring: 'Several:\n\n- `Eq.symm`\n- `Iff.symm`' } };
  assert.strictEqual((await hover(38, 'symm')).shown, 'Several:\n\n- `Packing.symm` (this project: `P/Base.lean:24`)\n- `Eq.symm`\n- `Iff.symm`', 'and else one of those it may be');

  // A namespace of the project's own is known here: nobody is asked. One of the library's may be a type.
  const outer = await hover(43, 'Outer');
  assert.deepStrictEqual([outer.shown.split('\n')[0], outer.asked], ['A namespace of this project. Some of its declarations:', []]);
  library = {};
  assert.deepStrictEqual(await hover(40, 'BitVec', 2), { shown: 'A namespace of this project. Some of its declarations:\n\n- `BitVec.mine`', asked: ['BitVec'] });
  library = { BitVec: { name: 'BitVec', kind: 'structure', filePath: 'Init', lineNumber: 2 } };
  assert.strictEqual((await hover(40, 'BitVec', 2)).shown, 'BitVec at Init:2', 'a type of the library that the project says more about');

  // Another project, which GitHub goes to without loading the page anew: nothing of this one is meant there.
  assert.strictEqual(page.LeanPRScanner.find('Outer.size').lineNumber, 3);
  page.location.pathname = `/o/elsewhere/blob/${'a'.repeat(40)}/Q.lean`;
  listeners['turbo:load']();
  for (let k = 0; k < 40 && page.LeanPRScanner.find('Outer.size'); k++) await wait(50);
  assert.strictEqual(page.LeanPRScanner.find('Outer.size'), null);
  page.VersoContentInternals.hovering(null);
})());

// 17. Every message the worker handles works end to end (no network in tests: lookups find nothing).
console.log("17. Testing the worker's message handlers...");
assert.strictEqual(workerListeners.length, 1, "the worker registers one message listener");
const workerSrc = fs.readFileSync(path.join(__dirname, '..', 'background/service_worker.js'), 'utf8');
const handlerBlock = workerSrc.slice(workerSrc.indexOf('const MESSAGE_HANDLERS = {'), workerSrc.indexOf('const MESSAGE_FALLBACKS'));
const handled = [...handlerBlock.matchAll(/^  ([A-Z_]+): /gm)].map(m => m[1]);
assert(handled.length >= 9, `found the handler table (${handled.join(', ')})`);
// Every action the page, popup or options page sends must have a handler (the content
// script answers GET_PAGE_INFO / SETTINGS_UPDATED itself).
const senders = ['content/content.js', 'popup/popup.js', 'options/options.js'].map(f => fs.readFileSync(path.join(__dirname, '..', f), 'utf8')).join('\n');
const sent = new Set([...senders.matchAll(/action:\s*["']([A-Z_]+)["']/g)].map(m => m[1]));
['GET_PAGE_INFO', 'SETTINGS_UPDATED'].forEach(a => sent.delete(a));
for (const a of sent) assert(handled.includes(a), `the worker handles ${a}`);
const sampleRequests = {
  LOOKUP_TOKEN: { token: 'foo_bar', subToken: 'foo_bar' },
  PROJECT_DECLARATIONS: { owner: 'o', repo: 'r', sha: 'abc', paths: ['A.lean'] },
  CONSTANT_SIGNATURE: { name: 'foo_bar' },
  INFER_PATTERN: { pattern: 'h', term: 'foo_bar x', name: 'h' },
  STRUCTURE_FIELD: { type: 'α ≃ β', index: 1, rest: [] },
  GET_SETTINGS: {},
  SET_SETTINGS: { settings: { hoverDelay: 300 } },
  CLEAR_CACHE: {},
  TEST_HELPER: { url: 'http://127.0.0.1:9', token: 'x' },
  EXACT_HOVER: { fileRef: null },
  HELPER_RUN: { owner: 'o', repo: 'r', paths: ['A.lean'] },
  FILE_VARIABLE: { name: 'hT', fileRef: null },
  FILE_SCOPE: { fileRef: null },
  FILE_INSTANCES: { fileRef: null },
  NOTATION_DOC: { name: '«term_+_»' },
  VERSO_REGIONS: { fileRef: null }
};
// Handlers run concurrently; the worker logs failures as "[Lean Lens] message handler failed: ACTION …".
const realWarn = console.warn;
const handlerFailures = [];
console.warn = (...a) => {
  const text = a.map(x => (x instanceof Error ? `${x.name}: ${x.message}` : String(x))).join(' ');
  if (/message handler failed/.test(text)) handlerFailures.push(text);
  else realWarn(...a);
};
const handlerRuns = handled.map(action => new Promise((resolve, reject) => {
  const timer = setTimeout(() => reject(new Error(`${action}: no response`)), 10000);
  let keptOpen;
  try {
    keptOpen = workerListeners[0](Object.assign({ action }, sampleRequests[action] || {}), EXTENSION_PAGE, (res) => { clearTimeout(timer); resolve(res); });
  } catch (err) {
    clearTimeout(timer);
    reject(new Error(`${action} threw: ${err.message}`));
    return;
  }
  if (keptOpen !== true) { clearTimeout(timer); reject(new Error(`${action} doesn't respond asynchronously`)); }
}));
asyncChecks.push(Promise.all(handlerRuns).then(() => {
  console.warn = realWarn;
  assert.deepStrictEqual(handlerFailures, [], `message handlers failed:\n${handlerFailures.join('\n')}`);
}, (err) => { console.warn = realWarn; throw err; }));
assert.strictEqual(workerListeners[0]({ action: 'NO_SUCH_ACTION' }, {}, () => {}), false, "unknown actions are ignored");
assert.deepStrictEqual(storageAccessLevels, ['TRUSTED_CONTEXTS'], 'content scripts cannot read the stored settings themselves');
// What a GitHub page may not do: change the settings, clear the cache, have the worker reach an
// address it names, or read the helper's token.
for (const action of ['SET_SETTINGS', 'CLEAR_CACHE', 'TEST_HELPER']) {
  for (const sender of [GITHUB_TAB, {}, { id: 'other-extension', url: 'chrome-extension://other-extension/x.html' }]) {
    let answer = null;
    const kept = workerListeners[0](Object.assign({ action }, sampleRequests[action]), sender, (res) => { answer = res; });
    assert(kept === false && answer && answer.success === false && /extension's own pages/.test(answer.error), `${action} is refused from ${sender.url || 'an unknown sender'}`);
  }
}
// How the infoview's panel was left is kept by the worker for the content script, which cannot
// reach the storage itself: three values, whatever else a page sends.
{
  const ask = (request) => new Promise((resolve) => workerListeners[0](Object.assign({ action: 'INFOVIEW_PANEL' }, request), GITHUB_TAB, (res) => resolve(JSON.parse(JSON.stringify(res)))));
  asyncChecks.push((async () => {
    assert.deepStrictEqual(await ask({}), { state: null }, 'nothing is kept at first');
    assert.deepStrictEqual(await ask({ state: 'open' }), { state: null }, 'what is no state is not kept');
    assert.deepStrictEqual(await ask({ state: { open: true, width: 500.4, hover: '300', helperToken: 'x' } }), { state: { open: true, width: 500, hover: null } });
    assert.deepStrictEqual(JSON.parse(JSON.stringify(fakeStorage.lean_lens_infoview_panel)), { open: true, width: 500, hover: null }, 'only the three values are stored');
    assert.deepStrictEqual(await ask({ state: { open: false, width: 440, hover: 250 } }), { state: { open: false, width: 440, hover: 250 } });
    assert.deepStrictEqual(await ask({}), { state: { open: false, width: 440, hover: 250 } }, 'and read again on the next page');
    delete fakeStorage.lean_lens_infoview_panel;
  })());
}
// The infoview panel's requests to the helper, made by the worker for it (Firefox does not let a
// frame in a tab of github.com reach this machine): only the panel's page may ask, and only for its own.
{
  // (Answers come from the worker's own realm: they are compared as plain copies.)
  const askAs = (url, request) => new Promise((resolve) => workerListeners[0](Object.assign({ action: 'HELPER_LIVE' }, request), { url }, (res) => resolve(JSON.parse(JSON.stringify(res)))));
  const panelUrl = 'chrome-extension://lean-lens-test/infoview/host.html#0123456789abcdef';
  const open = { path: '/v2/live/open', body: { repo: 'o/r', sha: 'a'.repeat(40), path: 'A.lean' } };
  asyncChecks.push((async () => {
    assert.deepStrictEqual(await askAs('https://github.com/o/r/pull/1/files', open), { state: 'error', error: 'Not asked by the infoview' }, 'a page\'s content script cannot use the panel\'s requests');
    assert.deepStrictEqual(await askAs(undefined, { path: '/v2/allow', body: { repo: 'o/r' } }), { state: 'error', error: 'Not asked by the infoview' }, 'nor can a sender without an address');
    assert.deepStrictEqual(await askAs('chrome-extension://lean-lens-test/infoview/host.html.evil', open), { state: 'error', error: 'Not asked by the infoview' }, 'nor a page whose address only starts like the panel\'s');
    assert.deepStrictEqual(await askAs(panelUrl, { path: '/clean', body: {} }), { state: 'error', error: 'Unknown request' }, 'the panel gets only its own requests made');
    assert.deepStrictEqual(await askAs(panelUrl, { path: '/v2/live/open' }), { state: 'error', error: 'Unknown request' }, 'a request without a body is refused');
    assert.deepStrictEqual(await askAs(panelUrl, open), { state: 'off' }, 'the panel\'s request goes to the helper (which is off here)');
  })());
}

// 18. Hovering a gap shows the term there with its type, as Lean's infoview does (`a b : Y`).
//     Expected outputs were checked against Lean's own hovers (lean-lsp) on the same code.
console.log("18. Testing gap hovers (terms and their types)...");
{
  const SIGS = {
    'mul_pos': '{α : Type u_1} [inst : MulZeroClass α] {a b : α} [inst_1 : Preorder α] [PosMulStrictMono α] (ha : 0 < a) (hb : 0 < b) : 0 < a * b',
    'abs_le': '{α : Type u_1} [inst : AddCommGroup α] [inst_1 : LinearOrder α] [IsOrderedAddMonoid α] {a b : α} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b',
    'Iff.mp': '{a b : Prop} (self : a ↔ b) : a → b',
    'Iff.mpr': '{a b : Prop} (self : a ↔ b) : b → a',
    'le_trans': '{α : Type u_1} [inst : Preorder α] {a b c : α} : a ≤ b → b ≤ c → a ≤ c',
    'LE.le.trans': '{α : Type u_1} [inst : Preorder α] {a b c : α} : a ≤ b → b ≤ c → a ≤ c',
    'Set.mem_Icc': '{α : Type u_1} [inst : Preorder α] {a b x : α} : x ∈ Set.Icc a b ↔ a ≤ x ∧ x ≤ b',
    'Nat.cast_le': '{α : Type u_1} [inst : AddMonoidWithOne α] [inst_1 : PartialOrder α] [AddLeftMono α] [ZeroLEOneClass α] [CharZero α] {m n : ℕ} : (↑m : α) ≤ ↑n ↔ m ≤ n',
    'Finset.sum_le_sum': '{ι : Type u_1} {N : Type u_5} [inst : AddCommMonoid N] [inst_1 : Preorder N] {f g : ι → N} {s : Finset ι} [AddLeftMono N] (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i',
    'Filter.Tendsto.mono_left': '{α : Type u_1} {β : Type u_2} {f : α → β} {x y : Filter α} {z : Filter β} (hx : Filter.Tendsto f x z) (h : y ≤ x) : Filter.Tendsto f y z',
    'ContinuousAt.tendsto': '{X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y] {f : X → Y} {x : X} (h : ContinuousAt f x) : Filter.Tendsto f (nhds x) (nhds (f x))'
  };
  const sigOf = async (n) => SIGS[n] || null;
  // `|` marks the hovered character in the last line of `code`.
  const gap = async (code, marker) => {
    const lines = code.split('\n');
    const line = lines[lines.length - 1];
    const at = line.indexOf(marker.replace('|', '')) + marker.indexOf('|');
    const j = bc.joinStatement(lines, lines.length - 1);
    const hit = bc.termAtOffset(j.text, j.lineStart + at);
    if (!hit) return null;
    const type = await bc.termTypeOf(hit.node, hit.src, code, sigOf, { parent: hit.parent, path: hit.path, expected: hit.expected });
    return type ? `${bc.termDisplay(hit.node, code)} : ${type}` : `${hit.text} : ?`;
  };
  const H = (binders, body) => `example ${binders} : True := by\n  ${body}`;
  const cases = [
    [H('(X Y : Type) (a : X → Y) (b : X)', 'have := a b'), 'a| b', 'a b : Y'],
    [H('(f : ℕ → ℕ → ℕ) (n : ℕ)', 'have := f n'), 'f| n', 'f n : ℕ → ℕ'],
    // Lean prints unassigned implicit arguments as metavariables.
    [H('(x : ℝ) (hx : 0 < x)', 'have := mul_pos hx'), 'mul_pos| hx', 'mul_pos hx : 0 < ?b → 0 < x * ?b'],
    [H('(x y : ℝ) (hx : 0 < x) (hy : 0 < y)', 'have := mul_pos hx hy'), 'mul_pos hx| hy', 'mul_pos hx hy : 0 < x * y'],
    [H('(a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c)', 'exact le_trans h1 h2'), 'le_trans| h1', 'le_trans h1 h2 : a ≤ c'],
    // Generalized field notation, on a local and on a constant.
    [H('(a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c)', 'exact h1.trans h2'), 'h1.trans| h2', 'h1.trans h2 : a ≤ c'],
    [H('(x : ℝ) (h : |x| ≤ 1)', 'have := abs_le.mp h'), 'abs_le.mp| h', 'abs_le.mp h : -1 ≤ x ∧ x ≤ 1'],
    [H('(x : ℝ) (h : |x| ≤ 1)', 'have := (abs_le.mp h).2'), 'h)|.2', '(abs_le.mp h).2 : x ≤ 1'],
    [H('(x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)', 'have := Set.mem_Icc.mp hx'), 'Set.mem_Icc.mp| hx', 'Set.mem_Icc.mp hx : 0 ≤ x ∧ x ≤ 1'],
    // An anonymous constructor fixes variables through its components.
    [H('(u : ℝ) (h1 : -1 ≤ u) (h2 : u ≤ 1)', 'exact (abs_le).mpr ⟨h1, h2⟩'), '(abs_le).mpr| ⟨', 'abs_le.mpr ⟨h1, h2⟩ : |u| ≤ 1'],
    // …and so does the use of a term: `(abs_le)` here is `|u| ≤ 1 ↔ …`, as Lean shows it.
    [H('(u : ℝ) (h1 : -1 ≤ u) (h2 : u ≤ 1)', 'exact (abs_le).mpr ⟨h1, h2⟩'), '|(abs_le)', 'abs_le : |u| ≤ 1 ↔ -1 ≤ u ∧ u ≤ 1'],
    [H('(m n : ℕ) (hmn : m ≤ n)', 'have := (Nat.cast_le (α := ℝ)).mpr hmn'), '(Nat.cast_le (α := ℝ)).mpr| hmn', '(Nat.cast_le (α := ℝ)).mpr hmn : ↑m ≤ ↑n'],
    [H('(s : Finset ℕ) (g k : ℕ → ℝ) (hg : ∀ i ∈ s, g i ≤ k i)', 'have := Finset.sum_le_sum hg'), 'Finset.sum_le_sum| hg', 'Finset.sum_le_sum hg : ∑ i ∈ s, g i ≤ ∑ i ∈ s, k i'],
    // Operators, binders, numerals (typed from their neighbours), `fun`, coercions.
    [H('(x : ℝ)', 'have : x + 1 = 2 * x ^ 2 := sorry'), 'x |+', 'x + 1 : ℝ'],
    [H('(x : ℝ)', 'have : x + 1 = 2 * x ^ 2 := sorry'), 'x ^ |2', '2 : ℕ'],
    [H('(x : ℝ)', 'have : x + 1 = 2 * x ^ 2 := sorry'), '= |2', '2 : ℝ'],
    [H('(n : ℕ) (g : ℕ → ℝ)', 'have : ∑ i ∈ Finset.range n, g i = 0 := sorry'), 'g i |=', '∑ i ∈ Finset.range n, g i = 0 : Prop'],
    [H('(n : ℕ) (g : ℕ → ℝ)', 'have : ∑ i ∈ Finset.range n, g i = 0 := sorry'), '|∑', '∑ i ∈ Finset.range n, g i : ℝ'],
    [H('(p : ℝ → Prop)', 'have : ∀ z : ℝ, p z := sorry'), '|∀', '∀ z : ℝ, p z : Prop'],
    [H('(s : Set ℝ)', 'have : ∀ x ∈ s, 0 ≤ x := sorry'), '0 |≤', '0 ≤ x : Prop'],
    [H('(n : ℕ)', 'have := fun (x : ℝ) => x + 1'), '|fun', 'fun (x : ℝ) => x + 1 : ℝ → ℝ'],
    [H('(n : ℕ)', 'have := ((n : ℝ) + 1)'), '((n : ℝ) |+', '↑n + 1 : ℝ'],
    [H('(f g : ℕ → ℕ)', 'have := f ∘ g'), 'f |∘', 'f ∘ g : ℕ → ℕ'],
    [H('(t : ℝ → ℝ) (s : Set ℝ)', "have := t ⁻¹' s"), "t |⁻¹'", "t ⁻¹' s : Set ℝ"],
    [H('(k : ℤ) (s : ℝ)', 'have := 2 * π * k * s'), '2 * π * k |*', '2 * π * k * s : ℝ'],
    [H('(hf : ∀ n, f n = n + 1)', 'rw [hf 3] at h'), 'hf| 3', 'hf 3 : f 3 = 3 + 1'],
    // `hs : A ⊆ B` applied to a membership proof.
    [H('(x : ℝ) (A B : Set ℝ) (hs : A ⊆ B) (hx : x ∈ A)', 'have := hs hx'), 'hs| hx', 'hs hx : x ∈ B'],
    // The declared type of `have h : T := term` fixes what the term leaves open.
    [H('(c e b : ℝ)', 'have ht : Filter.Tendsto (fun s : ℝ => c * Real.exp (e * s)) (nhdsWithin b (Set.Iio b)) (nhds (c * Real.exp (e * b))) :=\n    (ContinuousAt.tendsto (h := by fun_prop)).mono_left nhdsWithin_le_nhds'),
      '.mono_left| nhds', '(ContinuousAt.tendsto (h := by fun_prop)).mono_left nhdsWithin_le_nhds : Filter.Tendsto (fun s : ℝ => c * Real.exp (e * s)) (nhdsWithin b (Set.Iio b)) (nhds (c * Real.exp (e * b)))'],
    // Not terms: binder names, `intro` names, patterns, `linear_combination` syntax.
    [H('(n : ℕ)', 'intro x y'), 'x| y', null],
    [H('(n : ℕ)', 'obtain ⟨x, hx⟩ := foo n'), '⟨x,| hx', null],
    [H('(h : 2 ≤ 3)', 'linear_combination h + 2 * h'), 'h |+', null],
    ['theorem foo {s y : ℝ} (f g : ℕ → ℕ) : True := by', 'f| g', null],
    [H('(n : ℕ)', 'exact foo (f g : ℕ)'), 'f| g', 'f g : ?']
  ];
  for (const [code, marker, want] of cases) {
    asyncChecks.push(gap(code, marker).then(got => assert.strictEqual(got, want, `gap hover at ${marker}`)));
  }

  // A term broken across lines is read whole; a `by` block on the line before isn't continued.
  const joined = bc.joinStatement(['  exact foo a', '    (bar b) c', '  trivial'], 1);
  assert.strictEqual(joined.text.replace(/\s+/g, ' ').trim(), 'exact foo a (bar b) c', 'continuation lines join the statement');
  assert.strictEqual(bc.termAtOffset(joined.text, joined.lineStart + 11).text, 'foo a (bar b) c', 'the gap after `(bar b)` is the whole application');
  const calc = bc.joinStatement(['  calc a = b := by rw [h]', '    _ = c + d := by ring'], 1);
  assert(/by rw \[h\];/.test(calc.text), `a line ending a \`by\` block is closed before the next one: ${calc.text}`);
  assert.strictEqual(bc.termAtOffset(calc.text, calc.lineStart + 10).text, 'c + d', 'calc step after a `by` line');
  const nested = bc.joinStatement(['  have h : P := by', '    exact foo a b'], 1);
  assert.strictEqual(nested.lineStart, 0, 'a nested tactic block starts its own statement');

  // Constants are shown as Lean's hover shows them: `name.{u} binders : type`.
  assert.strictEqual(bc.leanSignature('mul_pos', SIGS.mul_pos),
    'mul_pos.{u_1} {α : Type u_1} [MulZeroClass α] {a b : α} [Preorder α] [PosMulStrictMono α] (ha : 0 < a) (hb : 0 < b) : 0 < a * b');
  assert.strictEqual(bc.leanSignature('Finset.sum_le_sum', SIGS['Finset.sum_le_sum']).slice(0, 52), 'Finset.sum_le_sum.{u_1, u_5} {ι : Type u_1} {N : Typ');
  assert.strictEqual(bc.leanSignature('Real.exp', 'ℝ → ℝ'), 'Real.exp : ℝ → ℝ');
  assert.strictEqual(bc.leanSignature('foo', ': True'), 'foo : True');
  assert.strictEqual(bc.leanSignature('Foo', '(α : Type*)'), 'Foo (α : Type*)', 'binders without a type (a structure)');
  const loogleHit = context.hitToResult({ name: 'abs_le', type: SIGS.abs_le, doc: 'd', module: 'Mathlib.Algebra.Order.AbsoluteValue' });
  assert(loogleHit.typeSignature.startsWith('abs_le.{u_1} {α : Type u_1} [AddCommGroup α]'), `Loogle hits print like Lean: ${loogleHit.typeSignature}`);
  // PR declarations too, keeping the bare `binders : type` for the term machinery.
  prScanner.reset();
  prScanner.scanDiffLines({ querySelectorAll: (sel) => (sel === '.diff-text-inner' ? [
    { textContent: 'theorem foo_le {x : ℝ} (hx : 0 ≤ x) : x ≤ x + 1 := by', classList: { contains: () => false }, getAttribute: () => null, closest: () => null }
  ] : []) }, 'A.lean');
  const fooLe = prScanner.declarations.get('foo_le');
  assert.strictEqual(fooLe.typeSignature, 'foo_le {x : ℝ} (hx : 0 ≤ x) : x ≤ x + 1', 'PR declaration printed like Lean');
  assert.strictEqual(fooLe.signature, '{x : ℝ} (hx : 0 ≤ x) : x ≤ x + 1');
  prScanner.reset();

  // Under a term, Lean's hover shows its notation's docstring: these names have it (on Loogle).
  const docOf = (t, o) => { const h = bc.termAtOffset(t, o); return h && bc.notationDocName(h); };
  assert.strictEqual(docOf('x + 1 = 2', 2), '«term_+_»');
  assert.strictEqual(docOf('x + 1 = 2', 6), '«term_=_»');
  assert.strictEqual(docOf('(x + 1) * 2', 0), 'Lean.Parser.Term.paren', 'on the parentheses: their docs');
  assert.strictEqual(docOf('(x + 1) * 2', 3), '«term_+_»', 'inside them: the operator');
  assert.strictEqual(docOf('(n : ℝ) + 1', 0), 'Lean.Parser.Term.typeAscription');
  assert.strictEqual(docOf('(abs_le.mp h).2', 13), 'Lean.Parser.Term.proj');
  assert.strictEqual(docOf('∀ x ∈ s, 0 ≤ x', 0), 'Lean.«term∀__,_»', 'binder predicates have their own notation');
  assert.strictEqual(docOf('∀ x, 0 ≤ x', 0), null, 'a plain `∀` has none');
  assert.strictEqual(docOf('∑ i ∈ s, f i', 0), 'BigOperators.bigsum');
  assert.strictEqual(docOf("t ⁻¹' s", 2), "Set.«term_⁻¹'_»");
  assert.strictEqual(docOf('f x y', 1), null, 'applications have no docstring');
  assert.strictEqual(docOf('¬p', 0), '«term¬_»');
  // Joined lines know where they start (to shade a term on each of its lines).
  const multi = bc.joinStatement(['  exact foo a', '    (bar b) c'], 1);
  assert.deepStrictEqual(JSON.parse(JSON.stringify([multi.from, multi.starts])), [0, [0, 14]], 'line starts in the joined text (one character joins lines)');

  // Docstrings: code spans are kept as code (`a * b` isn't emphasis), indented bullets are lists.
  const md = tooltipView.renderMarkdown('`a * b` computes the product of `a` and `b`.\n\nConventions for notations in identifiers:\n\n * The recommended spelling of `*` in identifiers is `mul`.');
  assert(md.includes('<code class="verso-inline-code">a * b</code>') && !md.includes('<em>'), `inline code isn't emphasis: ${md}`);
  assert(md.includes('<ul><li>The recommended spelling of <code class="verso-inline-code">*</code>'), `indented bullets are a list: ${md}`);
  const fenced = tooltipView.renderMarkdown('```lean\nexample : a < b := h\n```');
  assert(fenced.includes('a &lt; b') && !fenced.includes('&amp;lt;'), `code blocks are escaped once: ${fenced}`);
}
console.log("   ✓ Gap hovers verified.\n");

// 19. Section variables: a declaration's signature includes the `variable`s it takes, as Lean
//     decides (PR 45935: `gelfandRadiusNorm (x : L)` is `gelfandRadiusNorm K L x`). Expected
//     signatures are Lean's own hovers on the same code (lean-lsp).
console.log("19. Testing section variables in declaration signatures...");
{
  const src = [
    'variable (K L M : Type*) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]',
    '  [Algebra L M] [IsScalarTower K L M] {F : Type*} [FunLike F L M] [AlgHomClass F K L M]',
    '',
    'section',
    '',
    'variable [FiniteDimensional K L]',
    '',
    'open Classical in',
    '/-- A probe. -/',
    'noncomputable def gNorm (x : L) : ℝ := if algebraMap K L 1 = x then 1 else 0',
    '',
    'variable {K L} in',
    'theorem gNorm_eq_zero {x : L} (hx : algebraMap K L 1 ≠ x) : gNorm K L x = 0 := by',
    '  simp [gNorm, hx]',
    '',
    'variable {M K L} in',
    'omit [Algebra L M] [IsScalarTower K L M] in',
    'theorem gNorm_map (f : F) (x : L) : gNorm K L x = gNorm K L x := rfl',
    '',
    'theorem gNorm_self (x : K) : gNorm K K x = gNorm K K x := rfl',
    '',
    'end',
    '',
    'theorem outside (x : L) : x = x := by',
    '  have := gNorm K L x',
    '  rfl',
    '',
    'include K in',
    'theorem included (x : L) : x = x := rfl',
    '',
    'alias outside_def := outside',
    'theorem after_alias (x : M) : x = x := rfl'
  ].join('\n');
  const sigs = new Map(prScanner.scanSource(src, 'Probe.lean').map(d => [d.name, d.typeSignature]));
  // Lean's hovers: theorems take the variables their statement mentions, the ones those
  // depend on, and every instance argument whose variables are all included…
  assert.strictEqual(sigs.get('gNorm_eq_zero'), 'gNorm_eq_zero.{u_1, u_2} {K : Type u_1} {L : Type u_2} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {x : L} (hx : algebraMap K L 1 ≠ x) : gNorm K L x = 0');
  // …with universes named when the `variable` command is elaborated (`F` is `u_4` without `M`).
  assert.strictEqual(sigs.get('gNorm_map'), 'gNorm_map.{u_1, u_2, u_4} {K : Type u_1} {L : Type u_2} [Field K] [Field L] [Algebra K L] {F : Type u_4} [FiniteDimensional K L] (f : F) (x : L) : gNorm K L x = gNorm K L x');
  assert.strictEqual(sigs.get('gNorm_self'), 'gNorm_self.{u_1} (K : Type u_1) [Field K] (x : K) : gNorm K K x = gNorm K K x');
  // A definition also takes the variables its body mentions (`K` here).
  assert(sigs.get('gNorm').startsWith('gNorm.{u_1, u_2} (K : Type u_1) (L : Type u_2) [Field K] [Field L] [Algebra K L]'), sigs.get('gNorm'));
  // A theorem doesn't take variables only its proof mentions; the section's variable is gone after `end`.
  assert.strictEqual(sigs.get('outside'), 'outside.{u_2} (L : Type u_2) [Field L] (x : L) : x = x');
  assert.strictEqual(sigs.get('included'), 'included.{u_1, u_2} (K : Type u_1) (L : Type u_2) [Field K] [Field L] [Algebra K L] (x : L) : x = x', '`include K in`');
  assert.strictEqual(sigs.get('outside_def'), 'alias outside_def := outside', 'an alias is one line');
  assert.strictEqual(sigs.get('after_alias'), 'after_alias.{u_3} (M : Type u_3) [Field M] (x : M) : x = x', 'the line after an alias is read');
  // Diff rows give the same; a fetched full file upgrades a page entry (hunks may hide `variable`s).
  prScanner.reset();
  const rowsOf = (lines) => lines.map(l => ({ textContent: l, classList: { contains: () => false }, getAttribute: () => null, closest: () => null }));
  prScanner.scanDiffLines({ querySelectorAll: (sel) => (sel === '.diff-text-inner' ? rowsOf(['noncomputable def gNorm (x : L) : ℝ := if algebraMap K L 1 = x then 1 else 0']) : []) }, 'Probe.lean');
  const pageDecl = prScanner.declarations.get('gNorm');
  assert.strictEqual(pageDecl.typeSignature, 'gNorm (x : L) : ℝ', 'without the `variable` line, the page only knows the written binders');
  prScanner.addDeclarations(prScanner.scanSource(src, 'Probe.lean'));
  assert.strictEqual(prScanner.declarations.get('gNorm'), pageDecl, 'the page entry is kept (it can jump to the line)');
  assert(pageDecl.signature.startsWith('(K : Type u_1) (L : Type u_2) [Field K]'), `…with the full file's signature: ${pageDecl.signature}`);
  prScanner.reset();
  // Gap hovers apply arguments to the full signature: `gelfandRadiusNorm K L x : ℝ`.
  asyncChecks.push(bc.termTypeOf(bc.parseTerm('gNorm K L x'), 'gNorm K L x', 'example (K L : Type*) (x : L) : True := by\n  trivial',
    async (n) => (n === 'gNorm' ? '(K : Type u_1) (L : Type u_2) [Field K] [Field L] [Algebra K L] (x : L) : ℝ' : null)).then(t => assert.strictEqual(t, 'ℝ', 'all three arguments')));
  // A norm is a bundled function: `gelfandRadiusNormAux K L x : ℝ` for `gelfandRadiusNormAux K L : AlgebraNorm K L`.
  asyncChecks.push(bc.termTypeOf(bc.parseTerm('gAux K L x'), 'gAux K L x', 'example (K L : Type*) (x : L) : True := by\n  trivial',
    async (n) => (n === 'gAux' ? '(K : Type u_1) (L : Type u_2) [NormedField K] [Field L] [Algebra K L] : AlgebraNorm K L' : null)).then(t => assert.strictEqual(t, 'ℝ', 'applying an AlgebraNorm')));
}
console.log("   ✓ Section variables verified.\n");

// 20. PR 45819 (semilinear PiTensorProduct): shadowed variables, out-param instances, universes,
//     semilinear notation, binders printed as Lean prints them. Expected outputs are Lean's own
//     hovers (lean-lsp) on a probe with the same `variable` layout.
console.log("20. Testing semilinear maps, universes and Lean's binder printing (PR 45819)...");
{
  const src = [
    'open Function PiTensorProduct TensorProduct',
    'namespace LeanLensProbe',
    'section Semiring',
    'variable {ι ι₂ ι₃ : Type*}',
    'variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : R →+* S}',
    'variable {R₁ R₂ : Type*}',
    'variable {s : ι → Type*} [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)]',
    'variable {M : Type*} [AddCommMonoid M] [Module R M]',
    'variable {E : Type*} [AddCommMonoid E] [Module S E]',
    'variable {F : Type*} [AddCommMonoid F]',
    'variable (R) (s)',
    'variable {s}',
    'def tp (f : Π i, s i) : ⨂[R] i, s i := tprod R f',
    'variable {R}',
    'theorem upd [DecidableEq ι] (f : Π i, s i) (i : ι) (m : s i) : update f i m = update f i m := rfl',
    'theorem ri_symm (e : ι ≃ ι₂) (x : ⨂[R] i : ι₂, s (e.symm i)) :',
    '    (reindex R s e).symm x = (reindex R s e).symm x := rfl',
    'section map',
    'variable {R₃ : Type*} [CommSemiring R₂] [CommSemiring R₃]',
    '  {σ₁₂ : R →+* R₂} {σ₂₃ : R₂ →+* R₃} {σ₁₃ : R →+* R₃} [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]',
    '  {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]',
    '  {s t t\' : ι → Type*} {N₃ : Type*}',
    '  [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)]',
    '  [∀ i, AddCommMonoid (t i)] [∀ i, Module R₂ (t i)]',
    '  [∀ i, AddCommMonoid (t\' i)] [∀ i, Module R₃ (t\' i)]',
    '  [AddCommMonoid N₃] [Module R₃ N₃]',
    '  (g : Π i, t i →ₛₗ[σ₂₃] t\' i) (f : Π i, s i →ₛₗ[σ₁₂] t i)',
    'def mp : (Π i, s i) → (Π i, t i) := fun x i ↦ f i (x i)',
    'theorem mp_apply (x : Π i, s i) (i : ι) : mp f x i = f i (x i) := rfl',
    'theorem comp_apply\' (i : ι) (x : s i) : (g i ∘ₛₗ f i) x = g i (f i x) := rfl',
    'def eqv (e : Π i, s i ≃ₛₗ[σ₁₂] t i) : (Π i, s i) → (Π i, t i) := fun x i ↦ e i (x i)',
    'theorem upd2 [DecidableEq ι] (i : ι) (u : s i →ₛₗ[σ₁₂] t i) : update f i u = update f i u := rfl',
    'variable (R s t) in',
    'def mpm : (Π i, s i →ₛₗ[σ₁₂] t i) → (Π i, s i) → (Π i, t i) := fun f x i ↦ f i (x i)',
    'end map',
    'variable (R s) in',
    'def ri (e : ι ≃ ι₂) : (⨂[R] i : ι, s i) ≃ₗ[R] ⨂[R] i : ι₂, s (e.symm i) := reindex R s e',
    'variable {t : ι → Type*} [∀ i, AddCommMonoid (t i)] [∀ i, Module S (t i)]',
    'def bb : ℕ → ℕ := fun t ↦ t + 1',
    'def eq0 : ℕ ≃ ℕ where',
    '  toFun n := n',
    '  invFun t := t',
    '  left_inv t := rfl',
    '  right_inv t := rfl',
    'theorem tt (f : Π i, t i) : f = f := rfl',
    'end Semiring',
    'end LeanLensProbe'
  ].join('\n');
  const sigs = new Map(prScanner.scanSource(src, 'Probe.lean').map(d => [d.name.replace(/^LeanLensProbe\./, ''), d.typeSignature]));
  const I = (x, R = 'R') => `[(i : ι) → AddCommMonoid (${x} i)] [(i : ι) → Module ${R} (${x} i)]`;
  const LEAN = {
    // The redeclared `s` shadows the first: Lean still names the first's universe (`u_8`),
    // and the first's instances don't come along.
    tp: `LeanLensProbe.tp.{u_1, u_4, u_8} {ι : Type u_1} (R : Type u_4) [CommSemiring R] {s : ι → Type u_8} ${I('s')} (f : (i : ι) → s i) : ⨂[R] (i : ι), s i`,
    upd: 'LeanLensProbe.upd.{u_1, u_8} {ι : Type u_1} {s : ι → Type u_8} [(i : ι) → AddCommMonoid (s i)] [DecidableEq ι] (f : (i : ι) → s i) (i : ι) (m : s i) : update f i m = update f i m',
    ri_symm: `LeanLensProbe.ri_symm.{u_1, u_2, u_4, u_8} {ι : Type u_1} {ι₂ : Type u_2} {R : Type u_4} [CommSemiring R] {s : ι → Type u_8} ${I('s')} (e : ι ≃ ι₂) (x : ⨂[R] (i : ι₂), s (e.symm i)) : (reindex R s e).symm x = (reindex R s e).symm x`,
    mp: `LeanLensProbe.mp.{u_1, u_4, u_7, u_13, u_14} {ι : Type u_1} {R : Type u_4} [CommSemiring R] {R₂ : Type u_7} [CommSemiring R₂] {σ₁₂ : R →+* R₂} {s : ι → Type u_13} {t : ι → Type u_14} ${I('s')} ${I('t', 'R₂')} (f : (i : ι) → s i →ₛₗ[σ₁₂] t i) : ((i : ι) → s i) → (i : ι) → t i`,
    // A bundled map applied through the coercion prints `(f i) (x i)`.
    mp_apply: `LeanLensProbe.mp_apply.{u_1, u_4, u_7, u_13, u_14} {ι : Type u_1} {R : Type u_4} [CommSemiring R] {R₂ : Type u_7} [CommSemiring R₂] {σ₁₂ : R →+* R₂} {s : ι → Type u_13} {t : ι → Type u_14} ${I('s')} ${I('t', 'R₂')} (f : (i : ι) → s i →ₛₗ[σ₁₂] t i) (x : (i : ι) → s i) (i : ι) : mp f x i = (f i) (x i)`,
    // `∘ₛₗ` needs `RingHomCompTriple σ₁₂ σ₂₃ ?σ₁₃`: instance search takes `σ₁₃` and the instance.
    "comp_apply'": `LeanLensProbe.comp_apply'.{u_1, u_4, u_7, u_12, u_13, u_14, u_15} {ι : Type u_1} {R : Type u_4} [CommSemiring R] {R₂ : Type u_7} {R₃ : Type u_12} [CommSemiring R₂] [CommSemiring R₃] {σ₁₂ : R →+* R₂} {σ₂₃ : R₂ →+* R₃} {σ₁₃ : R →+* R₃} [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] {s : ι → Type u_13} {t : ι → Type u_14} {t' : ι → Type u_15} ${I('s')} ${I('t', 'R₂')} ${I("t'", 'R₃')} (g : (i : ι) → t i →ₛₗ[σ₂₃] t' i) (f : (i : ι) → s i →ₛₗ[σ₁₂] t i) (i : ι) (x : s i) : (g i ∘ₛₗ f i) x = (g i) ((f i) x)`,
    // `≃ₛₗ[σ₁₂]` needs `RingHomInvPair σ₁₂ ?σ₂₁`.
    eqv: `LeanLensProbe.eqv.{u_1, u_4, u_7, u_13, u_14} {ι : Type u_1} {R : Type u_4} [CommSemiring R] {R₂ : Type u_7} [CommSemiring R₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] {s : ι → Type u_13} {t : ι → Type u_14} ${I('s')} ${I('t', 'R₂')} (e : (i : ι) → s i ≃ₛₗ[σ₁₂] t i) : ((i : ι) → s i) → (i : ι) → t i`,
    upd2: `LeanLensProbe.upd2.{u_1, u_4, u_7, u_13, u_14} {ι : Type u_1} {R : Type u_4} [CommSemiring R] {R₂ : Type u_7} [CommSemiring R₂] {σ₁₂ : R →+* R₂} {s : ι → Type u_13} {t : ι → Type u_14} ${I('s')} ${I('t', 'R₂')} (f : (i : ι) → s i →ₛₗ[σ₁₂] t i) [DecidableEq ι] (i : ι) (u : s i →ₛₗ[σ₁₂] t i) : update f i u = update f i u`,
    mpm: `LeanLensProbe.mpm.{u_1, u_4, u_7, u_13, u_14} {ι : Type u_1} (R : Type u_4) [CommSemiring R] {R₂ : Type u_7} [CommSemiring R₂] {σ₁₂ : R →+* R₂} (s : ι → Type u_13) (t : ι → Type u_14) ${I('s')} ${I('t', 'R₂')} : ((i : ι) → s i →ₛₗ[σ₁₂] t i) → ((i : ι) → s i) → (i : ι) → t i`,
    ri: `LeanLensProbe.ri.{u_1, u_2, u_4, u_8} {ι : Type u_1} {ι₂ : Type u_2} (R : Type u_4) [CommSemiring R] (s : ι → Type u_8) ${I('s')} (e : ι ≃ ι₂) : (⨂[R] (i : ι), s i) ≃ₗ[R] ⨂[R] (i : ι₂), s (e.symm i)`,
    // Names bound in a body (`fun t ↦`, `invFun t :=`) aren't the section variable `t`.
    bb: 'LeanLensProbe.bb : ℕ → ℕ',
    eq0: 'LeanLensProbe.eq0 : ℕ ≃ ℕ',
    tt: 'LeanLensProbe.tt.{u_1, u_12} {ι : Type u_1} {t : ι → Type u_12} [(i : ι) → AddCommMonoid (t i)] (f : (i : ι) → t i) : f = f'
  };
  for (const [name, want] of Object.entries(LEAN)) assert.strictEqual(sigs.get(name), want, `Lean's hover of ${name}`);
  // Lean's universe names for the variables at a line (`s : ι → Type u_8`), shadowed ones included.
  const at = (line, name) => prScanner.variablesAt(src, line).filter(v => v.name === name).pop();
  assert.strictEqual(at(7, 's').type, 'ι → Type u_8');
  assert.strictEqual(at(30, 's').type, 'ι → Type u_13', 'the redeclared `s` in section map');
  assert.strictEqual(at(30, 'R₃').type, 'Type u_12');

  // A dotted declaration's last segment doesn't take the key of a declaration with that name.
  prScanner.reset();
  const row = (t, n) => ({ textContent: t, classList: { contains: () => false }, getAttribute: () => null, closest: (sel) => (sel === '[data-line-number]' ? { getAttribute: () => String(n) } : null) });
  prScanner.scanDiffLines({ querySelectorAll: (sel) => (sel === '.diff-text-inner' ? [row('theorem lift.tprod (f : Π i, s i) : lift φ (tprod R f) = φ f := rfl', 445)] : []) }, 'Basic.lean');
  prScanner.addDeclarations([{ name: 'PiTensorProduct.tprod', declaredAs: 'tprod', shortName: 'tprod', kind: 'def', typeSignature: 'PiTensorProduct.tprod : X', signature: ': X', filePath: 'Basic.lean', source: 'project' }]);
  assert.strictEqual(prScanner.declarations.get('tprod').name, 'PiTensorProduct.tprod', '`tprod` is the def, not `lift.tprod`');
  prScanner.reset();

  // Binder misreadings: `ext` alone on a line, the lemma `MultilinearMap.ext`, names inside a
  // `fun` binder's type, a parenthesised term inside a hypothesis' type.
  assert.strictEqual(bc.findUntypedBinder('simp', 'theorem foo : x = y := by\n  ext\n  simp [bar]'), null);
  assert.strictEqual(bc.findUntypedBinder('reindex_tprod', 'theorem foo : x = y :=\n  MultilinearMap.ext <| reindex_tprod e'), null);
  const funTyped = 'def foo : X :=\n  liftAddHom (fun p : R × Π i, s i ↦ σ p.1 • φ p.2)';
  assert.strictEqual(bc.findUntypedBinder('R', funTyped), null);
  assert.strictEqual(bc.findUntypedBinder('s', funTyped), null);
  assert(bc.findUntypedBinder('p', funTyped), 'the `fun` binder itself');
  assert.strictEqual(bc.findUntypedBinder('tprod', 'theorem ext {φ₁ φ₂ : M}\n    (H : φ₁.compMultilinearMap (tprod R) = φ₂.compMultilinearMap (tprod R)) : φ₁ = φ₂ := by'), null);
  assert(bc.findUntypedBinder('i', 'def foo (f : X) : ⨂[R] i, s i := tprod R f'), '`⨂[R] i,` binds `i`');
  // Names a body uses free (a definition takes the section variables among them).
  const free = (t) => [...bc.freeNamesInText(t)];
  assert(!free('fun t ↦ t + 1').includes('t'));
  assert(!free('  invFun t := t\n  right_inv t := rfl').includes('t'));
  assert(!free('(subsingletonEquiv (s := fun _ ↦ M) i₀).symm x').includes('s'));
  assert(free('fun x i ↦ f i (x i)').includes('f') && !free('e.symm i').includes('symm'));

  // Binder types from their use: `i` in `∀ i, AddCommMonoid (s i)` is `i : ι`.
  const varText = 'variable {s : ι → Type*} [∀ i, AddCommMonoid (s i)]';
  const iInfo = bc.localVariableInfo('i', varText);
  assert(iInfo && iInfo.inferNeeded && iInfo.inferNeeded.use, 'an untyped `∀` binder waits on its use');
  asyncChecks.push(bc.inferPending(iInfo.inferNeeded, varText, null, async (n) => (n === 's' ? 'ι → Type u_8' : null))
    .then(r => assert.strictEqual(r.typeSignature, 'i : ι')));
  const fUse = 'theorem foo (x : Π i, s i) : tprod R fun i ↦ f i (x i) = 0 := by';
  asyncChecks.push(bc.inferPending(bc.localVariableInfo('i', fUse).inferNeeded, fUse, null,
    async (n) => ({ f: 'Π i, s i →ₛₗ[σ₁₂] t i', s: 'ι → Type u_13' })[n] || null).then(r => assert.strictEqual(r.typeSignature, 'i : ι', '`f i` with `f : Π i, …`')));
  const eUse = 'theorem foo (e : ι ≃ ι₂) : tprod R fun i ↦ f (e.symm i) = 0 := by';
  asyncChecks.push(bc.inferPending(bc.localVariableInfo('i', eUse).inferNeeded, eUse, null, async () => null)
    .then(r => assert.strictEqual(r.typeSignature, 'i : ι₂', '`e.symm i` with `e : ι ≃ ι₂`')));

  // `:= .ofLinearMap …`: the declared type's namespace.
  const before = 'noncomputable def congr (f : Π i, s i ≃ₛₗ[σ₁₂] t i) :\n    (⨂[R] i, s i) ≃ₛₗ[σ₁₂] ⨂[R₂] i, t i :=\n  ';
  assert.strictEqual(bc.typeHead(bc.declaredTypeBefore(before), null), 'LinearEquiv');
  // A structure field's name and arguments aren't a term.
  const fieldLine = bc.joinStatement(['def lift : A ≃ₗ[S] B where', '  left_inv φ := by', '    simp'], 1);
  assert.strictEqual(bc.termAtOffset(fieldLine.text, fieldLine.lineStart + 10), null, '`left_inv φ :=`');

  // Gap hovers with Mathlib's signatures (universe parameters solved like other variables).
  const SIGS = {
    CommSemiring: '(R : Type u) : Type u',
    DecidableEq: '(α : Sort u) : Sort (max 1 u)',
    Module: '(R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] : Type (max u v)',
    AddCommMonoid: '(M : Type u) : Type u',
    PiTensorProduct: '{ι : Type u_1} (R : Type u_2) [CommSemiring R] (s : ι → Type u_3) [(i : ι) → AddCommMonoid (s i)] [(i : ι) → Module R (s i)] : Type (max (max u_1 u_2) u_3)',
    'Function.update': '{α : Sort u} {β : α → Sort v} [DecidableEq α] (f : (a : α) → β a) (a\' : α) (v : β a\') (a : α) : β a',
    'PiTensorProduct.tprod': '{ι : Type u_1} (R : Type u_2) [CommSemiring R] {s : ι → Type u_3} [(i : ι) → AddCommMonoid (s i)] [(i : ι) → Module R (s i)] : MultilinearMap R s (⨂[R] (i : ι), s i)',
    'LinearEquiv.symm': '{R : Type u_1} {S : Type u_6} {M : Type u_8} {M₂ : Type u_10} [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid M₂] {module_M : Module R M} {module_S_M₂ : Module S M₂} {σ : R →+* S} {σ\' : S →+* R} {re₁ : RingHomInvPair σ σ\'} {re₂ : RingHomInvPair σ\' σ} (e : M ≃ₛₗ[σ] M₂) : M₂ ≃ₛₗ[σ\'] M',
    map: '{ι : Type u_1} {R : Type u_4} [CommSemiring R] {R₂ : Type u_7} [CommSemiring R₂] {σ₁₂ : R →+* R₂} {s : ι → Type u_13} {t : ι → Type u_14} [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)] [∀ i, AddCommMonoid (t i)] [∀ i, Module R₂ (t i)] (f : Π i, s i →ₛₗ[σ₁₂] t i) : (⨂[R] i, s i) →ₛₗ[σ₁₂] ⨂[R₂] i, t i',
    reindex: '{ι : Type u_1} {ι₂ : Type u_2} (R : Type u_4) [CommSemiring R] (s : ι → Type u_8) [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)] (e : ι ≃ ι₂) : (⨂[R] i : ι, s i) ≃ₗ[R] ⨂[R] i : ι₂, s (e.symm i)'
  };
  SIGS.update = SIGS['Function.update']; // `open Function`
  SIGS.tprod = SIGS['PiTensorProduct.tprod'];
  const VARS = { 'ι': 'Type u_1', 'ι₂': 'Type u_2', R: 'Type u_4', 'R₂': 'Type u_7', s: 'ι → Type u_8', M: 'Type u_9', 'σ₁₂': 'R →+* R₂', t: 'ι → Type u_14',
    f: 'Π i, s i →ₛₗ[σ₁₂] t i', e: 'ι ≃ ι₂' };
  const gap2 = async (code, marker, vars = VARS) => {
    const lines = code.split('\n');
    const line = lines[lines.length - 1];
    const off = line.indexOf(marker.replace('|', '')) + marker.indexOf('|');
    const j = bc.joinStatement(lines, lines.length - 1);
    const hit = bc.termAtOffset(j.text, j.lineStart + off);
    if (!hit) return null;
    const coerced = new Map(), binders = new Map();
    const type = await bc.termTypeOf(hit.node, hit.src, code, async (n) => SIGS[n] || null,
      { parent: hit.parent, path: hit.path, expected: hit.expected, variableOf: async (n) => vars[n] || null, coerced, binders });
    return type ? `${bc.termDisplay(hit.node, code, coerced, binders)} : ${type}` : null;
  };
  const T = (body) => `theorem probe : True := by\n  have := ${body}`;
  const gapCases = [
    // Lean: `CommSemiring R : Type u_4`, `DecidableEq ι : Type u_1`, `Module R M : Type (max u_4 u_9)`.
    ['variable {R S : Type*} [CommSemiring R] [CommSemiring S]', 'CommSemiring| R', 'CommSemiring R : Type u_4'],
    [T('DecidableEq ι'), 'DecidableEq| ι', 'DecidableEq ι : Type u_1'],
    [T('Module R M'), 'Module| R', 'Module R M : Type (max u_4 u_9)'],
    // Lean keeps the shape of a constant's level: `Type (max (max u_1 u_4) u_8)`.
    [T('PiTensorProduct R s'), 'PiTensorProduct| R', 'PiTensorProduct R s : Type (max (max u_1 u_4) u_8)'],
    // A pi type into types is a type: `Type (max u_1 u_8)`, printed `(i : ι) → …`.
    ['variable {s : ι → Type*} [∀ i, AddCommMonoid (s i)]', '|∀ i', '(i : ι) → AddCommMonoid (s i) : Type (max u_1 u_8)'],
    [T('update x i m'), 'update| x', 'update x i m : (a : ι) → s a', Object.assign({}, VARS, { x: 'Π i, s i', i: 'ι', m: 's i' })],
    // `?β a` against `s a →ₛₗ[σ₁₂] t a` (a higher-order pattern).
    [T('update f i u'), 'update| f', 'update f i u : (a : ι) → s a →ₛₗ[σ₁₂] t a', Object.assign({}, VARS, { i: 'ι', u: 's i →ₛₗ[σ₁₂] t i' })],
    // Semilinear notation unifies (`σ₁₂ : R →+* R₂` fixes `R`, `R₂`); `⨂` binders get their types.
    [T('map f'), 'map| f', 'map f : (⨂[R] (i : ι), s i) →ₛₗ[σ₁₂] ⨂[R₂] (i : ι), t i'],
    // `≃ₗ[R]` is `≃ₛₗ[RingHom.id R]`, whose inverse pair is the identity again.
    [T('(reindex R s e).symm'), 's e)|.symm', '(reindex R s e).symm : (⨂[R] (i : ι₂), s (e.symm i)) ≃ₗ[R] ⨂[R] (i : ι), s i'],
    // A bundled map applied to a point: `(tprod R) x`, typed from the point.
    [T('tprod R x'), 'tprod| R', '(tprod R) x : ⨂[R] (i : ι), s i', Object.assign({}, VARS, { x: 'Π i, s i' })]
  ];
  for (const [code, marker, want, vars] of gapCases) {
    asyncChecks.push(gap2(code, marker, vars).then(got => assert.strictEqual(got, want, `gap hover at ${marker}`)));
  }
  // Out-params found by instance search, from the instances in scope.
  const symm = bc.residualSignature(SIGS['LinearEquiv.symm'], [], {}, '', { receiver: { term: '(e i)', type: 's i ≃ₛₗ[σ₁₂] t i', binders: [] },
    instances: ['RingHomInvPair σ₁₂ σ₂₁', 'RingHomInvPair σ₂₁ σ₁₂'] });
  assert.strictEqual(bc.displayType(symm, ''), 't i ≃ₛₗ[σ₂₁] s i', '`(e i).symm` finds `σ₂₁` from `[RingHomInvPair σ₁₂ σ₂₁]`');
  // Levels as Lean prints them.
  const sort = (t) => bc.displayType(t, '');
  assert.strictEqual(sort('Sort (max 1 (u_1 + 1))'), 'Type u_1');
  assert.strictEqual(sort('Type (max u_4 (max u_1 u_8))'), 'Type (max u_4 u_1 u_8)', 'right-nested `max` prints flat');
  assert.strictEqual(sort('Type (max (max u_1 u_4) u_8)'), 'Type (max (max u_1 u_4) u_8)', 'left-nested stays');
  assert.strictEqual(sort('Sort 0'), 'Prop');
}
console.log("   ✓ PR 45819 cases verified.\n");

// 21. seewoo5/DifferentProofs (closed PRs): Verso blueprint chapters, structure fields, unused
//     instances, and words that are also Object's properties. Expected signatures are Lean's
//     hovers on the project's own files (lean-lsp).
console.log("21. Testing cases from sweeping DifferentProofs PRs...");
{
  const PR = context.LeanPRScanner, bc = context.VersoBinderContext;
  // A Verso document is prose from `#doc` on, except its ```lean blocks.
  const chapter = ['import VersoManual', 'open Verso.Genre Manual', '', '#doc (Manual) "Tiling a Rectangle" =>', '',
    'theorem of Wagon: a tiling by rectangles with an integer side', '```lean', 'example : 1 = 1 := rfl', '```',
    ':::theorem "thm:x" (lean := "IntegerRectangleTheorem, IntegerRectangle.intWidth_of_forall")', ':::'].join('\n');
  assert.deepStrictEqual(JSON.parse(JSON.stringify(PR.versoRegions(chapter))), { docLine: 4, fences: [[7, 9]] });
  assert.deepStrictEqual(JSON.parse(JSON.stringify(PR.versoRegions('theorem foo : True := trivial'))), { docLine: 0, fences: [] });
  assert.strictEqual(PR.scanSource(chapter, 'Chapter.lean').length, 0, 'nothing is declared in prose');

  // Structure fields are projections: `S.f {params} (self : S params) : T`. The section
  // variables a structure doesn't use (`[Fintype ι]`) are left out, as by a `def`.
  const links = [
    'namespace IntegerRectangle', '', 'structure Rectangle where', '  /-- Left edge. -/', '  x₀ : ℝ', '  /-- Right edge. -/', '  x₁ : ℝ', '',
    'variable {ι : Type} [Fintype ι] {R : Rectangle} {T : ι → Rectangle}', '',
    'def Blocked (T : ι → Rectangle) (c y : ℝ) : Prop :=', '  ∃ i, (T i).x₀ < c ∧ c < (T i).x₁', '',
    'structure Link (R : Rectangle) (T : ι → Rectangle) where', '  /-- The abscissa of the link. -/', '  c : ℝ', '  lo : ℝ', '  hi : ℝ',
    '  lo_lt_hi : lo < hi', '  free : ∀ y, lo < y → y < hi → ¬ Blocked T c y', '',
    'noncomputable def area (T : ι → Rectangle) : ℝ := ∑ i, ((T i).x₁ - (T i).x₀)', '',
    'variable [Nonempty ι]', '', 'def some (T : ι → Rectangle) : Rectangle := T (Classical.arbitrary ι)',
    'def someEdge (T : ι → Rectangle) : ℝ := (some T).x₀', '', 'end IntegerRectangle'].join('\n');
  const sig = (name) => { const d = PR.scanSource(links, 'Defs.lean').find(x => x.name === name); return d && d.typeSignature; };
  assert.strictEqual(sig('IntegerRectangle.Rectangle'), 'IntegerRectangle.Rectangle : Type');
  assert.strictEqual(sig('IntegerRectangle.Rectangle.x₀'), 'IntegerRectangle.Rectangle.x₀ (self : Rectangle) : ℝ');
  assert.strictEqual(PR.scanSource(links, 'Defs.lean').find(x => x.name === 'IntegerRectangle.Rectangle.x₀').docstring, 'Left edge.');
  assert.strictEqual(sig('IntegerRectangle.Blocked'), 'IntegerRectangle.Blocked {ι : Type} (T : ι → Rectangle) (c y : ℝ) : Prop', 'no unused `[Fintype ι]`');
  assert.strictEqual(sig('IntegerRectangle.Link'), 'IntegerRectangle.Link {ι : Type} (R : Rectangle) (T : ι → Rectangle) : Type', "the structure's own `R`, `T` shadow the variables");
  assert.strictEqual(sig('IntegerRectangle.Link.c'), 'IntegerRectangle.Link.c {ι : Type} {R : Rectangle} {T : ι → Rectangle} (self : Link R T) : ℝ');
  assert.strictEqual(sig('IntegerRectangle.Link.lo_lt_hi'), 'IntegerRectangle.Link.lo_lt_hi {ι : Type} {R : Rectangle} {T : ι → Rectangle} (self : Link R T) : self.lo < self.hi');
  assert.strictEqual(sig('IntegerRectangle.Link.free'),
    'IntegerRectangle.Link.free {ι : Type} {R : Rectangle} {T : ι → Rectangle} (self : Link R T) (y : ℝ) : self.lo < y → y < self.hi → ¬Blocked T self.c y',
    '`y` has the type of `lo`, the other side of `<`; a leading `∀` is a parameter');
  assert.strictEqual(sig('IntegerRectangle.area'), 'IntegerRectangle.area {ι : Type} [Fintype ι] (T : ι → Rectangle) : ℝ', '`∑ i, …` uses `[Fintype ι]`');
  assert.strictEqual(sig('IntegerRectangle.some'), 'IntegerRectangle.some {ι : Type} [Nonempty ι] (T : ι → Rectangle) : Rectangle');
  assert.strictEqual(sig('IntegerRectangle.someEdge'), 'IntegerRectangle.someEdge {ι : Type} [Nonempty ι] (T : ι → Rectangle) : ℝ', 'through `some`, which takes it');
  // `Prop where` on its own (indented) line.
  const strip = ['structure Strip (R : Rectangle) (a b : ℝ) :', '    Prop where', '  /-- Inside `R`. -/', '  mem : ∀ y, a < y → y ≤ b → R.x₀ ≤ y'].join('\n');
  assert.strictEqual(PR.scanSource(strip, 'S.lean').pop().typeSignature, 'Strip.mem {R : Rectangle} {a b : ℝ} (self : Strip R a b) (y : ℝ) : a < y → y ≤ b → R.x₀ ≤ y');
  // A constant without parameters types its arguments (Lean: `a_ge_two (n : ℕ) : 2 ≤ a n`).
  assert.strictEqual(PR.scanSource('def a : ℕ → ℕ\n  | 0 => 2\n  | n + 1 => a n + 1\nlemma a_ge_two : ∀ n, 2 ≤ a n := by\n  sorry', 'S.lean').pop().typeSignature, 'a_ge_two (n : ℕ) : 2 ≤ a n');
  // A theorem takes every instance on its variables.
  const withTheorem = links.replace('\nend IntegerRectangle', '\ntheorem t (T : ι → Rectangle) : T = T := rfl\nend IntegerRectangle');
  assert.strictEqual(PR.scanSource(withTheorem, 'Defs.lean').pop().typeSignature,
    'IntegerRectangle.t {ι : Type} [Fintype ι] [Nonempty ι] (T : ι → Rectangle) : T = T');
  // Lean's signature printer: leading named `∀`s are parameters, same-kind same-type binders one
  // group, a name bound twice `n✝` (checked against Lean's hovers on probes).
  const sigCases = [
    ['(lo hi : ℝ) : ∀ y, lo < y → y < hi', 'foo (lo hi y : ℝ) : lo < y → y < hi'],
    ['(a : ℕ) (b : ℕ) : a + b = b + a', 'foo (a b : ℕ) : a + b = b + a'],
    ['(s : Set ℕ) : ∀ t : Set ℕ, t ⊆ s → t ⊆ s', 'foo (s t : Set ℕ) : t ⊆ s → t ⊆ s'],
    ['(s : Finset ℕ) : ∀ x ∈ s, x ∈ s', 'foo (s : Finset ℕ) (x : ℕ) : x ∈ s → x ∈ s'],
    ['(n : ℕ) : ∀ n : ℕ, n = n', 'foo (n n✝ : ℕ) : n✝ = n✝'],
    [': ∀ (a : ℕ) {b : ℕ}, a + b = b + a', 'foo (a : ℕ) {b : ℕ} : a + b = b + a'],
    [': ∀ {k l n : ℕ}, P k n → P l n → k = l', 'foo {k l n : ℕ} : P k n → P l n → k = l'],
    ['{T : ι → R} : ∀ i, (T i).Nondegenerate', 'foo {T : ι → R} (i : ι) : (T i).Nondegenerate'],
    // An unknown binder type stays in the type; so does a non-dependent arrow.
    [': ∀ n, 0 < n → Nat.Prime n', 'foo : ∀ n, 0 < n → Nat.Prime n'],
    // `∃` binders print without types (Lean: `harmonic_unbounded (M : ℝ) : ∃ n, …`).
    [': ∀ M : ℕ, ∃ n : ℕ, n > M', 'foo (M : ℕ) : ∃ n, n > M'],
    // Ascriptions as elaborated (Lean: `(hmem : (x, y) ∈ …)`); a numeral's stays.
    ['{x y : ℝ} (n : ℕ) (hmem : ((x, y) : ℝ × ℝ) ∈ S) (h : (n : ℝ) < x) : (2 : ℝ) ≤ x', 'foo {x y : ℝ} (n : ℕ) (hmem : (x, y) ∈ S) (h : ↑n < x) : (2 : ℝ) ≤ x'],
    ['(s : Set ℕ) : ∃ x ∈ s, ∃ (y : ℕ), x < y', 'foo (s : Set ℕ) : ∃ x ∈ s, ∃ y, x < y'],
    ['{T : ι → R} (hT : P T) : ∀ i, (T i).x₀ = 0 → Q (some i, true)', 'foo {T : ι → R} (hT : P T) (i : ι) : (T i).x₀ = 0 → Q (some i, true)'],
    ['(f : ℕ → ℕ) : ℕ → ℕ', 'foo (f : ℕ → ℕ) : ℕ → ℕ'],
    ['[Fintype ι] [DecidableEq ι] (a : ι) : a = a', 'foo [Fintype ι] [DecidableEq ι] (a : ι) : a = a']
  ];
  for (const [s, want] of sigCases) assert.strictEqual(bc.leanSignature('foo', s), want, s);
  // `∀ t ∈ S p` with a file's `S (p : ℕ) : Finset (ℕ × ℕ × ℕ)` (Lean: `(t : ℕ × ℕ × ℕ) : t ∈ S p → …`).
  const zagier = ['def S (p : ℕ) : Finset (ℕ × ℕ × ℕ) := ∅', 'def invol (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := t',
    'lemma invol_mem {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) : ∀ t ∈ S p, invol t ∈ S p := by', '  sorry'].join('\n');
  assert.strictEqual(PR.scanSource(zagier, 'Zagier.lean').pop().typeSignature,
    'invol_mem {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) (t : ℕ × ℕ × ℕ) : t ∈ S p → invol t ∈ S p', 'and `@[pp_nodot]` `Nat.Prime`, as Lean prints it');
  assert.strictEqual(bc.leanSignature('foo', '(x : ℝ) (n : ℕ) : x.exp ≠ 0 ∧ ¬n.Prime ∧ (n.log 2 = 0)'),
    'foo (x : ℝ) (n : ℕ) : Real.exp x ≠ 0 ∧ ¬Nat.Prime n ∧ n.log 2 = 0', 'an applied `n.log 2` keeps its dot');

  // Scoped notations by the file's opens (Lean's hovers: `cexp` is `Complex.exp (z : ℂ) : ℂ`
  // with `open Complex`, `I` is `unitInterval : Set ℝ` with `open unitInterval`).
  const scopedFile = ['open Complex', 'open scoped unitInterval', 'theorem foo : cexp 0 = 1 := by', '  sorry',
    'namespace PowerSeries', 'theorem bar (x : I) : d⁄dX = d⁄dX := rfl', 'end PowerSeries', 'theorem baz : I = I := rfl'].join('\n');
  const target = (tok, line) => { const t = context.notationTarget(tok, scopedFile, line); return t && t[0]; };
  assert.strictEqual(target('cexp', 3), 'Complex.exp');
  assert.strictEqual(target('rexp', 3), null, 'no `open Real`');
  assert.strictEqual(target('I', 6), 'unitInterval', '`open scoped` brings notation');
  assert.strictEqual(target('d⁄dX', 6), 'PowerSeries.derivative', 'in its own namespace');
  assert.strictEqual(target('d⁄dX', 8), null, 'outside it');
  // Several notations for one token: the latest `open` decides (`π`: `Real.pi` with `open Real`).
  assert.strictEqual(context.notationTarget('π', 'open Nat.Prime\nopen Real\ntheorem t : π = π := rfl', 3)[0], 'Real.pi');
  assert.strictEqual(context.notationTarget('π', 'open Real\nopen Nat.Prime\ntheorem t : π = π := rfl', 3)[0], 'Nat.primeCounting');
  assert.strictEqual(tokenizer.extractTokenFromLine('  ∀ x : ℝ≥0∞, x ≤ ∞', 9).token, 'ℝ≥0∞', 'the longest notation');
  assert.strictEqual(tokenizer.extractTokenFromLine('  Tendsto f (𝓝 x) l', 14).token, '𝓝', 'a notation outside the BMP');
  assert(!JSON.stringify(context.scopeAt(scopedFile, 3)).includes('unitInterval'), '`open scoped` still brings no names');
  const dTok = tokenizer.extractTokenFromLine('  (d⁄dX ℤ g * x)', 5);
  assert.strictEqual(dTok && dTok.token, 'd⁄dX', '`d⁄dX` is one token');
  assert.strictEqual(tokenizer.extractTokenFromLine('  (d⁄dX ℤ g * x)', 10).token, 'g');

  // Field notation on a set-builder or an ascription: `hfin : {p : ℕ | p.Prime}.Finite` gives
  // `hfin.toFinset` = `Set.Finite.toFinset`.
  assert.strictEqual(bc.typeHead('{p : ℕ | p.Prime}.Finite', null), 'Set.Finite');
  assert.strictEqual(bc.typeHead('(S : Set ℕ).Finite', null), 'Set.Finite');
  assert.strictEqual(bc.typeHead('((cantorNF b o).map Prod.fst).SortedGT', null), 'SortedGT', 'untyped term: the field alone');

  // Subtype binders: `{d // corner T d = p}` binds `d` (its type from its use).
  const sub = 'theorem foo (T : ι → R) (p : ℤ × ℤ) : Nat.card {d // corner T d = p} = Nat.card {i : ι // H i} := by';
  assert.strictEqual(JSON.stringify(bc.localVariableInfo('d', sub).inferNeeded.use), '{"fn":"corner","k":1}');
  assert.strictEqual(bc.localVariableInfo('i', sub).typeSignature, 'i : ι');
  // A trailing `fun` argument with more to follow (Lean: `(f fun i ↦ g i + 1) = f fun i ↦ g i`).
  assert.strictEqual(bc.leanSignature('foo', '(f : (ℕ → ℕ) → ℕ) : f (fun i => g i + 1) = f fun i => g i'), 'foo (f : (ℕ → ℕ) → ℕ) : (f fun i => g i + 1) = f fun i => g i');
  // A dependent arrow inside `×` keeps its parentheses; a binder's type keeps its own binders.
  assert.strictEqual(bc.leanSignature('foo', '{s : ι → Type*} (p : FreeAddMonoid (R × ((i : ι) → s i))) : ∀ f : Π i, s i, φ (0, f) = 0'),
    'foo {s : ι → Type*} (p : FreeAddMonoid (R × ((i : ι) → s i))) (f : (i : ι) → s i) : φ (0, f) = 0');
  // Notation with its parenthesis right after a name stays as written.
  assert.strictEqual(bc.leanSignature('fourier', '{T : ℝ} (n : ℤ) : C(AddCircle T, ℂ)'), 'fourier {T : ℝ} (n : ℤ) : C(AddCircle T, ℂ)');
  assert.strictEqual(bc.leanSignature('foo', '(γ : SL(2, ℤ)) : f (a, b) = 0'), 'foo (γ : SL(2, ℤ)) : f (a, b) = 0');
  // `intro` on `Injective (fun g ↦ …)` (Lean: `h : (fun g ↦ f g + 1) a = (fun g ↦ f g + 1) b`).
  const inj = 'example (f : ℕ → ℕ) : Function.Injective (fun g : ℕ => f g + 1) := by\n  intro a b h';
  assert.strictEqual(bc.localVariableInfo('h', inj).typeSignature, 'h : (fun g : ℕ => f g + 1) a = (fun g : ℕ => f g + 1) b');

  // Tactic names that are also Object's properties (`constructor`) are tactics, not `Object`.
  const tdocs2 = context.parseTacticDocs('<div id="Lean.Parser.Tactic.constructor"><div id="userName-constructor"><h2>constructor</h2>' +
    '<p>applies the first matching constructor</p><dl></dl></div></div>');
  assert.strictEqual(typeof tdocs2.constructor, 'object', '`constructor` is parsed');
  assert(tdocs2.constructor.doc.includes('first matching constructor'));
  assert.strictEqual(context.VersoBuiltins.get('toString'), null, 'no builtin from Object.prototype');

  // The content script: `constructor` is looked up as itself; Verso prose has no hovers.
  const cctx = {
    console, setTimeout, clearTimeout, location: { pathname: '/seewoo5/DifferentProofs/pull/40/changes' },
    document: { addEventListener: () => {}, getElementById: () => null, querySelectorAll: () => [], body: {} },
    Node: { ELEMENT_NODE: 1, TEXT_NODE: 3 }, MutationObserver: function () { this.observe = () => {}; },
    chrome: { runtime: { sendMessage: () => {}, onMessage: { addListener: () => {} }, lastError: null }, storage: { local: { get: (k, cb) => cb({}), set: () => {} } } }
  };
  cctx.window = cctx; cctx.self = cctx; cctx.addEventListener = () => {};
  vm.createContext(cctx);
  for (const f of ['content/builtins_db.js', 'content/lean_tokenizer.js', 'content/lean_terms.js', 'content/binder_context.js', 'content/term_hover.js', 'content/pr_scanner.js', 'content/content.js']) {
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', f), 'utf8'), cctx);
  }
  const CI = cctx.VersoContentInternals, cbc = cctx.VersoBinderContext;
  // The keyword a declaration starts with shows `#where`; other keywords and words don't.
  assert(CI.isDeclKeyword({ token: 'theorem', linePrefix: '' }));
  assert(CI.isDeclKeyword({ token: 'lemma', linePrefix: '@[simp] private ' }));
  assert(CI.isDeclKeyword({ token: 'theorem', linePrefix: 'open Real in ' }));
  assert(!CI.isDeclKeyword({ token: 'def', linePrefix: '  exact foo ' }), 'not after other code');
  assert(!CI.isDeclKeyword({ token: 'have', linePrefix: '  ' }));
  // Stepping with the card fixed: the tactic stepped to scrolls out from under it (900 high).
  const line = (top, left = 100) => ({ top, bottom: top + 20, left, right: left + 200 });
  const cardTop = { top: 40, bottom: 400, left: 50, right: 510 };
  assert.strictEqual(CI.scrollBeside(line(500), cardTop, 900), 0, 'in view below the card');
  assert.strictEqual(CI.scrollBeside(line(300), cardTop, 900), -340, 'under the card: to the middle of the room below it');
  assert.strictEqual(CI.scrollBeside(line(1000), cardTop, 900), 360, 'off the screen');
  assert.strictEqual(CI.scrollBeside(line(300, 600), cardTop, 900), 0, 'beside the card, not under it');
  const cardLow = { top: 500, bottom: 860, left: 50, right: 510 };
  assert.strictEqual(CI.scrollBeside(line(520), cardLow, 900), 280, 'to the room above it, the nearer');
  assert.strictEqual(CI.scrollBeside(line(30, 600), cardTop, 900, 100), -460, 'under a sticky header');
  const wc = CI.whereCard({ where: 'namespace A  -- line 3', decl: { kind: 'theorem', name: 'b', fullName: 'A.b', line: 5 }, isNew: true,
    similar: [{ name: "b'", line: 9, score: 1 }, { name: 'c', line: 12, score: 0.6 }], hints: [{ kind: 'far', line: 9, text: 'Most like `b\'` at line 9: it may belong next to it.' }] },
  { path: 'A.lean', line: 5 });
  assert.strictEqual(wc.name, 'A.b');
  assert.strictEqual(wc.typeSignature, 'namespace A  -- line 3');
  assert(wc.docstring.startsWith('**Placement**') && wc.docstring.includes('Similar in this file: `c` (line 12).') && !wc.docstring.includes("`b'` (line 9)."), wc.docstring);
  cbc.contextFromDom = () => 'theorem foo : P ∧ Q := by\n  constructor';
  const lc = CI.lookupContext({ token: 'constructor', subToken: 'constructor', chainUpToCursor: 'constructor', linePrefix: '  ', lineSuffix: '', textNode: {} });
  assert.strictEqual(lc.queryToken, 'constructor', 'not `NOTATION_ALIASES.constructor`');
  // `exact .inl h` in a proof is `Or.inl`.
  assert.strictEqual(CI.lookupContext({ token: 'inl', subToken: 'inl', chainUpToCursor: 'inl', linePrefix: '  · exact .', lineSuffix: ' h', textNode: {} }).queryToken, 'Or.inl');
  // Below `#doc`, a word is prose, a name in `(lean := "…")` a declaration; read from the file.
  let asked = 0;
  cctx.chrome.runtime.sendMessage = (msg, cb) => { if (msg.action === 'VERSO_REGIONS') { asked++; cb(cctx.LeanPRScanner.versoRegions(chapter)); } else cb(null); };
  cbc.versoAbove = () => null;
  const at = (line, linePrefix) => { cbc.fileRefFromDom = () => ({ owner: 'o', repo: 'r', sha: 's', side: 'right', path: 'Chapter.lean', line }); return CI.versoState({ textNode: {}, linePrefix }); };
  const first = at(6, 'theorem of ');
  assert(first && typeof first.then === 'function', 'the first hover waits for the file');
  asyncChecks.push(first.then((state) => {
    assert.strictEqual(state, 'prose');
    assert.strictEqual(at(6, 'theorem of '), 'prose', 'then known at once');
    assert.strictEqual(at(4, '#'), 'prose', 'the `#doc` line itself');
    assert.strictEqual(at(2, 'open '), null, 'Lean code before `#doc`');
    assert.strictEqual(at(8, 'example : '), null, 'a ```lean block');
    assert.strictEqual(at(10, ':::theorem "thm:x" (lean := "IntegerRectangleTheorem, '), 'name');
    assert.strictEqual(asked, 1, 'the file is read once');
    // A `#doc` line in view settles it without the file.
    cbc.versoAbove = () => 'prose';
    cbc.fileRefFromDom = () => null;
    assert.strictEqual(CI.versoState({ textNode: {}, linePrefix: 'The first ' }), 'prose');
  }));
}
console.log("   ✓ DifferentProofs cases verified.\n");

// 22. Real Lean, from the local helper. SubVerso's output for test/fixtures/Sample.lean (made by
//     running Lean on it) becomes the data the extension reads; the worker and the page use it.
console.log("22. Testing real Lean data (the local helper)...");
// Some checks here try the real sandbox, and can only do so where it works: on macOS, outside
// any sandbox of the tests' own. Where it does not, they are not run, and the end of the run
// says which. With LEAN_LENS_REQUIRE_SANDBOX=1 in the environment that is a failure instead:
// for the machine that is to vouch for the sandbox (see the README, under Development).
const requireSandbox = /^(1|true|yes)$/i.test(process.env.LEAN_LENS_REQUIRE_SANDBOX || '');
const notRun = [];
/** Whether a check of the real sandbox can be made. If not: noted, or a failure when the sandbox is required. */
const sandboxCheck = (holds, what, why = '') => {
  if (holds) return true;
  if (requireSandbox) assert.fail(`LEAN_LENS_REQUIRE_SANDBOX is set, and ${what}${why ? `: ${why}` : ''}`);
  notRun.push(what);
  return false;
};
{
  const { pathToFileURL } = require('url');
  const os = require('os');
  const sampleSource = fs.readFileSync(path.join(__dirname, 'fixtures/Sample.lean'), 'utf8');
  const sampleModule = JSON.parse(fs.readFileSync(path.join(__dirname, 'fixtures/Sample.subverso.json'), 'utf8'));
  const srcLines = sampleSource.split('\n');
  /** Column (UTF-16, as the browser counts) of the `nth` occurrence of `word` on a 1-based line. */
  const col = (line, word, nth = 0) => {
    let i = -1;
    for (let k = 0; k <= nth; k++) i = srcLines[line - 1].indexOf(word, i + 1);
    assert(i >= 0, `"${word}" is on line ${line}`);
    return i;
  };
  const tick = (ms = 0) => new Promise((resolve) => setTimeout(resolve, ms));
  loadScript('background/exact_data.js');
  const exact = context.LeanLensExact;

  asyncChecks.push((async () => {
    const helperDir = path.join(__dirname, '..', 'helper');
    const { convertModule, DATA_FORMAT_VERSION } = await import(pathToFileURL(path.join(helperDir, 'convert.mjs')).href);
    const helper = await import(pathToFileURL(path.join(helperDir, 'lean-lens-helper.mjs')).href);
    const { spawnSync } = require('child_process');

    // --- The converter: Lean's hovers, proof states and messages, by line and column.
    const data = Object.assign(convertModule(sampleModule, sampleSource), { lean: 'leanprover/lean4:v4.35.0' });
    assert.strictEqual(data.version, DATA_FORMAT_VERSION);
    assert.strictEqual(exact.FORMAT_VERSION, DATA_FORMAT_VERSION, 'the extension reads the format the helper writes');
    const at = (line, word, nth = 0, caretIn = 0) => {
      const c = col(line, word, nth);
      return exact.describe(data, line, c, c + word.length, c + caretIn);
    };
    // A constant: Lean's signature and docstring.
    const dbl = at(4, 'double', 1);
    assert.strictEqual(dbl.token.kind, 'const');
    assert.strictEqual(dbl.token.name, 'double');
    assert.strictEqual(dbl.token.typeSignature, 'double (n : Nat) : Nat');
    assert.strictEqual(dbl.token.docstring, 'Doubles a number.');
    assert.strictEqual(dbl.goals, null, 'a statement is not in a proof');
    assert.strictEqual(dbl.lean, 'leanprover/lean4:v4.35.0');
    // A variable and a numeral: their types.
    assert.strictEqual(at(4, 'n', 0).token.typeSignature, 'n : Nat');
    assert.strictEqual(at(4, 'n', 0).token.kind, 'variable');
    assert.strictEqual(at(4, '2').token.typeSignature, '2 : Nat');
    // The pointer at a token's right edge still means that token.
    assert.strictEqual(at(5, 'double', 0, 6).token.name, 'double');
    // A tactic: its docs, and the goals after it.
    const omega = at(6, 'omega');
    assert.strictEqual(omega.token.kind, 'tactic');
    assert(/omega/.test(omega.token.docstring), 'the tactic\'s docstring');
    assert.strictEqual(JSON.stringify(omega.goals.goals), '[]', 'no goals after `omega`');
    assert.strictEqual(omega.goals.at, false);
    const unfold = at(5, 'unfold');
    assert.strictEqual(unfold.goals.tactic, 'unfold double');
    assert.strictEqual(unfold.goals.goals.join('|'), 'n : Nat\n⊢ n + n = 2 * n');
    // `by`: the goal the proof starts from.
    const by4 = at(4, 'by');
    assert.strictEqual(by4.goals.at, true);
    assert.strictEqual(by4.goals.goals.join('|'), 'n : Nat\n⊢ double n = 2 * n');
    // Several goals; hypotheses of one type share a line, as in Lean's infoview.
    assert.strictEqual(at(14, 'constructor').goals.goals.join('|'),
      'case left\np q : Prop\nhp : p\nhq : q\n⊢ p|case right\np q : Prop\nhp : p\nhq : q\n⊢ q');
    // `have … := by`: SubVerso records the theorem's opening goal on that `by` (`⊢ p ∧ q`, where
    // Lean's goal is `⊢ q`). That state is dropped; the `have` shows the state after it.
    assert(!data.tactics.some((t) => t[0] === 16 && t[1] === col(16, 'by')), 'no state on the nested `by`');
    const nestedBy = at(16, 'by');
    assert.strictEqual(nestedBy.goals.tactic, "have hq' : q := by exact hq");
    assert.strictEqual(nestedBy.goals.goals.join('|'), "case right\np q : Prop\nhp : p\nhq hq' : q\n⊢ q");
    assert.strictEqual(at(16, 'exact').goals.goals.length, 0);
    // A case of `induction … with`: the goal it starts from; each `rw` rule: the goal after it.
    const succ = at(22, 'succ');
    assert.strictEqual(succ.goals.at, true);
    assert.strictEqual(succ.goals.goals.join('|'), 'case succ\nk : Nat\nih : 0 + k = k\n⊢ 0 + (k + 1) = k + 1');
    const rule = at(23, 'Nat.add_succ');
    assert(rule.token.typeSignature.startsWith('Nat.add_succ '), rule.token.typeSignature);
    assert.strictEqual(rule.goals.goals.join('|'), 'case succ\nk : Nat\nih : 0 + k = k\n⊢ (0 + k).succ = k + 1');
    const same = (a, b, m) => assert.strictEqual(JSON.stringify(a), JSON.stringify(b), m);
    // The goals before a tactic: after the one before it at the same level, or for a `rw` rule
    // the goals before its `rw`. The first tactic of a nested `have … := by` has none recorded.
    const lastLine = (goals) => goals && goals.map((g) => g.split('\n').pop());
    same(lastLine(at(5, 'unfold').goals.before), ['⊢ double n = 2 * n']);
    same(lastLine(at(6, 'omega').goals.before), ['⊢ n + n = 2 * n']);
    same(lastLine(at(11, 'rw').goals.before), ['⊢ a + b = b + a'], '`rw [h₁]` follows the `have`');
    assert.strictEqual(at(10, 'rw').goals.before, null, 'the first tactic of `have … := by` has no state before it');
    same(lastLine(at(23, 'Nat.add_succ').goals.before), ['⊢ 0 + (k + 1) = k + 1'], 'the first rule: before its `rw`');
    same(lastLine(at(23, 'ih').goals.before), ['⊢ (0 + k).succ = k + 1'], 'the next rule: after the one before');
    same(lastLine(at(14, 'constructor').goals.before), ['⊢ p ∧ q']);
    assert.strictEqual(at(4, 'by').goals.before, null, 'a `by` shows the state there, not a change');
    // Stepping through a proof: its tactics in the order they finish (a `have`'s proof before
    // the `have`, a `rw`'s rules before the `rw`), and where the hovered one is among them.
    const two = at(16, 'exact');
    assert.strictEqual(two.goals.steps, 8);
    assert.strictEqual(two.goals.step, 5);
    const steps = exact.stepsOfProof(data, two.goals.index);
    same(steps.map((st) => st.tactic), ['by', 'constructor', '·', 'exact hp', '·', 'exact hq', "have hq' : q := by exact hq", "exact hq'"]);
    same(steps[1].range, [14, 2, 14, 13]);
    assert.strictEqual(exact.stepsOfProof(data, at(6, 'omega').goals.index).length, 3, 'only the proof the tactic is in');
    same(exact.stepsOfProof(data, at(23, 'rw').goals.index).map((st) => st.tactic),
      ['by', '| zero =>', 'rfl', '| succ k ih =>', 'Nat.add_succ,', 'ih', 'rw [Nat.add_succ, ih]']);
    same(exact.stepsOfProof(data, at(11, 'rw').goals.index).map((st) => st.tactic),
      ['by', 'Nat.add_comm', 'rw [Nat.add_comm]', 'have h₁ : b + a = a + b := by …', 'h₁', 'rw [h₁]']);

    // What a tactic changed, as in Lean's infoview.
    const diff = context.LeanGoalDiff;
    const constructorDiff = diff.diffStates(at(14, 'constructor').goals.before, at(14, 'constructor').goals.goals);
    same(constructorDiff.after.map((v) => v.status), ['ins', 'ins'], 'goals with new case names are new');
    same(constructorDiff.before.map((v) => v.status), ['del'], 'the goal split up is gone');
    const haveDiff = diff.diffStates(at(16, 'have').goals.before, at(16, 'have').goals.goals);
    const hq = haveDiff.after[0].lines.find((l) => l.segments.map((x) => x.text).join('').startsWith('hq'));
    assert.strictEqual(hq.status, 'changed');
    same(hq.segments.filter((x) => x.changed).map((x) => x.text.trim()), ["hq'"], 'only the new name is marked');
    const unfoldDiff = diff.diffStates(at(5, 'unfold').goals.before, at(5, 'unfold').goals.goals);
    const target = unfoldDiff.after[0].lines[1];
    assert.strictEqual(target.status, 'changed');
    same(target.segments.filter((x) => x.changed).map((x) => x.text), ['n +'], 'the part of the target that changed (one `n` is shared)');
    same(unfoldDiff.before[0].lines[1].segments.filter((x) => x.changed).map((x) => x.text), ['double']);
    assert.strictEqual(unfoldDiff.after[0].lines[0].status, 'same', 'an unchanged hypothesis');
    const intro = diff.diffStates(['p q : Prop\n⊢ p → q'], ['p q : Prop\nhp : p\n⊢ q']);
    same(intro.after[0].lines.map((l) => l.status), ['same', 'ins', 'changed']);
    assert.strictEqual(diff.diffStates(['⊢ a'], ['⊢ a']).changed, false);
    // The tooltip: the goals after with what is new marked, and the goals before on request.
    const titleEl = { innerHTML: '' };
    const bodyEl = { innerHTML: '' };
    tooltipView.goalsSide = 'after';
    tooltipView.renderGoals(at(5, 'unfold').goals, { go() {} }, titleEl, bodyEl);
    assert(bodyEl.innerHTML.includes('<span class="verso-diff-ins">n +</span>'), bodyEl.innerHTML);
    assert(titleEl.innerHTML.includes('data-side="before"') && titleEl.innerHTML.includes('2/3'), titleEl.innerHTML);
    tooltipView.goalsSide = 'before';
    tooltipView.renderGoals(at(5, 'unfold').goals, null, titleEl, bodyEl);
    assert(bodyEl.innerHTML.includes('<span class="verso-diff-del">double</span>'), bodyEl.innerHTML);
    assert(!titleEl.innerHTML.includes('data-step'), 'no step buttons without a stepper');
    tooltipView.goalsSide = 'after';
    tooltipView.renderGoals(at(4, 'by').goals, null, titleEl, bodyEl);
    assert(!bodyEl.innerHTML.includes('verso-diff') && titleEl.innerHTML.startsWith('<span class="verso-goals-label">Goal at'), 'a `by`: the state alone');

    // Regions Lean records at a bracket: `simp_rw`'s `[` (named after its tactic) and the closing
    // `]` of a `rw` (named after the `rw` and not stepped through: it repeats the `rw`'s state).
    const bracket = {
      hovers: [{ k: 'doc', n: 'simp_rw', p: 'Mathlib.Tactic.tacticSimp_rw___' }, { k: 'doc', n: 'by', p: 'Lean.Parser.Term.byTactic' }],
      lines: { 1: [20, 22, 1], 2: [2, 9, 0] },
      strings: ['⊢ a', '⊢ b', 'by', '[', 'h', 'rw [h]', ']'],
      goals: [[0], [1]],
      tactics: [[1, 20, 1, 22, 1, [0], 2], [2, 10, 2, 11, 0, [0], 3], [2, 11, 2, 12, 0, [1], 4], [3, 2, 3, 8, 0, [1], 5], [3, 7, 3, 8, 0, [1], 6]]
    };
    assert.strictEqual(exact.tacticAt(bracket, 2, 10).tactic, 'simp_rw [');
    same(exact.stepsOfProof(bracket, 0).map((st) => st.tactic), ['by', 'simp_rw [', 'h', 'rw [h]']);
    const closing = exact.tacticAt(bracket, 3, 7);
    same([closing.tactic, closing.step, closing.steps], ['rw [h]', 3, 4], 'the `]` counts as its `rw`');
    // A `rw` and its rules, with `rfl` at the `]` doing nothing (lines 2, 3) or closing the goal
    // (line 4): `rw [h]` is its rule over again, so it stands for it; `rw [p, q]` repeats its
    // last rule, so it is left out; `rw [r]`'s `]` is a step of its own, named after the `rw`.
    const rws = {
      hovers: [], lines: {},
      strings: ['⊢ a', '⊢ b', '⊢ c', '⊢ d', '⊢ e', 'by', 'rw [h]', 'h', 'rw [p, q]', 'p', 'q', ']', 'rw [r]', 'r'],
      goals: [[0], [1], [2], [3], [4]],
      tactics: [[1, 15, 1, 17, 1, [0], 5], [2, 2, 2, 8, 0, [1], 6], [2, 6, 2, 7, 0, [1], 7],
        [3, 2, 3, 11, 0, [3], 8], [3, 6, 3, 7, 0, [2], 9], [3, 9, 3, 10, 0, [3], 10], [3, 10, 3, 11, 0, [3], 11],
        [4, 2, 4, 8, 0, [], 12], [4, 6, 4, 7, 0, [4], 13], [4, 7, 4, 8, 0, [], 11]]
    };
    const rwSteps = exact.stepsOfProof(rws, 0);
    same(rwSteps.map((st) => st.tactic), ['by', 'rw [h]', 'p', 'q', 'r', 'rw [r]']);
    same([rwSteps[5].before, rwSteps[5].goals], [['⊢ e'], []], 'what the `rfl` did');
    same([2, 3, 6, 7, 9].map((i) => { const t = rws.tactics[i]; return exact.tacticAt(rws, t[0], t[1]).step; }), [1, 3, 3, 5, 5],
      'each counts as the step showing its goals');

    // Read like a person would: one change for what replaced a term, shared terms kept whole.
    const differ2 = context.LeanGoalDiff;
    const simpOnly = differ2.diffStates(['⊢ ∫ (v : V), Complex.exp (↑(-2 * π * ⟪v, w⟫) * Complex.I) • (f ∘ ⇑A) v = c'], ['⊢ ∫ (v : V), g (A v) = c']);
    same(simpOnly.after[0].lines[0].segments.filter((x) => x.changed).map((x) => x.text), ['g (A v)'], 'not `g` and `)` with a stray `(`, `A`, `v`');
    const fourierEq = differ2.tokenDiff('𝓕 (f ∘ ⇑A) w', '∫ (v : V), e v • (f ∘ ⇑A) v');
    same(fourierEq.b.map((x) => [x.text, x.changed]), [['∫ (v : V), e v •', true], [' (f ∘ ⇑A) ', false], ['v', true]]);
    same(fourierEq.a.map((x) => [x.text, x.changed]), [['𝓕', true], [' (f ∘ ⇑A) ', false], ['w', true]]);
    // What replaced a term is marked where it now is (`(a).toReal` → `a`, as the infoview marks it).
    same(differ2.tokenDiff('(a).toReal • b', 'a • b').b.filter((x) => x.changed).map((x) => x.text), ['a']);
    // A line that only lost something: marked on the side where it changed, a bar on the other.
    tooltipView.goalsSide = 'after';
    tooltipView.renderGoals({ at: false, tactic: 'rw [h]', goals: ['⊢ a • b'], before: ['⊢ c • a • b'], step: 0, steps: 1 }, null, titleEl, bodyEl);
    assert(bodyEl.innerHTML.includes('verso-diff-line-touched-ins') && !bodyEl.innerHTML.includes('verso-diff-ins'), bodyEl.innerHTML);
    // A tactic that changed nothing: its goals, without a before/after switch.
    tooltipView.renderGoals({ at: false, tactic: 'skip', goals: ['⊢ a'], before: ['⊢ a'], step: 0, steps: 1 }, null, titleEl, bodyEl);
    assert(titleEl.innerHTML.includes('(no change)') && !titleEl.innerHTML.includes('data-side'), titleEl.innerHTML);

    // Stepping keeps the card's top-left corner where it is, inside the window: in a 1200×900
    // window, a 460-wide card at (700, 500) stays, and scrolls in the 388 pixels below its top.
    const placed = (left, top, height) => {
      const card = { offsetHeight: height, offsetWidth: 440, style: { maxHeight: '' } };
      const box = { style: { left: `${left}px`, top: `${top}px` }, querySelector: () => card };
      Object.assign(context, { innerWidth: 1200, innerHeight: 900, getComputedStyle: () => ({ maxWidth: '460px' }) });
      try { tooltipView.keepPlace.call({ container: box }); } finally { delete context.getComputedStyle; }
      return [box.style.left, box.style.top, card.style.maxHeight];
    };
    same(placed(700, 500, 600), ['700px', '500px', '388px']);
    same(placed(700, 100, 300), ['700px', '100px', ''], 'fits as it is');
    // Moved only when it would not fit: no room for its widest on the right, little below it.
    same(placed(900, 800, 600), ['728px', '648px', '240px']);

    // Lean's messages: an error, and `#check`'s output.
    const failed = at(30, 'rfl');
    assert.strictEqual(failed.messages[0].severity, 'error');
    assert(failed.messages[0].text.startsWith('Tactic `rfl` failed'), failed.messages[0].text);
    assert.strictEqual(at(27, '#check').messages[0].text, 'double (n : Nat) : Nat');
    // Columns count UTF-16 units: `𝕜` is two.
    assert.strictEqual(at(32, 'h𝕜').token.typeSignature, 'h𝕜 : 𝕜 = 𝕜');
    assert.strictEqual(at(32, 'by').goals.goals.join('|'), '𝕜 : Nat\nh𝕜 : 𝕜 = 𝕜\n⊢ 𝕜 + 0 = 𝕜');
    // A field in its place. Lean's hover on `mp` alone is `Iff.mp`'s general statement; with the
    // hover of what comes before the dot, the tooltip says what it is here, and keeps Lean's below.
    const field = (line, chain, word) => {
      const start = col(line, chain);
      const c = start + chain.length - word.length;
      return exact.describe(data, line, c, c + word.length, c + 1, chain, start).token;
    };
    const mp = field(35, 'h.mp', 'mp');
    assert.strictEqual(mp.typeSignature, 'h.mp : p → q');
    assert.strictEqual(mp.display, 'h.mp');
    assert.strictEqual(mp.name, 'Iff.mp', 'the constant is still the one the docs link to');
    assert(mp.docstring.includes('```lean\nIff.mp {a b : Prop} (self : a ↔ b) : a → b\n```'), mp.docstring);
    assert(mp.docstring.startsWith("Worked out from `h` and Lean's hover for `mp`:"), mp.docstring);
    assert.strictEqual(field(37, 'h.right', 'right').typeSignature, 'h.right : q');
    assert.strictEqual(field(37, 'h.left', 'left').typeSignature, 'h.left : p');
    // On a lemma, its own parameters stay in front, as in the lemma's hover.
    const mpr = field(39, 'Nat.lt_iff_add_one_le.mpr', 'mpr');
    assert.strictEqual(mpr.typeSignature, 'Nat.lt_iff_add_one_le.mpr {m n : Nat} : m + 1 ≤ n → m < n');
    assert.strictEqual(mpr.display, 'Nat.lt_iff_add_one_le.mpr');
    // The lemma itself, and a field hovered without its chain, show Lean's hover unchanged.
    assert.strictEqual(field(39, 'Nat.lt_iff_add_one_le', 'Nat.lt_iff_add_one_le').typeSignature, 'Nat.lt_iff_add_one_le {m n : Nat} : m < n ↔ m + 1 ≤ n');
    assert.strictEqual(at(35, 'mp').token.typeSignature, 'Iff.mp {a b : Prop} (self : a ↔ b) : a → b');
    // The same from signatures alone (what the estimate uses, with Loogle's).
    const terms = context.LeanTerms;
    assert.strictEqual(terms.fieldTypeOf('{a b : Prop} (self : a ↔ b) : a → b', 'Nat.even_add_one', 'Even (n + 1) ↔ ¬Even n'), 'Even (n + 1) → ¬Even n');
    assert.strictEqual(terms.fieldTypeOf('{p : Prop} [self : Fact p] : p', 'hT', 'Fact (0 < T)'), '0 < T', 'a receiver that is an instance argument');
    assert.strictEqual(terms.fieldTypeOf('{α : Type u_1} [LE α] {a b c : α} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c', 'h', 'x ≤ y + 1'), 'y + 1 ≤ ?c → x ≤ ?c');
    assert.strictEqual(terms.fieldTypeOf('{a b : Prop} (self : a ↔ b) : a → b', 'h', 'ℕ'), null, 'not a field of that type');
    assert.strictEqual(terms.fieldChainInPlace({ name: 'hT', type: 'Fact (0 < T)' }, [
      { text: 'out', name: 'Fact.out', signature: 'Fact.out {p : Prop} [self : Fact p] : p' },
      { text: 'le', name: 'LT.lt.le', signature: 'LT.lt.le.{u_1} {α : Type u_1} [Preorder α] {a b : α} (h : a < b) : a ≤ b' }]).signature, 'hT.out.le : 0 ≤ T');
    assert.strictEqual(terms.fieldChainInPlace({ name: 'foo', signature: 'foo (h : p) : a ↔ b' }, [{ text: 'mp', name: 'Iff.mp', signature: 'Iff.mp {a b : Prop} (self : a ↔ b) : a → b' }]), null,
      'a constant that takes an argument first');
    const estimate = context.fieldResultInPlace(
      { name: 'Iff.mp', typeSignature: 'Iff.mp {a b : Prop} (self : a ↔ b) : a → b', docstring: 'Modus ponens.', sourceUrl: 'u' },
      { name: 'Iff.mp', type: '{a b : Prop} (self : a ↔ b) : a → b' },
      { name: 'Nat.even_add_one', signature: 'Nat.even_add_one {n : ℕ} : Even (n + 1) ↔ ¬Even n' },
      [{ text: 'mp', hit: { name: 'Iff.mp', type: '{a b : Prop} (self : a ↔ b) : a → b' } }]);
    assert.strictEqual(estimate.typeSignature, 'Nat.even_add_one.mp {n : ℕ} : Even (n + 1) → ¬Even n');
    assert.strictEqual(estimate.name, 'Nat.even_add_one.mp');
    assert.strictEqual(estimate.sourceUrl, 'u');
    assert(estimate.docstring.includes('Iff.mp {a b : Prop} (self : a ↔ b) : a → b') && estimate.docstring.endsWith('Modus ponens.'), estimate.docstring);

    // Output that doesn't rebuild the source is refused rather than shown at the wrong place.
    assert.throws(() => convertModule(sampleModule, sampleSource.replace('double', 'triple')), /does not match the source/);

    // Whitespace is the one thing SubVerso may drop (the blank lines between a Verso document's
    // blocks); any other difference is refused.
    const blocks = { items: [{ code: 0, defines: [] }, { code: 1, defines: [] }],
      data: { tokens: {}, goals: {}, messageContents: {}, code: { 0: { unparsed: { str: '#doc (Manual) "T" =>' } }, 1: { unparsed: { str: ':::group "g"\nProse.\n:::' } } } } };
    assert.strictEqual(convertModule(blocks, '#doc (Manual) "T" =>\n\n:::group "g"\nProse.\n:::\n').tactics.length, 0);
    assert.throws(() => convertModule(blocks, '#doc (Manual) "T" =>\n\nextra\n:::group "g"\nProse.\n:::\n'), /does not match the source/);
    assert.throws(() => convertModule(blocks, '#doc (Manual) "T" =>\n\n:::group "g"\nProse.\n:::\nmore'), /covers/);

    // --- The helper: what it accepts, and what it answers without running anything.
    assert(helper.isRepo('seewoo5/DifferentProofs') && helper.isRepo('leanprover-community/mathlib4') && helper.isRepo('o/.github'));
    for (const bad of ['../x', 'a/b/c', 'a/..', 'a/.', 'a', '-a/b', 'a/b c']) assert(!helper.isRepo(bad), `not a repository: ${bad}`);
    assert(helper.isSha('1adf3d0cad950f5a9059596b4df342c38aae8353') && !helper.isSha('1adf3d0') && !helper.isSha('HEAD'));
    assert(helper.isLeanPath('A/B.lean') && helper.isLeanPath('Formal/DF_1/DF_1_2.lean'));
    for (const bad of ['../A.lean', '/abs/A.lean', 'A/../B.lean', 'A/B.txt', 'A\\B.lean', 'A//B.lean']) assert(!helper.isLeanPath(bad), `not a file path: ${bad}`);
    // What a run prints reaches the helper's terminal only as plain text: no escape sequences,
    // no characters that reorder a line, and no line that could pass for one of the helper's.
    assert.strictEqual(helper.printable('error: \u001b[2J\u001b]0;x\u0007bad\r\nToken: abc\u202e'),
      'error: \\u001b[2J\\u001b]0;x\\u0007bad\n    Token: abc\\u202e');
    assert.strictEqual(helper.printable('ℝ → ∀ x, ⟨a, b⟩\tok'), 'ℝ → ∀ x, ⟨a, b⟩\tok');
    assert.strictEqual(helper.importsOf(['module', '', 'public import Mathlib.A', 'import all B.C -- note', '/- import Not.This -/', 'meta import D', '',
      '/-- doc: import Nope -/', 'theorem x : True := trivial', 'import Late'].join('\n')).join(' '), 'Mathlib.A B.C D');
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'lean-lens-test-'));
    try {
      fs.mkdirSync(path.join(root, 'src'));
      assert.strictEqual(helper.moduleNameFor(root, './.', 'A/B/C.lean'), 'A.B.C');
      assert.strictEqual(helper.moduleNameFor(root, `./.${path.delimiter}${path.join(root, 'src')}`, 'src/Foo/Bar.lean'), 'Foo.Bar', 'the deepest source root');
      assert.strictEqual(helper.moduleNameFor(root, path.join(root, 'src'), 'Other/X.lean'), null, 'outside every source root');
      fs.writeFileSync(path.join(root, 'lakefile.toml'), 'name = "x"\n');
      fs.mkdirSync(path.join(root, 'sub', 'deep'), { recursive: true });
      fs.writeFileSync(path.join(root, 'sub', 'lakefile.lean'), '');
      assert.strictEqual(helper.lakeRootFor(root, 'A/B.lean'), '');
      assert.strictEqual(helper.lakeRootFor(root, 'sub/deep/C.lean'), 'sub');
      assert(helper.usesMathlib('{"name":"x","packages":[{"name":"mathlib"}]}') && helper.usesMathlib('{"name":"mathlib","packages":[]}'));
      assert(!helper.usesMathlib('{"name":"x","packages":[{"name":"batteries"}]}') && !helper.usesMathlib('not json'));
      // Only this machine's extension, with the token.
      const ok = { host: '127.0.0.1:5326', origin: 'chrome-extension://abcdef', 'x-lean-lens-token': 'secret-token' };
      assert(helper.authorized(ok, 5326, 'secret-token'));
      assert(helper.authorized(Object.assign({}, ok, { origin: undefined }), 5326, 'secret-token'), 'no Origin: not a browser');
      assert(!helper.authorized(Object.assign({}, ok, { origin: 'https://evil.example' }), 5326, 'secret-token'), 'a web page');
      assert(!helper.authorized(Object.assign({}, ok, { host: 'evil.example:5326' }), 5326, 'secret-token'), 'DNS rebinding');
      assert(!helper.authorized(Object.assign({}, ok, { 'x-lean-lens-token': 'wrong' }), 5326, 'secret-token'));
      assert(!helper.authorized(Object.assign({}, ok, { 'x-lean-lens-token': undefined }), 5326, 'secret-token'));

      // The sandbox profile (macOS): only the paths given, no network unless asked, and a
      // checkout's own `.git` kept as it is.
      const copy = '/Users/me/Library/Caches/lean-lens/repos/o/r';
      const profile = helper.seatbeltProfile({ readable: ['/opt/lean'], writable: [copy], guarded: [`${copy}/.git`] });
      // Nothing is allowed that the profile does not name: no opening of applications, no
      // system service but the one listed, no terminal, no other process.
      assert(profile.includes('(deny default)') && !profile.includes('(allow default)'), profile);
      assert(!/lsopen|appleevent|pasteboard|launchservices|\/dev\/tty/i.test(profile), 'none of these is allowed');
      assert.deepStrictEqual(profile.match(/\(allow mach-lookup[^\n]*/g), ['(allow mach-lookup (global-name "com.apple.system.opendirectoryd.libinfo"))'], 'one system service');
      assert(profile.includes('(allow signal (target same-sandbox))') && !/\(allow signal\)/.test(profile), 'signals to its own processes only');
      // (A profile's default leaves `process-info*` open, so it is refused by name first.)
      assert(profile.includes('(deny process-info* nvram* iokit-get-properties)'));
      assert(profile.indexOf('(allow process-info* (target same-sandbox))') > profile.indexOf('(deny process-info*'), profile);
      assert(profile.indexOf('(deny sysctl-read (sysctl-name-prefix "kern.proc"))') > profile.indexOf('(allow sysctl-read)'), 'no arguments of other processes through sysctl');
      assert(profile.includes('(literal "/dev/null")') && profile.includes('(literal "/dev/urandom")') && !profile.includes('(subpath "/dev")'), 'of the devices, the plain ones');
      // Files are read by name too: the system's own, and the paths given. No rule allows
      // reading without saying where, and none names a folder that holds what is the user's
      // or this machine's own (`/opt` is there only as the path given above).
      const reads = profile.match(/\(allow file-read[^\n]*/g);
      assert(/^\(allow file-read-metadata( \(literal "[^"]*"\))+\)$/.test(reads[2]), 'above an allowed path, single folders, looked at and no more');
      assert(reads.length === 3 && reads.every((rule) => /^\(allow file-read\S*( file-map-executable)? \((subpath|literal) "/.test(rule)), reads.join('\n'));
      const named = (profile.match(/\(allow file-read\*[^\n]*/g).join(' ').match(/\((?:subpath|literal) "[^"]*"\)/g));
      for (const broad of ['/', '/usr', '/System', '/System/Volumes', '/Library', '/Applications', '/Users', '/Volumes', '/opt', '/usr/local', '/private', '/private/etc', '/private/var', '/private/tmp', '/private/var/folders', os.homedir()]) {
        assert(!named.includes(`(subpath "${broad}")`), `${broad} is not readable as a whole`);
        if (broad !== '/') assert(!named.includes(`(literal "${broad}")`), `${broad} cannot be listed`);
      }
      assert(named.includes('(subpath "/usr/lib")') && named.includes('(subpath "/System/Library")'), 'the system\'s libraries');
      // Of `/private/etc/ssl`, where a machine's own keys and TLS settings go, the two files
      // git and curl read: OpenSSL's settings and the authorities' certificates.
      assert(named.includes('(literal "/private/etc/ssl/openssl.cnf")') && named.includes('(literal "/private/etc/ssl/cert.pem")'), 'and the certificates');
      assert.deepStrictEqual(named.filter((rule) => rule.includes('/private/etc/ssl')).sort(), ['(literal "/private/etc/ssl/cert.pem")', '(literal "/private/etc/ssl/openssl.cnf")'], 'and nothing else there');
      // The network: none, or one port on this machine, where the helper's proxy listens.
      assert(!profile.includes('network'), 'no network unless asked');
      const online = helper.seatbeltProfile({ proxySocket: '/private/var/folders/x/T/lean-lens-a "b"/proxy', readable: ['/opt/lean'] });
      assert.deepStrictEqual(online.match(/\([a-z]+ network[^\n]*/g), ['(allow network-outbound (remote unix-socket (path-literal "/private/var/folders/x/T/lean-lens-a \\"b\\"/proxy")))'], online);
      assert(!/tcp|localhost/.test(online), 'no port of this machine either: the proxy is a socket file');
      // (For a git too old to go through a socket file: one port of this machine.)
      const onPort = helper.seatbeltProfile({ proxyPort: 51234, readable: ['/opt/lean'] });
      assert.deepStrictEqual(onPort.match(/\([a-z]+ network[^\n]*/g), ['(allow network-outbound (remote tcp "localhost:51234"))'], onPort);
      assert(!/mDNSResponder|"\*:/.test(online), 'no name lookups and no other machine: the proxy does both');

      // The proxy the sandbox is given for fetching (fetch-proxy.mjs). Which addresses it
      // connects to: other machines out on the internet, and nothing nearer.
      const fetchProxy = await import(pathToFileURL(path.join(helperDir, 'fetch-proxy.mjs')).href);
      const { refusalFor, targetOf } = fetchProxy;
      for (const address of ['8.8.8.8', '140.82.112.3', '172.32.0.1', '100.128.0.1', '2606:4700::1111', '::ffff:8.8.8.8', '64:ff9b::808:808']) {
        assert.strictEqual(refusalFor(address), null, `${address} is out on the internet`);
      }
      for (const address of [
        '127.0.0.1', '127.255.255.254', '0.0.0.0', '0.1.2.3', '10.0.0.1', '172.16.0.1', '172.31.255.255', '192.168.1.1', '100.64.0.1', '100.127.255.255',
        '169.254.169.254', '224.0.0.251', '255.255.255.255', '192.0.0.1', '198.18.0.1',
        '::', '::1', '0:0:0:0:0:0:0:1', 'fc00::1', 'fd00:1234::1', 'fe80::1', 'febf::1', 'ff02::1', '4000::1', '100::1',
        // An IPv4 address inside an IPv6 one, in each way of writing that.
        '::ffff:127.0.0.1', '::ffff:7f00:1', '::ffff:10.0.0.1', '::ffff:c0a8:101', '::127.0.0.1', '::7f00:1', '64:ff9b::7f00:1', '64:ff9b::10.0.0.1', '2002:7f00:1::1', '2002:c0a8:101::',
        // Not addresses.
        'fe80::1%en0', 'localhost', 'example.com', '', '1.2.3', '1.2.3.4.5', '256.1.1.1', '0x7f.0.0.1', '2130706433', '::ffff:1.2.3', 'gggg::1',
      ]) {
        assert.notStrictEqual(refusalFor(address), null, `${address} is refused`);
      }
      {
        // A command takes with it what it left running where that is asked for (`endGroup`).
        let run = null;
        helper.createHelper({ cacheDir: path.join(root, 'cache-run'), log: () => {}, sandbox: false, codespaces: (given) => { run = given.run; return { shutdown() {} }; } });
        const alive = (pid) => { try { process.kill(pid, 0); return true; } catch { return false; } };
        const leave = ['/bin/sh', ['-c', 'sleep 60 > /dev/null 2>&1 & echo $!']];
        const left = Number((await run(...leave)).stdout);
        const ended = Number((await run(...leave, { endGroup: true })).stdout);
        try {
          assert(left > 0 && ended > 0 && alive(left), 'a program left running stays, as a rule');
          for (let i = 0; i < 40 && alive(ended); i++) await new Promise((resolve) => setTimeout(resolve, 25));
          assert(!alive(ended), 'and is stopped with its command where that is asked for');
        } finally {
          try { process.kill(left, 'SIGKILL'); } catch { /* gone */ }
        }
        // A command is over when it exits, whatever a program it started does with its output.
        // Here one leaves the command's process group, so that stopping the group does not
        // find it, and keeps the output open for four seconds more. (Then it ends by itself.)
        if (spawnSync('/usr/bin/perl', ['-MPOSIX', '-e', '1']).status === 0) {
          // (The command waits until that program has a session of its own: before that it
          // is in the command's process group, and would be stopped with it.)
          const holder = "pipe(R, W); if (fork) { close W; sysread(R, $x, 1); exit 0 } close R; POSIX::setsid(); close W; sleep 4; print qq(late\n)";
          const order = [];
          const began = Date.now();
          const result = await run('/bin/sh', ['-c', `/usr/bin/perl -MPOSIX -e '${holder}'; echo main`], { endGroup: true, drainMs: 300, onExit: () => order.push(['exit', Date.now() - began]) });
          order.push(['resolved', Date.now() - began]);
          assert.strictEqual(result.code, 0);
          assert.strictEqual(result.stdout, 'main\n', 'what the command itself wrote is kept');
          assert.deepStrictEqual(order.map(([what]) => what), ['exit', 'resolved'], 'what is done at its exit comes before the run goes on');
          assert(order[0][1] < 2000 && order[1][1] < 2500, `it does not wait for the output to be let go of: ${JSON.stringify(order)}`);
          assert(order[1][1] - order[0][1] >= 250, 'but it does wait a moment for it');
        }
        // And a command that takes longer than it may is stopped, and said to have been.
        const began = Date.now();
        const slow = await run('/bin/sh', ['-c', 'sleep 30'], { timeoutMs: 300 });
        assert(slow.timedOut === true && slow.code !== 0 && Date.now() - began < 5000, JSON.stringify(slow));
        assert.strictEqual((await run('/bin/sh', ['-c', 'true'], { timeoutMs: 5000 })).timedOut, undefined);
        // --fetch-timeout: how long the step with the network may take, in minutes. It is the
        // deadline of that step and of no other.
        const cacheT = path.join(root, 'cache-timeout');
        assert.strictEqual(helper.createHelper({ cacheDir: cacheT, log: () => {}, sandbox: false }).fetchMinutes, 60, 'an hour unless told otherwise');
        for (const bad of ['0', '-5', 'soon', 'Infinity', '']) {
          assert.throws(() => helper.createHelper({ cacheDir: cacheT, log: () => {}, sandbox: false, fetchTimeout: bad }), /fetching dependencies may take is a number of minutes, more than 0/, JSON.stringify(bad));
        }
        const hurried = helper.createHelper({ cacheDir: cacheT, log: () => {}, sandbox: false, fetchTimeout: '0.005' });
        assert.strictEqual(hurried.fetchMinutes, 0.005);
        const scratchT = path.join(root, 'scratch-timeout');
        const fetchBegan = Date.now();
        const late = await hurried.untrusted('/bin/sh', ['-c', 'sleep 30'], { scratch: scratchT, network: true });
        assert(late.timedOut === true && Date.now() - fetchBegan < 5000, `the fetching step is stopped after --fetch-timeout: ${JSON.stringify(late)}`);
        const other = await hurried.untrusted('/bin/sh', ['-c', 'sleep 1; echo done'], { scratch: scratchT });
        assert(other.timedOut === undefined && other.stdout === 'done\n', 'a step without the network is not');
        hurried.shutdown();
        // And as the command line takes it.
        const cli = (...args) => spawnSync(process.execPath, [path.join(helperDir, 'lean-lens-helper.mjs'), '--cache', cacheT, ...args], { encoding: 'utf8', timeout: 20000 });
        const refusedCli = cli('--fetch-timeout', 'never');
        assert(refusedCli.status !== 0 && /fetching dependencies may take is a number of minutes/.test(refusedCli.stderr + refusedCli.stdout), refusedCli.stderr);
        assert.match(cli('--help').stdout, /--fetch-timeout MINUTES/);
        assert.match(fs.readFileSync(path.join(helperDir, '..', 'README.md'), 'utf8'), /\| `--fetch-timeout MINUTES` \|/);
        // The port for old tools on macOS is asked for by name, and documented.
        const withFallback = cli('--proxy-port-fallback', '--help');
        assert(withFallback.status === 0 && /--proxy-port-fallback {2,}on macOS/.test(withFallback.stdout), withFallback.stderr);
        assert.match(fs.readFileSync(path.join(helperDir, '..', 'README.md'), 'utf8'), /\| `--proxy-port-fallback` \|/);
      }
      // This machine's own addresses, however they are written.
      assert(refusalFor('93.184.216.34', ['93.184.216.34']) && refusalFor('::ffff:93.184.216.34', ['93.184.216.34']) && refusalFor('2606:4700::1111', ['2606:4700:0:0:0:0:0:1111']));
      assert.strictEqual(refusalFor('93.184.216.34', ['93.184.216.35', 'fe80::1%en0']), null);
      // The networks it is on, which need not have private addresses (`address/prefix length`,
      // as `os.networkInterfaces()` gives them).
      const on = 'on a network this machine is on';
      assert.strictEqual(refusalFor('93.184.216.99', ['93.184.216.34/24']), on);
      assert.strictEqual(refusalFor('::ffff:93.184.216.99', ['93.184.216.34/24']), on);
      assert.strictEqual(refusalFor('93.184.216.34', ['93.184.216.34/24']), 'this machine');
      assert.strictEqual(refusalFor('93.184.217.1', ['93.184.216.34/24']), null, 'the next network is not');
      assert.strictEqual(refusalFor('93.184.217.1', ['93.184.216.34/23']), on, 'a prefix that ends inside a byte');
      assert.strictEqual(refusalFor('93.184.218.1', ['93.184.216.34/23']), null);
      assert.strictEqual(refusalFor('2606:4700:1:2::9', ['2606:4700:1:2:aaaa::1/64', '10.0.0.5/8']), on);
      assert.strictEqual(refusalFor('2606:4700:1:3::9', ['2606:4700:1:2:aaaa::1/64']), null);
      assert.strictEqual(refusalFor('2606:4700:1:2::9', ['93.184.216.34/24']), null, 'an IPv4 network says nothing of an IPv6 address');
      // (An interface that routes everything is no local network.)
      assert.strictEqual(refusalFor('8.8.8.8', ['10.0.0.1/0', '1.2.3.4/4', '2000::1/3', 'nonsense/24', '9.9.9.9/99']), null);
      // Teredo: an IPv6 address that is a tunnel to an IPv4 one.
      assert(refusalFor('2001:0:4136:e378:8000:63bf:3fff:fdd2') && refusalFor('2001::1'));
      assert.strictEqual(refusalFor('2001:1::1'), null);
      assert.deepStrictEqual(targetOf('github.com:443'), { host: 'github.com', port: 443 });
      assert.deepStrictEqual(targetOf('[2606:4700::1111]:443'), { host: '2606:4700::1111', port: 443 });
      for (const bad of ['github.com', 'a b:443', 'http://github.com/', 'github.com:', ':443', 'a:1:2', '[::1]', 'x:443\r\nHost: y', undefined]) assert.strictEqual(targetOf(bad), null, String(bad));
      {
        // The proxy itself, asked as curl and git ask it. Its targets here are servers made
        // for the test on this machine, which it refuses unless the test lets one through.
        const net = require('net');
        const listening = (server) => new Promise((resolve) => server.listen(0, '127.0.0.1', () => resolve(server.address().port)));
        const echo = net.createServer((socket) => socket.on('data', (data) => socket.write(`echo:${data}`)));
        const echoPort = await listening(echo);
        const said = [];
        // (192.0.2.x are addresses kept for examples: nothing is there, and a connection is not made.)
        const names = {
          'outside.test': ['10.1.2.3', '127.0.0.1'], 'neighbour.test': ['93.184.216.99'],
          'second.test': ['192.0.2.1', '127.0.0.1'], 'none.test': ['192.0.2.1', '192.0.2.2'],
        };
        const stale = [];
        const proxy = await fetchProxy.startFetchProxy({
          log: (line) => stale.push(line), maxTunnels: 2, connectTimeoutMs: 300, silentMs: 400,
          own: () => ['93.184.216.34/24'],
          allowTarget: (host, port) => (host === '127.0.0.1' || host === 'second.test' || host === 'none.test') && port === echoPort,
          lookup: async (name) => (names[name] ? names[name].map((address) => ({ address })) : Promise.reject(new Error('ENOTFOUND'))),
        });
        // One exchange with the proxy, in SOCKS5 as curl and git speak it: `who` is the
        // address a session gave (its name and password are sent), or null for a client that
        // has none to send, or a string of other bytes to send as they are. Resolves to where
        // it ended: 'no way in' (a password is wanted), 'wrong password', `reply N` (0: the
        // connection is made; then what came back for `then` follows), or '' (closed).
        const v6 = (...words) => Buffer.from(words.flatMap((word) => [word >> 8, word & 0xff]));
        const ask = (who, host, port, then = null, at = proxy) => new Promise((resolve) => {
          const socket = at.socket ? net.connect(at.socket) : net.connect(at.port, at.host || '127.0.0.1');
          const [, name, password] = (who && /^socks5h:\/\/([^:]+):([^@]+)@/.exec(who)) || [];
          const address = Buffer.isBuffer(host) ? Buffer.concat([Buffer.from([4]), host])
            : net.isIPv4(String(host)) ? Buffer.from([1, ...String(host).split('.').map(Number)])
              : Buffer.concat([Buffer.from([3, Buffer.byteLength(String(host), 'latin1')]), Buffer.from(String(host), 'latin1')]);
          let got = Buffer.alloc(0);
          let stage = 0;
          let result = '';
          socket.on('connect', () => socket.write(who !== null && !name ? who : Buffer.from(name ? [5, 2, 0, 2] : [5, 1, 0])));
          socket.on('data', (data) => {
            got = Buffer.concat([got, data]);
            if (stage === 0 && got.length >= 2) {
              if (got[1] !== 2) { result = 'no way in'; socket.end(); return; }
              got = got.subarray(2); stage = 1;
              socket.write(Buffer.concat([Buffer.from([1, name.length]), Buffer.from(name), Buffer.from([password.length]), Buffer.from(password)]));
            }
            if (stage === 1 && got.length >= 2) {
              if (got[1] !== 0) { result = 'wrong password'; socket.end(); return; }
              got = got.subarray(2); stage = 2;
              socket.write(Buffer.concat([Buffer.from([5, 1, 0]), address, Buffer.from([port >> 8, port & 0xff])]));
            }
            if (stage === 2 && got.length >= 10) {
              result = `reply ${got[1]}`;
              got = got.subarray(10); stage = 3;
              if (then) socket.write(then);
            }
            if (stage === 3 && then && got.includes(`echo:${then}`)) { result += ` ${got}`; socket.end(); }
          });
          socket.on('close', () => resolve(result));
          socket.on('error', () => resolve(result));
        });
        // A connection that is made and held: resolves to its socket once the proxy has answered.
        const hold = (who, host, port) => new Promise((resolve) => {
          const socket = net.connect(proxy.socket);
          const [, name, password] = /^socks5h:\/\/([^:]+):([^@]+)@/.exec(who);
          socket.on('error', () => {});
          socket.on('connect', () => socket.write(Buffer.concat([
            Buffer.from([5, 1, 2, 1, name.length]), Buffer.from(name), Buffer.from([password.length]), Buffer.from(password),
            Buffer.from([5, 1, 0, 1, ...host.split('.').map(Number), port >> 8, port & 0xff]),
          ])));
          let seen = 0;
          const wait = (data) => { seen += data.length; if (seen >= 14) { socket.removeListener('data', wait); resolve(socket); } };
          socket.on('data', wait);
        });
        // The proxy is a socket that is a file, in a folder of its own that only this user
        // can enter. It serves one step of a run at a time: a session, whose programs are
        // given an address with a password in it, and send it as curl and git do.
        assert(proxy.port === null && path.basename(proxy.socket) === 'proxy' && fs.statSync(proxy.socket).isSocket(), String(proxy.socket));
        assert.strictEqual(fs.realpathSync(proxy.socket), proxy.socket, 'its path is the real one, which a sandbox\'s rule needs');
        if (process.platform !== 'win32') assert.strictEqual(fs.statSync(path.dirname(proxy.socket)).mode & 0o077, 0, 'nobody else gets into its folder');
        const step = proxy.session({ log: (line) => said.push(line) });
        assert(step.url.startsWith('socks5h://lean-lens:') && step.url.endsWith(`@localhost${proxy.socket}`) && /:[A-Za-z0-9_-]{20,}@/.test(step.url), step.url);
        const lastRefusal = () => said[said.length - 1] || '';
        try {
          // Without a session's password, nothing: not a tunnel, and not a word on why not.
          assert.strictEqual(await ask(null, '127.0.0.1', echoPort), 'no way in', 'no password, no tunnel');
          assert.strictEqual(await ask('socks5h://lean-lens:no@localhost/x', '127.0.0.1', echoPort), 'wrong password', 'nor with a wrong one');
          assert.strictEqual(await ask(step.url.replace('lean-lens:', 'someone:'), '127.0.0.1', echoPort), 'wrong password', 'nor under another name');
          assert.deepStrictEqual([said, step.refusals()], [[], []], 'and none of that counts as the step\'s');
          assert(stale.length === 1 && /outside the step/.test(stale[0]), 'a password that is nobody\'s is noted, once');
          // A connection that does not say what it wants is not kept.
          const silent = Date.now();
          assert.strictEqual(await ask('', '127.0.0.1', echoPort), '');
          assert(Date.now() - silent < 3000, 'a silent connection is closed');
          // Nor one that says it a byte at a time: the time it has runs from when it connected.
          const slowOne = proxy.socket ? net.connect(proxy.socket) : net.connect(proxy.port, '127.0.0.1');
          const dripBegan = Date.now();
          // (A greeting that offers 255 ways to say who it is, none of them yet.)
          let dripped = 0;
          const dripTimer = setInterval(() => { if (!slowOne.destroyed) slowOne.write(Buffer.from([dripped++ === 0 ? 5 : dripped === 2 ? 255 : 0])); }, 100);
          slowOne.on('error', () => {});
          const heldFor = await Promise.race([new Promise((resolve) => slowOne.on('close', () => resolve(Date.now() - dripBegan))), new Promise((resolve) => setTimeout(() => resolve(null), 2500))]);
          clearInterval(dripTimer);
          slowOne.destroy();
          assert(heldFor !== null && heldFor < 2000, `a connection that trickles its greeting is closed all the same (${heldFor})`);
          assert.strictEqual(await ask(step.url, '127.0.0.1', 443), 'reply 2', 'this machine is refused');
          assert.match(lastRefusal(), /to 127\.0\.0\.1:443, which was refused: 127\.0\.0\.1 is this machine/);
          assert.strictEqual(await ask(step.url, v6(0, 0, 0, 0, 0, 0, 0, 1), 443), 'reply 2');
          assert.strictEqual(await ask(step.url, v6(0, 0, 0, 0, 0, 0xffff, 0x7f00, 1), 443), 'reply 2');
          assert.match(await ask(step.url, 'localhost', 443), /^reply [24]$/, 'and so is a name for it');
          assert.strictEqual(await ask(step.url, 'outside.test', 443), 'reply 2', 'a name whose addresses are all near is refused');
          assert.strictEqual(await ask(step.url, 'nowhere.test', 443), 'reply 4');
          assert.strictEqual(await ask(step.url, 'example.com', 80), 'reply 2', 'only port 443');
          assert.match(lastRefusal(), /to example\.com:80, which was refused: only port 443/);
          assert.strictEqual(await ask(step.url, '127.0.0.2', echoPort), 'reply 2', 'the test\'s exemption is for its one target');
          assert.strictEqual(await ask('GET / HTTP/1.1\r\nHost: example.com\r\n\r\n', '', 0), '', 'what is not SOCKS5 gets no answer');
          assert(said.some((line) => /127\.0\.0\.1:443.*refused/.test(line)) && said.every((line) => !/[\x00-\x1f]/.test(line)), 'refusals are noted');
          // The first few refusals are kept, for the helper to say why a fetch failed.
          const kept = step.refusals();
          assert(kept.length === 5 && kept[0].target === '127.0.0.1:443' && /this machine/.test(kept[0].why), JSON.stringify(kept));
          assert.strictEqual(helper.fetchHint({}), '', 'no hint where the network was not limited');
          // git's folder is read in the sandbox only when it is a developer tools folder.
          for (const bin of ['/Applications/Xcode.app/Contents/Developer/usr/bin', '/Library/Developer/CommandLineTools/usr/bin']) assert.strictEqual(helper.developerToolsBin(bin), bin);
          for (const bin of ['/usr/bin', '/usr/local/bin', '/', '', '/opt/homebrew/bin', '/Developer/usr/bin/..']) assert.strictEqual(helper.developerToolsBin(bin), '', bin);
          // And its version says whether it can go through a proxy on a socket file.
          for (const version of ['git version 2.47.0', 'git version 2.50.1 (Apple Git-155)', 'git version 2.54.0 (Apple Git-157)', 'git version 3.0.0']) assert.strictEqual(helper.gitTakesSocketProxy(version), true, version);
          // So does curl's, which Mathlib's `cache` downloads with; and either being too old,
          // or there being no git at all, decides how the proxy is reached and what is said.
          for (const version of ['curl 7.84.0 (x86_64-apple-darwin22.0) libcurl/7.84.0', 'curl 8.7.1 (x86_64-apple-darwin25.0) libcurl/8.7.1 (SecureTransport)', 'curl 9.0.0']) assert.strictEqual(helper.curlTakesSocketProxy(version), true, version);
          for (const version of ['curl 7.83.1 (x86_64-apple-darwin21.0)', 'curl 7.79.1', 'curl 6.99.0', '', 'libcurl 8.7.1', undefined]) assert.strictEqual(helper.curlTakesSocketProxy(version), false, String(version));
          const NEW_GIT = 'git version 2.50.1 (Apple Git-155)';
          const OLD_GIT = 'git version 2.39.5 (Apple Git-154)';
          const OLD_CURL = 'curl 7.79.1 (x86_64-apple-darwin21.0) libcurl/7.79.1';
          for (const portFallback of [false, true]) {
            assert.deepStrictEqual(helper.fetchVia({ git: NEW_GIT, curl: 'curl 8.7.1 (x86_64-apple-darwin25.0)', portFallback }), { tcp: false, refused: false, tooOld: null, noGit: false }, 'new tools: the socket, whatever is asked');
            assert.deepStrictEqual(helper.fetchVia({ git: null, curl: 'curl 8.7.1', portFallback }), { tcp: false, refused: false, tooOld: null, noGit: true }, 'no git: nothing is too old for the socket, and it is said');
            assert.deepStrictEqual(helper.fetchVia({ git: NEW_GIT, curl: '', portFallback }), { tcp: false, refused: false, tooOld: null, noGit: false }, 'no curl: nothing of it to go wrong');
          }
          // A tool too old for the socket: the step that fetches is refused, unless a port
          // was asked for (`--proxy-port-fallback`). No port is opened by default.
          assert.deepStrictEqual(helper.fetchVia({ git: NEW_GIT, curl: OLD_CURL }), { tcp: false, refused: true, tooOld: 'curl 7.79.1', noGit: false }, 'an old curl: refused');
          assert.deepStrictEqual(helper.fetchVia({ git: OLD_GIT, curl: 'curl 8.7.1' }), { tcp: false, refused: true, tooOld: OLD_GIT, noGit: false }, 'an old git: refused');
          assert.deepStrictEqual(helper.fetchVia({ git: NEW_GIT, curl: OLD_CURL, portFallback: true }), { tcp: true, refused: false, tooOld: 'curl 7.79.1', noGit: false }, 'an old curl takes the port when asked to');
          assert.deepStrictEqual(helper.fetchVia({ git: OLD_GIT, curl: 'curl 8.7.1', portFallback: true }), { tcp: true, refused: false, tooOld: OLD_GIT, noGit: false }, 'an old git too');
          // What is said: which tool, which version, what updating it takes, and the option.
          const gitRefusal = helper.socketRefusal(OLD_GIT);
          assert(gitRefusal.includes(`This machine's ${OLD_GIT} cannot fetch`) && /git 2\.47/.test(gitRefusal) && /Xcode 26 or later/.test(gitRefusal) && /--proxy-port-fallback/.test(gitRefusal), gitRefusal);
          const curlRefusal = helper.socketRefusal('curl 7.79.1');
          assert(curlRefusal.includes("This machine's curl 7.79.1 cannot fetch") && /curl 7\.84/.test(curlRefusal) && /macOS 13 or later/.test(curlRefusal) && !/Xcode/.test(curlRefusal), curlRefusal);
          // And when the helper starts: nothing with new tools, and otherwise which applies.
          assert.strictEqual(helper.proxyNote(helper.fetchVia({ git: NEW_GIT, curl: 'curl 8.7.1' })), '');
          assert.strictEqual(helper.proxyNote(helper.fetchVia({ git: NEW_GIT, curl: 'curl 8.7.1', portFallback: true })), '', 'the option changes nothing where it is not needed');
          const refusedNote = helper.proxyNote(helper.fetchVia({ git: OLD_GIT, curl: 'curl 8.7.1' }));
          assert(refusedNote.includes(OLD_GIT) && /dependencies are not fetched/.test(refusedNote) && /--proxy-port-fallback/.test(refusedNote) && !/fetched through a port of this machine \(/.test(refusedNote), refusedNote);
          const portNote = helper.proxyNote(helper.fetchVia({ git: NEW_GIT, curl: OLD_CURL, portFallback: true }));
          assert(portNote.includes('curl 7.79.1') && /fetched through a port of this machine \(--proxy-port-fallback\)/.test(portNote) && /macOS \(13 or later\)/.test(portNote), portNote);
          assert.match(helper.fetchHint({ fetchLimited: true, refused: [], noGit: true, stderr: 'error: external command `git` exited with code 1' }), /No git was found in the developer tools/);
          assert.strictEqual(helper.fetchHint({ fetchLimited: false, noGit: true }), '');
          for (const version of ['git version 2.46.9', 'git version 2.39.5 (Apple Git-154)', 'git version 1.99.0', '', 'something else 2.50', undefined]) assert.strictEqual(helper.gitTakesSocketProxy(version), false, String(version));
          assert.match(helper.fetchHint({ fetchLimited: true, refused: kept }), /refused: 127\.0\.0\.1:443 \(127\.0\.0\.1 is this machine \(loopback\)\); \[::1\]:443 .*If you trust this project's code, starting the helper with --no-sandbox fetches it all the same\.$/);
          // A step that failed with nothing refused failed for a reason of its own: its error
          // stands as it is, with no word about turning the sandbox off.
          assert.strictEqual(helper.fetchHint({ fetchLimited: true, refused: [] }), '');
          // A dependency over git:// or ssh never reaches the proxy: named by the output, it is said.
          for (const said of ["fatal: unable to connect to github.com:\ngit://github.com/o/dep.git", 'cloning ssh://git@example.com/o/dep', "git@github.com:o/dep.git: Permission denied"]) {
            const hint = helper.fetchHint({ fetchLimited: true, refused: [], stderr: said });
            assert.match(hint, /over git:\/\/ or ssh\.$/, said);
            assert(!hint.includes('--no-sandbox'), 'with nothing refused, no advice to turn the sandbox off');
          }
          assert.strictEqual(helper.fetchHint({ fetchLimited: true, refused: [], stderr: 'error: https://github.com/o/dep.git: build failed' }), '', 'an https URL alone is no hint');
          assert.strictEqual(helper.fetchHint({ fetchLimited: false, refused: [], stderr: 'git://x/y' }), '', 'nor without a limited network');
          assert(!helper.fetchHint({ fetchLimited: true, refused: [], stderr: 'git://secret-token@x/y' }).includes('secret'), 'the output itself is not repeated');
          // Of a refused request, the host, the port and the reason are written down, and
          // nothing else. A client says a host and a port to this proxy and no more (no URL,
          // so no path and no query); a host that is not one is not written down at all.
          // Both where it is written: the helper's log, and the error the extension shows.
          {
            const logged = [];
            const secretive = proxy.session({ log: (line) => logged.push(line) });
            assert.strictEqual(await ask(secretive.url, 'example.com', 80), 'reply 2');
            assert.strictEqual(await ask(secretive.url, 'deploy:SYNTHETIC-SECRET-1@example.com', 443), 'reply 2');
            assert.strictEqual(await ask(secretive.url, 'example.com/SYNTHETIC-SECRET-2?X-Amz-Signature=SYNTHETIC-SECRET-3', 443), 'reply 2');
            assert.strictEqual(await ask(secretive.url, 'SYNTHETIC SECRET\x1b[31m', 443), 'reply 2');
            assert.strictEqual(await ask(secretive.url, 'example.com', 8443), 'reply 2');
            const shown = helper.fetchHint({ fetchLimited: true, refused: secretive.refusals() });
            secretive.close();
            assert.deepStrictEqual(secretive.refusals().map((entry) => entry.target), ['example.com:80', fetchProxy.UNREADABLE_TARGET, fetchProxy.UNREADABLE_TARGET, fetchProxy.UNREADABLE_TARGET, 'example.com:8443']);
            assert.strictEqual(logged.length, 5);
            assert(logged[0].includes('a connection to example.com:80, which was refused: only port 443 (https) is fetched'), logged[0]);
            assert(shown.includes('refused: example.com:80 (only port 443 (https) is fetched); (a request that names no host and port) (not a host and a port).'), shown);
            for (const text of [...logged, shown, JSON.stringify(secretive.refusals())]) assert(!/SYNTHETIC|deploy|Signature/.test(text), text);
          }
          for (const [asked, written] of [
            ['github.com:443', 'github.com:443'], ['[2606:4700::1111]:443', '[2606:4700::1111]:443'],
            ['http://example.com/a?b', fetchProxy.UNREADABLE_TARGET], ['u:p@example.com:443', fetchProxy.UNREADABLE_TARGET],
            ['x'.repeat(300), fetchProxy.UNREADABLE_TARGET], [undefined, fetchProxy.UNREADABLE_TARGET],
          ]) assert.strictEqual(fetchProxy.refusedTarget(asked), written, String(asked));
          // A tunnel that is let through carries what is sent, both ways.
          assert.strictEqual(await ask(step.url, '127.0.0.1', echoPort, 'ping'), 'reply 0 echo:ping');
          assert.strictEqual(await ask(step.url, 'neighbour.test', 443), 'reply 2');
          assert.match(lastRefusal(), /on a network this machine is on/, 'a neighbour with a public address is refused too');
          // A name with several addresses: the next one when the first cannot be connected to,
          // and an error only when none can.
          assert.strictEqual(await ask(step.url, 'second.test', echoPort, 'pong'), 'reply 0 echo:pong');
          assert.strictEqual(await ask(step.url, 'none.test', echoPort), 'reply 5');
          // No more tunnels at once than the limit.
          const held = await Promise.all([1, 2].map(() => hold(step.url, '127.0.0.1', echoPort)));
          assert.strictEqual(await ask(step.url, '127.0.0.1', echoPort), 'reply 1', 'too many at once');
          // Another step at the same time has its own password, its own count and its own list.
          const next = proxy.session({ log: () => {} });
          assert.strictEqual(await ask(next.url, '127.0.0.1', echoPort, 'peng'), 'reply 0 echo:peng');
          assert.deepStrictEqual(next.refusals(), []);
          const open = await hold(next.url, '127.0.0.1', echoPort);
          // Ending a step ends the tunnels through it, and its password with it: the socket
          // is still the proxy's, and a program the step left running gets nothing there.
          const ended = Promise.all(held.map((socket) => new Promise((resolve) => { socket.on('close', resolve); })));
          step.close();
          await ended;
          assert.strictEqual(await ask(step.url, '127.0.0.1', echoPort), 'wrong password', 'the password of a step that is over opens nothing');
          assert(!open.destroyed, 'the other step\'s tunnel stays');
          assert.strictEqual(await ask(next.url, '127.0.0.1', echoPort, 'pung'), 'reply 0 echo:pung', 'and the other step goes on, at the same socket');
          // Stopping the proxy ends everything, and takes the socket and its folder away:
          // nothing is left at the path that a sandbox's rule named.
          const last = new Promise((resolve) => { open.on('close', resolve); });
          proxy.close();
          await last;
          assert.strictEqual(await ask(next.url, '127.0.0.1', echoPort), '', 'nothing answers there afterwards');
          assert(!fs.existsSync(path.dirname(proxy.socket)), 'and the socket is gone, with its folder');
          // A path too long for a socket is said, and nothing is left behind.
          const deep = path.join(root, 'd'.repeat(120));
          fs.mkdirSync(deep);
          await assert.rejects(fetchProxy.startFetchProxy({ folder: deep }), /socket is too long/);
          assert.deepStrictEqual(fs.readdirSync(deep), []);

          // For a git too old to go through a socket file, the same proxy on a port: on
          // 127.0.0.1 and, with the same number, on ::1. (A sandbox's rule for a port is for
          // that port on either, and whoever else listened there would be within reach.)
          const onPort = await fetchProxy.startFetchProxy({ tcp: true, allowTarget: (host, port) => host === '127.0.0.1' && port === echoPort });
          try {
            const viaPort = onPort.session();
            assert(onPort.socket === null && viaPort.url.endsWith(`@127.0.0.1:${onPort.port}`), viaPort.url);
            assert.strictEqual(await ask(viaPort.url, '127.0.0.1', echoPort, 'pang', onPort), 'reply 0 echo:pang');
            assert.strictEqual(await ask(null, '127.0.0.1', echoPort, null, onPort), 'no way in');
            if (onPort.both) {
              assert.strictEqual(await ask(viaPort.url, '127.0.0.1', 443, null, { port: onPort.port, host: '::1' }), 'reply 2', 'the proxy answers on ::1');
              // A port that is taken on ::1 is not used: both or another one.
              const squatter = net.createServer((socket) => socket.end('someone else'));
              const taken = await new Promise((resolve, reject) => { squatter.on('error', reject); squatter.listen(0, '::1', () => resolve(squatter.address().port)); });
              const other = await fetchProxy.startFetchProxy({ tcp: true, firstPort: taken });
              try {
                assert(other.both && other.port !== taken, 'another port when ::1 has that one taken');
              } finally {
                other.close();
                squatter.close();
              }
            }
            viaPort.close();
            assert.strictEqual(await ask(viaPort.url, '127.0.0.1', echoPort, null, onPort), 'wrong password');
          } finally {
            onPort.close();
          }
        } finally {
          proxy.close();
          echo.close();
        }
      }
      assert(!profile.includes('(deny file-read'), 'what may be read is named, so there is no list of what may not to keep up');
      assert(new RegExp(`\\(allow file-read\\* file-map-executable [^\\n]*\\(subpath "/opt/lean"\\) \\(subpath "${copy}"\\)\\)`).test(profile), profile);
      assert(profile.includes(`(deny file-write* (subpath "${copy}/.git"))`), profile);
      assert(profile.indexOf('(deny file-write* (subpath') > profile.indexOf('(allow file-write*'), 'the guard comes after the allowance, so it wins');
      // The writable folder itself can't be moved or swapped for a link to another place, which
      // the helper would then open to the sandbox or run `git` in.
      assert(profile.includes(`(deny file-write* (literal "${copy}"))`), profile);
      assert(profile.indexOf(`(deny file-write* (literal "${copy}"))`) > profile.indexOf('(allow file-write*'));
      assert(/\(allow file-read-metadata [^\n]*\(literal "\/Users\/me\/Library\/Caches"\)/.test(profile), 'folders above an allowed path can be looked at (not listed)');
      assert(!/\(allow file-read\S*( file-map-executable)?\s*\)/.test(helper.seatbeltProfile({})), 'no allowance without a path (it would allow everything)');
      assert(helper.seatbeltProfile({ readable: ['/a "b"'] }).includes('(subpath "/a \\"b\\"")'), 'paths are quoted');
      if (sandboxCheck(process.platform === 'darwin' && fs.existsSync('/usr/bin/sandbox-exec'), 'the checks of the real macOS sandbox need macOS with /usr/bin/sandbox-exec', `this is ${process.platform}`)) {
        // The real thing, on files made for the purpose.
        const box = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), 'lean-lens-box-')));
        try {
          fs.mkdirSync(path.join(box, 'in', '.git'), { recursive: true });
          fs.mkdirSync(path.join(box, 'out'));
          fs.mkdirSync(path.join(box, 'empty'));
          fs.writeFileSync(path.join(box, 'in', 'a.txt'), 'inside');
          fs.writeFileSync(path.join(box, 'out', 'b.txt'), 'outside');
          const confined = helper.seatbeltProfile({ writable: [path.join(box, 'in'), path.join(box, 'empty')], guarded: [path.join(box, 'in', '.git')] });
          const sb = (...command) => spawnSync('/usr/bin/sandbox-exec', ['-p', confined, ...command], { encoding: 'utf8' });
          // (It does not start when the tests themselves run in a sandbox, or when this system
          // does not take the profile: then the helper would refuse to run anything, and nothing
          // below can be checked.)
          const starts = sb('/usr/bin/true');
          if (sandboxCheck(starts.status === 0, 'the macOS sandbox did not start with the helper\'s profile, so what it enforces was not checked', `sandbox-exec exited with ${starts.status}${starts.stderr ? ` (${starts.stderr.trim().slice(0, 300)})` : ''}`)) {
            assert.strictEqual(sb('/bin/cat', path.join(box, 'in', 'a.txt')).stdout, 'inside');
            assert.notStrictEqual(sb('/bin/cat', path.join(box, 'out', 'b.txt')).status, 0, 'a file outside is not readable');
            assert.strictEqual(sb('/usr/bin/touch', path.join(box, 'in', 'new.txt')).status, 0);
            assert.notStrictEqual(sb('/usr/bin/touch', path.join(box, 'out', 'new.txt')).status, 0, 'nor writable');
            assert.notStrictEqual(sb('/usr/bin/touch', path.join(box, 'in', '.git', 'hook')).status, 0, 'the checkout\'s .git is kept');
            assert(!fs.existsSync(path.join(box, 'out', 'new.txt')) && !fs.existsSync(path.join(box, 'in', '.git', 'hook')));
            // A writable folder itself stays what and where it is.
            assert.notStrictEqual(sb('/bin/rmdir', path.join(box, 'empty')).status, 0, 'an empty writable folder cannot be removed (and a link put there)');
            assert.notStrictEqual(sb('/bin/mv', path.join(box, 'in'), path.join(box, 'empty', 'moved')).status, 0, 'nor moved away, .git and all');
            assert(fs.lstatSync(path.join(box, 'empty')).isDirectory() && fs.existsSync(path.join(box, 'in', '.git')));
            assert.strictEqual(sb('/usr/bin/touch', path.join(box, 'empty', 'x')).status, 0, 'writing inside it still works');

            // The ways out of the sandbox that do not go through a file. Each is tried on
            // something made here: an application, a process, a terminal.
            const { spawn } = require('child_process');
            const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
            // An application it wrote itself, opened through LaunchServices, would run unconfined.
            const app = path.join(box, 'in', 'Probe.app');
            const marker = path.join(box, 'out', 'launched');
            assert.strictEqual(sb('/bin/sh', '-c', `mkdir -p '${app}/Contents/MacOS' && printf '#!/bin/sh\\necho out > "${marker}"\\n' > '${app}/Contents/MacOS/Probe' && chmod +x '${app}/Contents/MacOS/Probe'`).status, 0);
            const opened = sb('/usr/bin/open', '-g', app);
            if (opened.status === 0) await sleep(3000); // (it was started: give it time to show)
            assert(opened.status !== 0 && !fs.existsSync(marker), 'an application cannot be opened (LaunchServices)');
            assert.notStrictEqual(sb('/usr/bin/pbpaste').status, 0, 'the pasteboard cannot be read');
            // Another process of the user's: not stopped, and its environment not read.
            const other = spawn(process.execPath, ['-e', 'setTimeout(() => {}, 60000)'], { env: Object.assign({}, process.env, { LEAN_LENS_TEST_SECRET: 'hunter2' }), stdio: 'ignore' });
            const terminal = spawn('/usr/bin/script', ['-q', '/dev/null', '/bin/sh', '-c', 'tty; sleep 60'], { stdio: ['ignore', 'pipe', 'ignore'] });
            try {
              let said = '';
              terminal.stdout.on('data', (chunk) => { said += chunk; });
              for (let i = 0; i < 40 && !/\/dev\/ttys\d+/.test(said); i++) await sleep(50);
              sb('/bin/sh', '-c', `kill -TERM ${other.pid}`);
              await sleep(200);
              assert(other.exitCode === null && other.signalCode === null, 'a process outside the sandbox cannot be signalled');
              assert.strictEqual(sb('/bin/sh', '-c', 'sleep 30 & kill -TERM $! && wait $!; test $? -gt 128').status, 0, 'its own processes can');
              // (`sysctl` with `kern.procargs2`, which is how `ps` reads a process's environment.)
              const readEnv = ['/usr/bin/perl', '-e', '$n = 1 << 20; $buf = "\\0" x $n; exit(syscall(202, pack("i3", 1, 49, $ARGV[0]), 3, $buf, pack("Q", $n), 0, 0) == 0 && $buf =~ /LEAN_LENS_TEST_SECRET=hunter2/ ? 0 : 1)', String(other.pid)];
              if (sandboxCheck(spawnSync(readEnv[0], readEnv.slice(1)).status === 0, 'another process\'s environment could not be read even outside the sandbox, so that the sandbox refuses it was not checked')) {
                assert.notStrictEqual(sb(...readEnv).status, 0, 'the environment of a process outside cannot be read');
              }
              // A terminal (one made here, by `script`): what is typed there is not read, and nothing is written to it.
              const tty = (said.match(/\/dev\/ttys\d+/) || [])[0];
              if (sandboxCheck(Boolean(tty) && spawnSync('/bin/sh', ['-c', `: < ${tty}`]).status === 0, 'no terminal could be made and opened outside the sandbox, so that the sandbox refuses one was not checked')) {
                assert.notStrictEqual(sb('/bin/sh', '-c', `: < ${tty}`).status, 0, 'a terminal cannot be read');
                assert.notStrictEqual(sb('/bin/sh', '-c', `: > ${tty}`).status, 0, 'nor written to');
              }
              assert.strictEqual(sb('/bin/sh', '-c', 'head -c 4 /dev/urandom > /dev/null').status, 0, 'the plain devices work');
              // The network step: the proxy can be reached, and through it or past it no
              // program on this machine can. (curl runs in another process each time: the
              // servers answer from this one.) The proxy is a socket file, and the sandbox
              // allows that file and no address: not a port of this machine, the proxy's or
              // anyone's, and not another socket file.
              const server = require('http').createServer((request, response) => response.end('local'));
              await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
              const beside = require('http').createServer((request, response) => response.end('beside'));
              const besidePath = path.join(box, 'in', 'beside.sock');
              await new Promise((resolve) => beside.listen(besidePath, resolve));
              const refusals = [];
              const noted = [];
              const proxy = await fetchProxy.startFetchProxy({ log: (line) => noted.push(line) });
              const step = proxy.session({ log: (line) => refusals.push(line) });
              try {
                const local = `http://127.0.0.1:${server.address().port}/`;
                const online = helper.seatbeltProfile({ proxySocket: proxy.socket, writable: [path.join(box, 'in')] });
                const curl = (confined, ...args) => new Promise((resolve) => {
                  let out = '';
                  const command = ['/usr/bin/curl', '-s', '-m', '5', '-o', '/dev/null', '-w', '%{http_code}', ...args];
                  const child = confined ? spawn('/usr/bin/sandbox-exec', ['-p', confined, ...command]) : spawn(command[0], command.slice(1));
                  child.stdout.on('data', (data) => { out += data; });
                  child.on('close', (code) => resolve({ code, out }));
                  child.on('error', () => resolve({ code: -1, out }));
                });
                // (curl's 97: the proxy was reached and would not make the connection. 7: nothing could be reached.)
                const PROXY_SAID_NO = 97;
                const NOTHING_THERE = 7;
                if (sandboxCheck((await curl(null, '--noproxy', '*', local)).out.startsWith('200') && (await curl(null, '--noproxy', '*', '--unix-socket', besidePath, 'http://x/')).out.startsWith('200'),
                  'curl could not reach a server on this machine even outside the sandbox, so what the sandbox and the proxy refuse was not checked')) {
                  assert.strictEqual((await curl(online, '--noproxy', '*', local)).code, NOTHING_THERE, 'a server on this machine cannot be reached directly');
                  assert.strictEqual((await curl(online, '--noproxy', '*', '--unix-socket', besidePath, 'http://x/')).code, NOTHING_THERE, 'nor through another socket file, though it is in a folder the code may write in');
                  assert.strictEqual((await curl(confined, '-x', step.url, local)).code, NOTHING_THERE, 'the proxy cannot be reached outside the network step');
                  // Through the proxy: it is reached, and it refuses.
                  assert.strictEqual((await curl(online, '-x', step.url, local)).code, PROXY_SAID_NO, 'nor through the proxy, as plain http');
                  assert.strictEqual((await curl(online, '-x', step.url, 'https://127.0.0.1/')).code, PROXY_SAID_NO, 'nor on port 443');
                  assert.strictEqual((await curl(online, '-x', step.url, `https://127.0.0.1:${server.address().port}/`)).code, PROXY_SAID_NO, 'nor on its own port');
                  assert(refusals.length === 3 && refusals.every((line) => /which was refused/.test(line)), `the proxy was what refused: ${refusals.join(' | ')}`);
                  // When the step is over the sandbox still lets its programs reach the
                  // socket. The proxy is what is there, and it has nothing for them any more.
                  step.close();
                  assert.strictEqual((await curl(online, '-x', step.url, 'https://127.0.0.1/')).code, PROXY_SAID_NO, 'after the step, its password opens nothing');
                  assert(refusals.length === 3 && noted.some((line) => /outside the step/.test(line)), 'which is noted, and not as the step\'s');
                  // And when the helper has stopped there is nothing a program it left could
                  // reach: the socket is gone, and no port of this machine was ever allowed.
                  proxy.close();
                  assert.strictEqual((await curl(online, '-x', step.url, 'https://127.0.0.1/')).code, NOTHING_THERE, 'after the proxy has stopped, nothing is there');
                  assert.strictEqual((await curl(online, '--noproxy', '*', local)).code, NOTHING_THERE);
                }
                // The same on a port, for a git too old for the socket: that one port, and
                // on it the proxy.
                const onPort = await fetchProxy.startFetchProxy({ tcp: true });
                try {
                  const viaPort = onPort.session();
                  const ported = helper.seatbeltProfile({ proxyPort: onPort.port, writable: [path.join(box, 'in')] });
                  if (sandboxCheck((await curl(null, '--noproxy', '*', local)).out.startsWith('200'), 'curl could not reach a server on this machine even outside the sandbox, so the sandbox with the proxy on a port was not checked')) {
                    assert.strictEqual((await curl(ported, '--noproxy', '*', local)).code, NOTHING_THERE, 'with the proxy on a port, another port cannot be reached');
                    assert.strictEqual((await curl(ported, '-x', viaPort.url, 'https://127.0.0.1/')).code, PROXY_SAID_NO, 'and the proxy refuses as it does');
                    assert.strictEqual((await curl(online, '-x', viaPort.url, 'https://127.0.0.1/')).code, NOTHING_THERE, 'which the sandbox for the socket does not let reach');
                  }
                } finally {
                  onPort.close();
                }
              } finally {
                proxy.close();
                server.close();
                beside.close();
              }
              // The network is a step's for as long as its command runs, as the helper runs
              // one. The command here opens a tunnel and exits, leaving a program behind that
              // has left its process group, holds the tunnel, and holds the command's output
              // open for some seconds more. (It ends by itself: `alarm`.) When the helper goes
              // on, the tunnel is cut, and what that program asks of the proxy next is refused.
              // And once the helper has stopped, there is nothing left for it to connect to.
              const life = path.join(box, 'life');
              fs.mkdirSync(life);
              const cuts = [];
              const far = require('net').createServer((socket) => {
                socket.on('error', () => {});
                socket.on('close', () => cuts.push(Date.now()));
                socket.write('hello');
              });
              await new Promise((resolve) => far.listen(0, '127.0.0.1', resolve));
              const farPort = far.address().port;
              fs.writeFileSync(path.join(life, 'left.pl'), [
                'use POSIX; use IO::Socket::UNIX; use Time::HiRes qw(time);',
                'my ($host, $port, $dir) = @ARGV;',
                'my ($name, $password, $path) = $ENV{ALL_PROXY} =~ m{^socks5h://([^:]+):([^\\@]+)\\@localhost(/.+)$} or die "no proxy";',
                // (SOCKS5: the ways to say who it is, its name and password, where it wants to go.)
                'my $ask = "\\x05\\x01\\x02\\x01" . chr(length $name) . $name . chr(length $password) . $password . "\\x05\\x01\\x00\\x01" . pack("C4n", split(/\\./, $host), $port);',
                'my $open = sub { my $s = IO::Socket::UNIX->new(Peer => $path) or return undef; syswrite($s, $ask); $s };',
                'my $note = sub { open(my $f, ">", "$dir/$_[0]") or die; print $f $_[1]; close($f); rename("$dir/$_[0]", "$dir/$_[0].done") };',
                // (What it did and when, for the test to say should it not get as far as expected.)
                'my $trace = sub { open(my $f, ">>", "$dir/trace") or return; printf $f "%.3f %d %s\\n", time, $$, $_[0]; close($f) };',
                'my $s = $open->() or die "no way to the proxy"; my $got = "";',
                'while ($got !~ /hello/) { sysread($s, my $more, 4096) or die "no tunnel: " . unpack("H*", $got); $got .= $more }',
                'print "tunnel open\\n";',
                // (The command exits once the program it leaves has a session of its own, and
                // not before: until then that program is in the command's process group, which
                // the helper stops the moment the command exits.)
                'pipe(my $told, my $tell) or die "no pipe";',
                'if (fork) { close($tell); sysread($told, my $ready, 1); exit 0 }',
                'close($told); my $session = POSIX::setsid(); close($tell); alarm 25; $trace->("left the group: session " . ($session // "none ($!)"));',
                '$SIG{PIPE} = "IGNORE";',
                'my $n = sysread($s, my $rest, 4096); $trace->("the tunnel ended: " . ($n // "error ($!)"));',
                '$note->("cut", defined $n ? "end:$n" : "reset");',
                'my $t = $open->(); $trace->("asked again: " . ($t ? "connected" : "no connection ($!)")); $t or die "the proxy is gone too early";',
                'my $answer = ""; while (sysread($t, my $more, 4096)) { $answer .= $more } $trace->("answered: " . unpack("H*", $answer));',
                '$note->("again", unpack("H*", $answer));',
                'for (1 .. 200) { last if -e "$dir/stopped"; select(undef, undef, undef, 0.1) }',
                '$note->("after", $open->() ? "the proxy" : "nothing");',
                'print "late\\n";',
              ].join('\n'));
              const lines = [];
              const hl = helper.createHelper({
                cacheDir: path.join(root, 'cache-life'), log: (line) => lines.push(line),
                // (With tools too old for the socket, the port, as before: what is tried here
                // is the same.)
                proxyPortFallback: true,
                proxyAllowTarget: (host, port) => host === '127.0.0.1' && port === farPort,
              });
              try {
                assert.strictEqual(await hl.sandbox(), 'seatbelt');
                const began = Date.now();
                const result = await hl.untrusted('/usr/bin/perl', [path.join(life, 'left.pl'), '127.0.0.1', String(farPort), life], {
                  cwd: life, scratch: path.join(box, 'scratch'), network: true, writable: [life], drainMs: 300,
                });
                const resumed = Date.now();
                assert.strictEqual(result.code, 0, result.stderr);
                assert.strictEqual(result.stdout, 'tunnel open\n', 'the command made its connection, and what it wrote is kept');
                assert(resumed - began < 3000, `the helper goes on when the command exits, not when its output is let go of (${resumed - began} ms)`);
                assert(cuts.length === 1 && cuts[0] <= resumed, 'and by then the tunnel is cut');
                // What the program left behind found out: its tunnel ended, and a new one is
                // refused, with the password that opened the first.
                for (let i = 0; i < 100 && !fs.existsSync(path.join(life, 'again.done')); i++) await sleep(50);
                // (Should it not have got that far: what it did, by its own account, and whether it is still there.)
                const account = () => `at ${(Date.now() / 1000).toFixed(3)}, having gone on at ${(resumed / 1000).toFixed(3)}: files ${fs.readdirSync(life).join(' ')}; its account: ${fs.existsSync(path.join(life, 'trace')) ? fs.readFileSync(path.join(life, 'trace'), 'utf8').trim().split('\n').join(' | ') : 'none'}; running: ${spawnSync('/bin/ps', ['-axo', 'pid,pgid,stat,etime,command'], { encoding: 'utf8' }).stdout.split('\n').filter((line) => line.includes(path.join(life, 'left.pl'))).join(' | ') || 'no'}`;
                assert(fs.existsSync(path.join(life, 'cut.done')) && fs.existsSync(path.join(life, 'again.done')), `the program left running did not get as far as asking the proxy again within five seconds (${account()})`);
                assert.match(fs.readFileSync(path.join(life, 'cut.done'), 'utf8'), /^(end:0|reset)$/, 'the program left running lost its connection');
                // (`0502`: a password is wanted. `0101`: not that one.)
                assert.strictEqual(fs.readFileSync(path.join(life, 'again.done'), 'utf8'), '05020101', 'and gets no other');
                assert(lines.some((line) => /outside the step/.test(line)), 'which the helper notes');
                // What a step asked for and was refused, as the helper's log and the error for
                // the extension have it: where, and why, and none of the rest.
                lines.length = 0;
                const refusedStep = await hl.untrusted('/usr/bin/curl', ['-sS', '-m', '5', '-f', 'http://deploy:SYNTHETIC-SECRET-8@example.com/x?token=SYNTHETIC-SECRET-9'], {
                  cwd: life, scratch: path.join(box, 'scratch'), network: true, writable: [life],
                });
                assert.notStrictEqual(refusedStep.code, 0);
                const hint = helper.fetchHint(refusedStep);
                assert(hint.includes('refused: example.com:80 (only port 443 (https) is fetched).') && lines.some((line) => line.includes('a connection to example.com:80, which was refused')), `${hint}\n${lines.join('\n')}`);
                assert(!/SYNTHETIC|deploy|token/.test(hint + lines.join('\n')), `${hint}\n${lines.join('\n')}`);
                // A step that takes longer than it may is stopped, and its network with it.
                const slow = await hl.untrusted('/bin/sh', ['-c', 'sleep 30'], { cwd: life, scratch: path.join(box, 'scratch'), network: true, writable: [life], timeoutMs: 400 });
                assert(slow.timedOut === true && slow.fetchLimited === true, JSON.stringify(slow));
                // A step without the network is no different in what it leaves running: that is
                // stopped with it (it could otherwise go on in the copy while later steps run).
                const alive = (pid) => { try { process.kill(pid, 0); return true; } catch { return false; } };
                const stays = Number((await hl.untrusted('/bin/sh', ['-c', 'sleep 60 > /dev/null 2>&1 & echo $!'], { cwd: life, scratch: path.join(box, 'scratch'), writable: [life] })).stdout);
                try {
                  assert(stays > 0, 'the step ran, and said what it left');
                  for (let i = 0; i < 40 && alive(stays); i++) await new Promise((resolve) => setTimeout(resolve, 25));
                  assert(!alive(stays), 'a program left running by a step without the network is stopped with it');
                } finally {
                  if (stays > 0) { try { process.kill(stays, 'SIGKILL'); } catch { /* stopped, as it should be */ } }
                }
                // With a git too old for the socket, the helper's steps go through the proxy
                // on a port (`proxyTcp` asks for that here, whatever git there is).
                const onPortLines = [];
                const hp = helper.createHelper({ cacheDir: path.join(root, 'cache-life-port'), log: (line) => onPortLines.push(line), proxyTcp: true, proxyPortFallback: true });
                try {
                  const viaPort = await hp.untrusted('/usr/bin/curl', ['-sS', '-m', '5', '-f', 'https://127.0.0.1/'], { cwd: life, scratch: path.join(box, 'scratch-port'), network: true, writable: [life] });
                  assert(viaPort.code === 97 && helper.fetchHint(viaPort).includes('refused: 127.0.0.1:443 (127.0.0.1 is this machine (loopback)).'), `${viaPort.code} ${viaPort.stderr} ${helper.fetchHint(viaPort)}`);
                } finally {
                  hp.shutdown();
                }
                // The helper stops, and the program it could not find is still there. What
                // its sandbox lets it connect to is a path where nothing is any more.
                assert(!fs.existsSync(path.join(life, 'after.done')), 'the program left running is still running');
                hl.shutdown();
                fs.writeFileSync(path.join(life, 'stopped'), '');
                for (let i = 0; i < 100 && !fs.existsSync(path.join(life, 'after.done')); i++) await sleep(50);
                assert.strictEqual(fs.readFileSync(path.join(life, 'after.done'), 'utf8'), 'nothing', 'after the helper has stopped, the program left running reaches nothing');
              } finally {
                hl.shutdown();
                far.close();
              }
            } finally {
              other.kill('SIGKILL');
              terminal.kill('SIGKILL');
            }
          }
        } finally {
          fs.rmSync(box, { recursive: true, force: true });
        }
      }

      // What is the user's is not read wherever it is kept, not only in the home and temporary
      // folders: a checkout or settings under `/opt`, `/usr/local` or another folder of the
      // machine are as private. Tried on notes made for the purpose in the two folders outside
      // those that anyone may write to, `/Library/Caches` and `/Users/Shared`. (A note says
      // nothing, and goes again.)
      // (Each way this can come to nothing is said, or is a failure where the sandbox is
      // required: see `sandboxCheck`. Not being on macOS was said above.)
      const shared = [];
      if (process.platform === 'darwin' && fs.existsSync('/usr/bin/sandbox-exec')) {
        for (const place of ['/Library/Caches', '/Users/Shared']) {
          try { shared.push(fs.mkdtempSync(path.join(place, 'lean-lens-test-'))); } catch { /* not on this machine */ }
        }
        sandboxCheck(shared.length > 0, 'no note could be made in /Library/Caches or /Users/Shared, so that the macOS sandbox keeps files outside the home folder unread was not checked');
      }
      if (shared.length) {
        const reads = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), 'lean-lens-reads-')));
        const pathBefore = process.env.PATH;
        try {
          const notes = shared.map((dir) => path.join(dir, 'note.txt'));
          for (const note of notes) {
            fs.writeFileSync(note, 'lean-lens-test-note\n');
            assert.strictEqual(spawnSync('/bin/cat', [note], { encoding: 'utf8' }).stdout, 'lean-lens-test-note\n', 'outside the sandbox it is read');
          }
          const told = (text) => text.includes('lean-lens-test-note') || text.includes('note.txt') || shared.some((dir) => text.includes(path.basename(dir)));
          // The profile itself, as the main steps get it and as the step that fetches does.
          const job = path.join(reads, 'job');
          fs.mkdirSync(job);
          fs.writeFileSync(path.join(job, 'own.txt'), 'own');
          notes.forEach((note, index) => fs.symlinkSync(note, path.join(job, `link-${index}`)));
          let confines = false;
          for (const [step, profile] of [['main', helper.seatbeltProfile({ writable: [job] })], ['fetching', helper.seatbeltProfile({ writable: [job], proxySocket: '/private/tmp/lean-lens-none/proxy' })]]) {
            const sb = (...command) => spawnSync('/usr/bin/sandbox-exec', ['-p', profile, ...command], { cwd: job, encoding: 'utf8' });
            // (It does not start when the tests themselves run in a sandbox.)
            const starts = sb('/usr/bin/true');
            if (!sandboxCheck(starts.status === 0, `the macOS sandbox did not start with the profile of the ${step} step, so that it keeps files outside the home folder unread was not checked`, `sandbox-exec exited with ${starts.status}`)) continue;
            confines = true;
            assert.strictEqual(sb('/bin/cat', path.join(job, 'own.txt')).stdout, 'own', `${step}: its own files are read`);
            assert.strictEqual(sb('/bin/sh', '-c', 'date > /dev/null && head -c 1 /private/etc/ssl/cert.pem > /dev/null').status, 0, `${step}: the system's files too`);
            // Of `/private/etc/ssl`, those two files and no other, nor a list of what is there.
            assert.strictEqual(sb('/bin/sh', '-c', 'head -c 1 /private/etc/ssl/openssl.cnf > /dev/null').status, 0, `${step}: OpenSSL's settings`);
            assert.notStrictEqual(sb('/bin/ls', '/private/etc/ssl').status, 0, `${step}: /private/etc/ssl is not listed`);
            if (fs.existsSync('/private/etc/ssl/x509v3.cnf')) assert.notStrictEqual(sb('/bin/cat', '/private/etc/ssl/x509v3.cnf').status, 0, `${step}: nor another file there read`);
            // A note: by its name, by the name the disk has for it, through a link, and by `..`.
            for (const [index, note] of notes.entries()) {
              for (const target of [note, `/System/Volumes/Data${note}`, path.join(job, `link-${index}`), `/usr/bin/../..${note}`]) {
                const read = sb('/bin/cat', target);
                assert(read.status !== 0 && !told(read.stdout), `${step}: ${target} is not read`);
              }
              const dir = path.dirname(note);
              for (const folder of [dir, `/System/Volumes/Data${dir}`, path.dirname(dir), '/System/Volumes/Data']) {
                const listed = sb('/bin/ls', '-a', folder);
                assert(listed.status !== 0 && !told(listed.stdout), `${step}: ${folder} is not listed`);
              }
              assert.notStrictEqual(sb('/usr/bin/stat', note).status, 0, `${step}: nor is the note seen to be there`);
              assert.notStrictEqual(sb('/bin/cp', note, path.join(job, 'copied')).status, 0, `${step}: nor copied`);
            }
            // The folders where such things are kept, on a machine that has them.
            for (const dir of ['/opt', '/opt/homebrew', '/usr/local', '/usr/local/bin', '/Applications', '/Library', '/Library/Preferences', '/private/etc', '/private/var', '/Users', '/Volumes', os.homedir()].filter((dir) => fs.existsSync(dir))) {
              assert.notStrictEqual(sb('/bin/ls', dir).status, 0, `${step}: ${dir} is not listed`);
            }
          }
          // And through the helper: a whole run, with a `lake` that tries to read the note and
          // writes down how that went, at each step it is called for. (No Lean is needed: the
          // steps only have to run. `elan`, asked where `lake` is, names this one.)
          if (confines && sandboxCheck(spawnSync('git', ['--version']).status === 0, 'git is missing, so a whole run of the helper that tries to read files outside the home folder was not checked')) {
            const git = (cwd, ...args) => {
              const result = spawnSync('git', ['-c', 'user.name=t', '-c', 'user.email=t@example.invalid', '-c', 'commit.gpgsign=false', '-c', 'init.defaultBranch=main', ...args], { cwd, encoding: 'utf8' });
              assert.strictEqual(result.status, 0, result.stderr);
              return result.stdout.trim();
            };
            const script = (file, lines) => { fs.mkdirSync(path.dirname(file), { recursive: true }); fs.writeFileSync(file, `#!/bin/sh\n${lines.join('\n')}\n`, { mode: 0o755 }); };
            const lake = path.join(reads, 'toolchain', 'bin', 'lake');
            // (A Lean installation has its `lib/lean` beside `bin`; the helper takes no other.)
            fs.mkdirSync(path.join(reads, 'toolchain', 'lib', 'lean'), { recursive: true });
            script(lake, [
              'if [ -n "$HTTPS_PROXY" ]; then step=fetching; else step=main; fi',
              `{ cat lean-toolchain; echo "own:$?"; for dir in ${shared.map((dir) => `'${dir}'`).join(' ')}; do`,
              '  cat "$dir/note.txt"; echo "cat:$?"; cat "/System/Volumes/Data$dir/note.txt"; echo "disk:$?"; ls -a "$dir"; echo "ls:$?"; ls -a "$(dirname "$dir")"; echo "above:$?"',
              'done; } > "probe-$step.txt" 2>/dev/null',
              'case "$1 $2" in',
              '  "build subverso-extract-mod") mkdir -p .lake/build/bin && echo "#!/bin/sh" > .lake/build/bin/subverso-extract-mod;;',
              '  "env true"|"env printenv") ;;',
              '  *) exit 1;;', // (elaborating: there is no Lean)
              'esac',
            ]);
            script(path.join(reads, 'bin', 'elan'), ['case "$1 $2" in', '  "toolchain list") echo probe-toolchain;;', `  "which lake") echo '${lake}';;`, '  *) exit 1;;', 'esac']);
            const origin = path.join(reads, 'origin');
            fs.mkdirSync(origin);
            git(origin, 'init', '--quiet');
            fs.writeFileSync(path.join(origin, 'lakefile.toml'), 'name = "probe"\n');
            fs.writeFileSync(path.join(origin, 'lean-toolchain'), 'probe-toolchain\n');
            fs.writeFileSync(path.join(origin, 'A.lean'), 'def a := 1\n');
            git(origin, 'add', '.');
            git(origin, 'commit', '--quiet', '-m', 'one');
            const commit = git(origin, 'rev-parse', 'HEAD');
            fs.mkdirSync(path.join(reads, 'remotes', 'o'), { recursive: true });
            git(reads, 'clone', '--quiet', '--bare', origin, path.join(reads, 'remotes', 'o', 'probe.git'));
            const cache = path.join(reads, 'cache');
            process.env.PATH = `${path.join(reads, 'bin')}${path.delimiter}${pathBefore}`;
            // (The extractor's source is cloned from this same repository: any one will do.)
            const hp = helper.createHelper({ cacheDir: cache, cloneBase: pathToFileURL(path.join(reads, 'remotes')).href, subverso: origin, subversoRev: commit, keepBuilds: true, log: () => {} });
            try {
              assert.strictEqual(await hp.sandbox(), 'seatbelt');
              hp.allow('o/probe');
              hp.start({ repo: 'o/probe', sha: commit, pr: null, paths: ['A.lean'] });
              while (hp.status('o/probe', commit).state === 'pending') await tick(20);
              await hp.idle();
              assert.strictEqual(hp.fileState('o/probe', commit, 'A.lean').error.split(':')[0], 'Lean could not process the file', 'the run went through every step');
              const copies = path.join(cache, 'repos', 'o', 'probe');
              const copy = path.join(copies, fs.readdirSync(copies)[0]);
              for (const step of ['fetching', 'main']) {
                const found = fs.readFileSync(path.join(copy, `probe-${step}.txt`), 'utf8');
                assert(found.startsWith('probe-toolchain\nown:0\n'), `${step}: the project's own files are read: ${found}`);
                assert(!told(found), `${step}: no note is read or listed: ${found}`);
                assert(new RegExp(`^probe-toolchain\\nown:0\\n(cat:[1-9]\\d*\\ndisk:[1-9]\\d*\\nls:[1-9]\\d*\\nabove:[1-9]\\d*\\n){${shared.length}}$`).test(found), `${step}: each try was refused: ${found}`);
              }
            } finally {
              hp.shutdown();
            }
          }
        } finally {
          process.env.PATH = pathBefore;
          for (const dir of shared) fs.rmSync(dir, { recursive: true, force: true });
          fs.rmSync(reads, { recursive: true, force: true });
        }
      }

      const h = helper.createHelper({ cacheDir: path.join(root, 'cache'), log: () => {} });
      assert(['seatbelt', 'bwrap', 'none'].includes(await h.sandbox()), 'the sandbox is on wherever the system has one');
      // The helper's own check, which decides whether it runs anything: where the sandbox is
      // required, it has to find the one this system should have.
      const expected = { darwin: 'seatbelt', linux: 'bwrap' }[process.platform];
      sandboxCheck((await h.sandbox()) === expected, `the helper found no working sandbox on this system (it would refuse every run)`, `its check answered ${await h.sandbox()}, not ${expected || 'a sandbox: there is none for this system'}`);
      assert.strictEqual(await helper.createHelper({ cacheDir: path.join(root, 'cache'), log: () => {}, sandbox: false }).sandbox(), 'off');
      const sha = '1adf3d0cad950f5a9059596b4df342c38aae8353';
      const ask = (method, url, body) => { const r = h.handle(method, url, body); return { status: r.status, body: JSON.parse(r.body) }; };
      assert(h.config.token.length >= 20, 'a token is made on first run');
      assert.strictEqual(helper.createHelper({ cacheDir: path.join(root, 'cache'), log: () => {} }).config.token, h.config.token, 'and kept');
      // The settings are shared by every helper and command on a cache folder, and each change
      // is made to the file as it is then (see also test/settings_scenarios.mjs). A helper
      // serving the extension has a repository linked; a command run beside it restricts the
      // link to its commits (`--commits-only --link`) and ends. The helper then allows another
      // repository: the restriction stays, for the next helper started too. And the helper,
      // which read the settings before the command ran, reads the link again for each run.
      {
        const sharedCache = path.join(root, 'cache-shared');
        const checkout = path.join(root, 'checkout-shared');
        fs.mkdirSync(path.join(checkout, '.git'), { recursive: true });
        const onDisk = () => JSON.parse(fs.readFileSync(path.join(sharedCache, 'config.json'), 'utf8'));
        const serving = helper.createHelper({ cacheDir: sharedCache, log: () => {}, sandbox: false });
        serving.link('o/linked', checkout);
        assert.deepStrictEqual(onDisk().links, { 'o/linked': { path: checkout, mode: 'builds' } }, 'a link is one record: the checkout and the mode');
        const oneOff = helper.createHelper({ cacheDir: sharedCache, log: () => {}, sandbox: false, linkedBuilds: false });
        oneOff.link('o/linked', checkout);
        oneOff.shutdown();
        assert.deepStrictEqual(onDisk().links['o/linked'], { path: checkout, mode: 'commits-only' });
        serving.allow('o/other');
        assert.deepStrictEqual(onDisk().links['o/linked'], { path: checkout, mode: 'commits-only' }, 'allowing another repository keeps the restriction');
        assert.deepStrictEqual(onDisk().allow, ['o/other']);
        const next = helper.createHelper({ cacheDir: sharedCache, log: () => {}, sandbox: false });
        assert.deepStrictEqual(next.config.links['o/linked'].mode, 'commits-only', 'and a helper started next reads it');
        assert.strictEqual(next.sharesBuilds('o/linked'), false);
        assert.deepStrictEqual(next.currentLink('o/linked'), { path: checkout, mode: 'commits-only' });
        // The running helper, without writing anything in between: lifted, then restricted again.
        next.link('o/linked', checkout);
        assert.strictEqual(serving.sharesBuilds('o/linked'), true, 'lifted by linking again without --commits-only');
        helper.createHelper({ cacheDir: sharedCache, log: () => {}, sandbox: false, linkedBuilds: false }).shutdown();
        assert.strictEqual(serving.sharesBuilds('o/linked'), false, 'restricted by a start with --commits-only');
        next.shutdown();
        // The same holds for every setting: each change is made to what the file has then, and
        // nothing else of it is touched. (Here a remembered codespace and a set-aside one, as
        // `codespaces --delete` and a run would change them.)
        serving.updateConfig((settings) => {
          settings.codespaces = { 'o/a': { name: 'a-1', token: 't', confined: true }, 'o/b': { name: 'b-1', token: 't', confined: true } };
          settings.retired = [{ name: 'old-1', repo: 'o/a' }];
        });
        serving.allow('o/third');
        const command = helper.createHelper({ cacheDir: sharedCache, log: () => {}, sandbox: false });
        command.updateConfig((settings) => {
          delete settings.codespaces['o/a'];
          settings.retired = [];
          settings.toolchains.push('leanprover/lean4:v4.0.0');
        });
        serving.updateConfig((settings) => { settings.codespaces['o/c'] = { name: 'c-1', token: 't', confined: true }; });
        serving.allow('o/fourth');
        command.allow('o/fifth');
        const settled = onDisk();
        assert.deepStrictEqual(Object.keys(settled.codespaces).sort(), ['o/b', 'o/c'], JSON.stringify(settled.codespaces));
        assert.deepStrictEqual(settled.retired, []);
        assert.deepStrictEqual(settled.toolchains, ['leanprover/lean4:v4.0.0']);
        assert.deepStrictEqual(settled.allow, ['o/other', 'o/third', 'o/fourth', 'o/fifth']);
        assert.deepStrictEqual(settled.links['o/linked'].mode, 'commits-only');
        assert.strictEqual(settled.token, serving.config.token, 'one token for all of them');
        assert.deepStrictEqual(Object.keys(command.config.codespaces).sort(), ['o/b', 'o/c'], 'and each holds what the others wrote, once it has written');
        assert.throws(() => serving.updateConfig((settings) => { settings.allow.push('o/never'); throw new Error('changed its mind'); }), /changed its mind/);
        assert(!onDisk().allow.includes('o/never') && !serving.config.allow.includes('o/never'), 'a change that fails midway is not made');
        serving.shutdown();
        command.shutdown();
        // Settings written by an earlier version (`links` a map of paths, `commitsOnly` beside
        // it) are read as they were meant, and written in the one form at the next change.
        const oldForm = path.join(root, 'cache-old-form');
        fs.mkdirSync(oldForm);
        fs.writeFileSync(path.join(oldForm, 'config.json'), JSON.stringify({ token: 'a-token-of-twenty-characters', allow: [], links: { 'o/a': checkout, 'o/b': checkout }, commitsOnly: ['o/b'] }));
        const reader = helper.createHelper({ cacheDir: oldForm, log: () => {}, sandbox: false });
        assert.deepStrictEqual([reader.sharesBuilds('o/a'), reader.sharesBuilds('o/b')], [true, false]);
        const rewritten = JSON.parse(fs.readFileSync(path.join(oldForm, 'config.json'), 'utf8'));
        assert.deepStrictEqual(rewritten.links, { 'o/a': { path: checkout, mode: 'builds' }, 'o/b': { path: checkout, mode: 'commits-only' } });
        assert(!('commitsOnly' in rewritten) && rewritten.token === 'a-token-of-twenty-characters');
        reader.shutdown();
        // A lock whose owner has ended does not hold anything up (one whose owner lives does: see
        // test/settings_scenarios.mjs); and no write leaves anything beside the settings.
        const lock = path.join(sharedCache, 'config.json.lock');
        fs.writeFileSync(lock, `${spawnSync(process.execPath, ['-e', '']).pid} left`);
        helper.createHelper({ cacheDir: sharedCache, log: () => {}, sandbox: false }).allow('o/after-dead');
        fs.writeFileSync(lock, JSON.stringify({ pid: spawnSync(process.execPath, ['-e', '']).pid, owner: 'gone' }));
        helper.createHelper({ cacheDir: sharedCache, log: () => {}, sandbox: false }).allow('o/after-gone');
        assert.deepStrictEqual(onDisk().allow.slice(-2), ['o/after-dead', 'o/after-gone']);
        assert.deepStrictEqual(fs.readdirSync(sharedCache).filter((name) => name.startsWith('config.json')), ['config.json'], 'no lock or temporary file is left');
        assert.strictEqual(fs.statSync(path.join(sharedCache, 'config.json')).mode & 0o777, 0o600);
        // Processes writing at once lose nothing of each other's.
        const writers = Array.from({ length: 4 }, (_, n) => new Promise((resolve) => {
          const child = require('child_process').spawn(process.execPath, ['--input-type=module', '-e', `
            const helper = await import(${JSON.stringify(pathToFileURL(path.join(helperDir, 'lean-lens-helper.mjs')).href)});
            const made = helper.createHelper({ cacheDir: ${JSON.stringify(sharedCache)}, log: () => {}, sandbox: false });
            for (let i = 0; i < 25; i++) made.allow('w${n}/r' + i);
            made.shutdown();
            process.exit(0);
          `], { stdio: ['ignore', 'ignore', 'pipe'] });
          let err = '';
          child.stderr.on('data', (chunk) => { err += chunk; });
          child.on('exit', (code) => resolve({ code, err }));
        }));
        for (const { code, err } of await Promise.all(writers)) assert.strictEqual(code, 0, err);
        const allowed = new Set(onDisk().allow);
        for (let n = 0; n < 4; n++) for (let i = 0; i < 25; i++) assert(allowed.has(`w${n}/r${i}`), `w${n}/r${i} was kept`);
      }
      // The cases a review of the settings' handling found: a running helper takes a link changed
      // beside it as it is now, path and mode together; an explicit restriction holds; a change
      // that cannot be saved changes nothing; an unreadable file is an error and is left as it is;
      // the lock is its living owner's.
      {
        const { run: settingsScenarios } = await import(pathToFileURL(path.join(__dirname, 'settings_scenarios.mjs')).href);
        const failed = await settingsScenarios({ helperDir });
        assert.deepStrictEqual(failed, [], failed.join('\n'));
      }
      assert.strictEqual(ask('GET', '/status').body.format, DATA_FORMAT_VERSION);
      assert.strictEqual(ask('GET', '/status').body.sandbox, await h.sandbox());
      // A repository that was not allowed is never touched.
      const refused = ask('POST', '/v2/run', { repo: 'o/r', sha, paths: ['A.lean'] });
      assert.strictEqual(refused.status, 403);
      assert.strictEqual(refused.body.state, 'not_allowed');
      assert.strictEqual(ask('POST', '/file', { repo: 'o/r', sha, path: 'A.lean' }).body.state, 'not_allowed');
      // What changes something is asked for at a route a helper of version 1 does not have
      // (`/v2/…`), and only there: the old routes are gone.
      assert.strictEqual(ask('POST', '/allow', { repo: 'o/r' }).status, 404);
      assert.strictEqual(ask('POST', '/file', { repo: 'o/r', sha, path: 'A.lean' }).body.state, 'not_allowed', 'nothing was allowed at the old route');
      assert.strictEqual(ask('POST', '/v2/allow', { repo: 'o/r' }).body.ok, true);
      assert.strictEqual(ask('POST', '/file', { repo: 'o/r', sha, path: 'A.lean' }).body.state, 'missing');
      assert.strictEqual(ask('POST', '/run', { repo: 'o/r', sha, paths: ['A.lean'] }).status, 404);
      assert.strictEqual(ask('GET', `/job?repo=o/r&sha=${sha}`).body.state, 'idle', 'nor started at the old one');
      assert.strictEqual(ask('GET', `/job?repo=o/r&sha=${sha}`).body.state, 'idle');
      assert.strictEqual(ask('POST', '/file', { repo: 'o/r', sha: 'main', path: 'A.lean' }).status, 400);
      assert.strictEqual(ask('POST', '/file', { repo: 'o/r', sha, path: '../../etc/passwd.lean' }).status, 400);
      assert.strictEqual(ask('POST', '/v2/run', { repo: 'o/r', sha, paths: ['A.lean', '/etc/x.lean'] }).status, 400);
      assert.strictEqual(ask('POST', '/v2/allow', { repo: '../..' }).status, 400);
      // Once Lean has run, the file's data is served from disk.
      // (Not from where earlier versions kept results, one per commit whichever copy made it:
      // another pull request's code could have shaped those.)
      const results = (cache) => path.join(cache, 'data', `v${DATA_FORMAT_VERSION}-contexts`, 'o', 'r');
      const keep = (target, value) => { fs.mkdirSync(path.dirname(target), { recursive: true }); fs.writeFileSync(target, JSON.stringify(value)); };
      const old = path.join(root, 'cache', 'data', `v${DATA_FORMAT_VERSION}`, 'o', 'r', sha, 'Sample.lean.json');
      keep(old, data);
      assert.strictEqual(ask('POST', '/file', { repo: 'o/r', sha, path: 'Sample.lean' }).body.state, 'missing', 'a result of an earlier version is not served');
      assert.strictEqual(ask('POST', '/file', { repo: 'o/r', sha, pr: 7, side: 'head', path: 'Sample.lean' }).body.state, 'missing', 'on no side of any pull request');
      assert.strictEqual(h.fileState('o/r', sha, 'Sample.lean').state, 'missing');
      assert(fs.existsSync(old), 'it is left where it is');
      keep(path.join(results(path.join(root, 'cache')), 'commit', sha, 'Sample.lean.json'), data);
      const ready = ask('POST', '/file', { repo: 'o/r', sha, path: 'Sample.lean' });
      // Every answer says which helper gives it, a refusal too: the extension uses none that
      // does not (below), and so tells this helper's refusals from an older one's.
      assert.strictEqual(helper.HELPER_VERSION, 2);
      for (const answer of [ready, ask('GET', '/status'), ask('POST', '/v2/allow', { repo: 'o/r' }), ask('GET', `/job?repo=o/r&sha=${sha}`), ask('POST', '/file', { repo: 'o/r', sha, path: 'A.lean' })]) {
        assert.strictEqual(answer.status === 200 && answer.body.helper, 2, JSON.stringify(answer.body).slice(0, 80));
      }
      for (const [answer, status] of [[ask('POST', '/v2/run', { repo: 'o/elsewhere', sha, paths: ['A.lean'] }), 403], [ask('POST', '/file', { repo: 'o/r', sha: 'main', path: 'A.lean' }), 400], [ask('POST', '/run', { repo: 'o/r', sha, paths: ['A.lean'] }), 404]]) {
        assert.strictEqual(answer.status, status);
        assert.strictEqual(answer.body.helper, 2, JSON.stringify(answer.body));
      }
      assert.strictEqual(ask('GET', '/status').body.version, 2);
      assert.strictEqual(ready.body.state, 'ready');
      assert.strictEqual(ready.body.data.hovers.length, data.hovers.length);
      // Results are kept by where the commit is read as well. What ran for the commit alone is
      // good wherever the commit is shown; what ran among a pull request's own commits is shown
      // on that pull request only, and to no other reader of the same commit.
      for (const at of [{ pr: 7, side: 'head' }, { pr: 7, side: 'base' }, { pr: 8, side: 'head' }, { pr: 7 }, { pr: 7, side: 'sideways' }]) {
        assert.strictEqual(ask('POST', '/file', Object.assign({ repo: 'o/r', sha, path: 'Sample.lean' }, at)).body.state, 'ready', `the commit's own result, for ${JSON.stringify(at)}`);
      }
      keep(path.join(results(path.join(root, 'cache')), 'pr-7', sha, 'Seven.lean.json'), Object.assign({}, data, { lean: 'from #7' }));
      const seven = ask('POST', '/file', { repo: 'o/r', sha, pr: 7, side: 'head', path: 'Seven.lean' });
      assert.strictEqual(seven.body.state, 'ready');
      assert.strictEqual(seven.body.data.lean, 'from #7');
      assert.strictEqual(ask('POST', '/file', { repo: 'o/r', sha, pr: '7', side: 'head', path: 'Seven.lean' }).body.state, 'ready', 'the number may come as text');
      for (const at of [{}, { pr: 8, side: 'head' }, { pr: 7, side: 'base' }, { pr: 7 }, { pr: 7, side: 'sideways' }, { pr: -7, side: 'head' }, { pr: 7.5, side: 'head' }, { pr: 'x', side: 'head' }, { side: 'head' }]) {
        assert.strictEqual(ask('POST', '/file', Object.assign({ repo: 'o/r', sha, path: 'Seven.lean' }, at)).body.state, 'missing', `pull request 7's result is not for ${JSON.stringify(at)}`);
      }
      assert.strictEqual(h.fileState('o/r', sha, 'Seven.lean', { pr: 7, side: 'head' }).state, 'ready');
      assert.strictEqual(h.fileState('o/r', sha, 'Seven.lean', { pr: 8, side: 'head' }).state, 'missing');
      assert.strictEqual(h.fileState('o/r', sha, 'Seven.lean').state, 'missing');
      // With both, the commit's own is the one shown.
      keep(path.join(results(path.join(root, 'cache')), 'pr-7', sha, 'Sample.lean.json'), Object.assign({}, data, { lean: 'from #7' }));
      assert.notStrictEqual(ask('POST', '/file', { repo: 'o/r', sha, pr: 7, side: 'head', path: 'Sample.lean' }).body.data.lean, 'from #7');
      assert.strictEqual(ask('GET', `/job?repo=o/r&sha=${sha}&pr=7&side=head`).body.state, 'idle');

      // Started through a link to its folder (as `/var` is on macOS), the helper still runs.
      fs.symlinkSync(helperDir, path.join(root, 'linked-helper'));
      const viaLink = spawnSync(process.execPath, [path.join(root, 'linked-helper', 'lean-lens-helper.mjs'), '--help'], { encoding: 'utf8' });
      assert(viaLink.stdout.includes('Lean Lens helper'), `the helper said nothing: ${viaLink.stderr}`);

      // Its port taken: it says by what, and what to do about it.
      {
        const { spawn } = require('child_process');
        const helperFile = path.join(helperDir, 'lean-lens-helper.mjs');
        const freePort = () => new Promise((resolve) => {
          const probe = require('net').createServer();
          probe.listen(0, '127.0.0.1', () => { const { port } = probe.address(); probe.close(() => resolve(port)); });
        });
        // `run` ends by saying how each file went, and a file's name is whatever the command was
        // given (git allows control characters in one): the whole line is printed as plain text,
        // the name as well as the error. Here the clone fails, so the run ends at once.
        const oddName = 'A\u001b[2J\rToken\u202e.lean';
        const ran = spawnSync(process.execPath, [helperFile, 'run', '--cache', path.join(root, 'cache-run'), '--no-sandbox',
          '--clone-base', path.join(root, 'nowhere'), '--repo', 'o/r', '--sha', 'b'.repeat(40), oddName, 'B.lean'], { encoding: 'utf8', timeout: 60000 });
        assert.strictEqual(ran.status, 1, `the run fails, and ends: ${ran.stdout}${ran.stderr}${ran.error || ''}`);
        assert(ran.stdout.includes('\nA\\u001b[2J\\u000dToken\\u202e.lean: error ('), `the file's name is printed as plain text: ${JSON.stringify(ran.stdout)}`);
        assert(ran.stdout.includes('\nB.lean: error ('), ran.stdout);
        assert(!/[\u0000-\u0008\u000b-\u001f\u007f-\u009f\u202e]/.test(ran.stdout + ran.stderr), `no control character reaches the terminal: ${JSON.stringify(ran.stdout + ran.stderr)}`);
        // What makes the command give up is printed the same way (here, its own refusal).
        const refused = spawnSync(process.execPath, [helperFile, '--cache', path.join(root, 'cache-run'), '--here', 'o/r\u001b[2J'], { encoding: 'utf8', timeout: 60000 });
        assert(refused.status === 1 && refused.stderr.includes('--here takes owner/repo, not o/r\\u001b[2J'), JSON.stringify(refused.stderr));
        const taken = require('net').createServer();
        await new Promise((resolve) => taken.listen(0, '127.0.0.1', resolve));
        const byOther = spawnSync(process.execPath, [helperFile, '--port', String(taken.address().port), '--cache', path.join(root, 'cache-port')], { encoding: 'utf8' });
        taken.close();
        assert(/Port \d+ is in use by another program/.test(byOther.stderr) && byOther.status === 1, byOther.stderr);
        const port = await freePort();
        const first = spawn(process.execPath, [helperFile, '--port', String(port), '--cache', path.join(root, 'cache-port')], { stdio: ['ignore', 'pipe', 'ignore'] });
        try {
          await new Promise((resolve, reject) => {
            let said = '';
            first.stdout.on('data', (chunk) => { said += chunk; if (said.includes('helper is running')) resolve(); });
            first.on('close', () => reject(new Error(`the helper did not start: ${said}`)));
          });
          const second = spawnSync(process.execPath, [helperFile, '--port', String(port), '--cache', path.join(root, 'cache-port')], { encoding: 'utf8' });
          assert(/A Lean Lens helper is already running on port \d+\. Stop that one first/.test(second.stderr), second.stderr);
          const elsewhere = spawnSync(process.execPath, [helperFile, '--port', String(port), '--cache', path.join(root, 'cache-port-2')], { encoding: 'utf8' });
          assert(/A Lean Lens helper is already running/.test(elsewhere.stderr), `also one with other settings: ${elsewhere.stderr}`);
        } finally {
          first.kill('SIGTERM');
          await new Promise((resolve) => first.on('close', resolve));
        }
      }

      // The Lean version a project pins goes to elan, outside the sandbox: a plain file naming a
      // version, never a link to some other file.
      const project = path.join(root, 'project');
      fs.mkdirSync(project);
      assert.throws(() => helper.toolchainOf(project), /no lean-toolchain file/);
      fs.writeFileSync(path.join(project, 'lean-toolchain'), 'leanprover/lean4:v4.35.0\n');
      assert.strictEqual(helper.toolchainOf(project), 'leanprover/lean4:v4.35.0');
      // Each Lean version has an extractor of its own, also versions whose names read alike.
      const rev = '892d6dc520270b5fb8c1291dd1b131e8c16255ed';
      // The folder a Lean is installed in has its `lake` in `bin` and Lean's libraries in `lib/lean`.
      {
        const at = fs.realpathSync(root);
        for (const dir of ['own/bin', 'own/lib/lean', 'bare/bin']) fs.mkdirSync(path.join(at, dir), { recursive: true });
        assert.strictEqual(helper.leanInstallation(path.join(at, 'own/bin/lake')), path.join(at, 'own'));
        assert.throws(() => helper.leanInstallation(path.join(at, 'bare/bin/lake')), /not in a Lean installation/);
        assert.throws(() => helper.leanInstallation(path.join(at, 'own/lake')), /not in a Lean installation/);
      }
      // A run may read its Lean's folder, so that folder holds a Lean and nothing else: a release
      // as elan installs it, or a build of Lean. A prefix shared with other things is refused.
      {
        const at = fs.realpathSync(root);
        const layout = (name, dirs, files = []) => {
          for (const dir of dirs) fs.mkdirSync(path.join(at, name, dir), { recursive: true });
          for (const file of files) fs.writeFileSync(path.join(at, name, file), '');
          return path.join(at, name);
        };
        helper.checkLeanLayout(layout('release', ['bin', 'lib/lean', 'lib/clang', 'include/lean', 'include/clang', 'share/lean', 'src/lean', 'LICENSES'], ['LICENSE', 'bin/lake']));
        helper.checkLeanLayout(layout('built', ['bin', 'lib/lean', 'lib/temp', 'include/lean', 'share/lean', 'CMakeFiles', 'runtime'], ['CMakeCache.txt', 'stdlib.make', 'Makefile']));
        for (const [name, dirs] of Object.entries({
          'usr-local': ['bin', 'lib/lean', 'include/lean', 'share/lean', 'share/man'],
          'dot-local': ['bin', 'lib/lean', 'share/lean', 'state'],
          homebrew: ['bin', 'lib/lean', 'include/lean', 'share/lean', 'Cellar', 'etc', 'opt', 'var'],
          headers: ['bin', 'lib/lean', 'include/lean', 'include/openssl', 'share/lean'],
        })) assert.throws(() => helper.checkLeanLayout(layout(name, dirs)), /holds other things too/, name);
        const elanHome = process.env.ELAN_HOME || path.join(os.homedir(), '.elan');
        for (const name of (fs.existsSync(path.join(elanHome, 'toolchains')) ? fs.readdirSync(path.join(elanHome, 'toolchains')) : []).slice(0, 40)) {
          const toolchain = path.join(elanHome, 'toolchains', name);
          if (fs.existsSync(path.join(toolchain, 'lib', 'lean'))) helper.checkLeanLayout(fs.realpathSync(toolchain)); // the Leans installed here pass
        }
      }
      const lean = (name, at = '/toolchains/x', files = ['bin/lean 1 2']) => ({ name, root: at, files });
      const dirFor = (toolchain, from = 'https://example.invalid/subverso') => helper.extractorFor(toolchain, from, rev).dirName;
      assert(/^leanprover_lean4_v4\.35\.0-[0-9a-f]{32}$/.test(dirFor(lean('leanprover/lean4:v4.35.0'))));
      assert.strictEqual(dirFor(lean('a/b:c')), dirFor(lean('a/b:c')));
      assert.notStrictEqual(dirFor(lean('a_b/c:d')), dirFor(lean('a/b_c:d')));
      assert.notStrictEqual(dirFor(lean('a/b:stable', '/toolchains/v1')), dirFor(lean('a/b:stable', '/toolchains/v2')));
      assert.notStrictEqual(dirFor(lean('a/b:stable', '/t', ['bin/lean 1 2'])), dirFor(lean('a/b:stable', '/t', ['bin/lean 1 3'])));
      assert.notStrictEqual(dirFor(lean('a/b:c')), dirFor(lean('a/b:c'), 'https://example.invalid/other'));
      assert.notStrictEqual(dirFor(lean('a/b:c')), helper.extractorFor(lean('a/b:c'), 'https://example.invalid/subverso', 'f'.repeat(40)).dirName);
      fs.writeFileSync(path.join(project, 'lean-toolchain'), 'v4; curl example.com\n');
      assert.throws(() => helper.toolchainOf(project), /does not name a Lean version/);
      fs.rmSync(path.join(project, 'lean-toolchain'));
      fs.writeFileSync(path.join(root, 'elsewhere.txt'), 'leanprover/lean4:v4.35.0\n');
      fs.symlinkSync(path.join(root, 'elsewhere.txt'), path.join(project, 'lean-toolchain'));
      assert.throws(() => helper.toolchainOf(project), /does not name a Lean version/, 'a link is not read');

      // --- Lean in a codespace, the parts that need none: the script that starts the helper
      // there, and the Linux sandbox it runs a pull request's code in.
      const cs = await import(pathToFileURL(path.join(helperDir, 'codespaces.mjs')).href);
      assert.strictEqual(cs.displayNameFor('seewoo5/DifferentProofs'), 'Lean Lens DifferentProofs');
      assert.strictEqual(cs.displayNameFor('o/my.repo_1-x'), 'Lean Lens my-repo_1-x', 'GitHub refuses a colon or a dot in the name');
      assert(cs.displayNameFor(`o/${'x'.repeat(80)}`).length <= 48, 'GitHub allows 48 characters');
      assert(cs.confines('seatbelt') && cs.confines('bwrap') && !cs.confines('none') && !cs.confines('off'));
      const boot = cs.bootstrapScript({ files: { 'a.mjs': "it's here" }, token: 'tok-1', repo: 'o/r', port: 6000, sandbox: false, cloneBase: 'file:///x y/' });
      assert(boot.includes(`put 'a.mjs' '${Buffer.from("it's here").toString('base64')}'`), 'the helper\'s files travel with it');
      assert(boot.includes('--port 6000') && boot.includes("--allow 'o/r'") && boot.includes('--no-sandbox') && boot.includes("--clone-base 'file:///x y/'"), boot);
      assert(boot.includes('/workspaces/r}}"') && boot.includes(`--commits-only --link 'o/r='"$CHECKOUT"`), 'it starts from the commits of the codespace\'s own checkout');
      assert(!cs.bootstrapScript({ files: {}, token: 't', repo: 'o/r' }).includes('--no-sandbox'));
      // A clone base with a user name or password is never written into the script: the
      // codespace keeps it, and the helper's command line, where its own processes read them.
      for (const base of ['https://me:secret-token@mirror.example/', 'https://secret-token@mirror.example/git/', 'ssh://me:secret-token@mirror.example/']) {
        assert(cs.carriesCredentials(base), base);
        assert.throws(() => cs.bootstrapScript({ files: {}, token: 't', repo: 'o/r', cloneBase: base }), (error) => /--clone-base with a user name or password is not given to a codespace/.test(error.message) && !error.message.includes('secret-token'), base);
      }
      for (const base of [null, 'https://mirror.example/git/', 'file:///x y/', '/srv/mirror/']) assert(!cs.carriesCredentials(base), String(base));
      assert(!cs.bootstrapScript({ files: {}, token: 't', repo: 'o/r' }).includes('--copies'));
      assert(cs.bootstrapScript({ files: {}, token: 't', repo: 'o/r', copies: '3' }).includes("--allow 'o/r' --copies 3\n"), '--copies goes along to the helper there');
      if (spawnSync('bash', ['--version']).status === 0) {
        assert.strictEqual(spawnSync('bash', ['-n'], { input: boot, encoding: 'utf8' }).status, 0, 'the script is valid bash');
      }
      assert.strictEqual(helper.bwrapArgs({ readable: ['/opt/lean'], writable: ['/c/copy'], guarded: ['/c/copy/.git'], cwd: '/c/copy', system: ['--ro-bind', '/usr', '/usr'] }).join(' '),
        '--unshare-all --die-with-parent --new-session --proc /proc --dev /dev --ro-bind /usr /usr --ro-bind /opt/lean /opt/lean --bind /c/copy /c/copy --ro-bind-try /c/copy/.git /c/copy/.git --remount-ro / --chdir /c/copy');
      assert(helper.bwrapArgs({ network: true, system: [] }).includes('--share-net'), 'the network only when asked');

      // --- Disk. Only the results stay: a repository's copy and its build go when they are not
      // in use. At start, what an earlier helper left behind is removed.
      assert.strictEqual(helper.formatBytes(10.6e9), '10.6 GB');
      assert.strictEqual(helper.formatBytes(225e6), '225 MB');
      assert.strictEqual(helper.formatBytes(412e3), '412 KB');
      const cache2 = path.join(root, 'cache2');
      const stateOf = (cache, repo) => path.join(cache, 'state', helper.sha256(repo).slice(0, 32));
      const fakeCopy = (cache, repo, owner) => {
        fs.mkdirSync(path.join(cache, 'repos', ...repo.split('/'), '.git'), { recursive: true });
        fs.writeFileSync(path.join(cache, 'repos', ...repo.split('/'), '.git', 'HEAD'), 'ref: refs/heads/main\n');
        fs.mkdirSync(stateOf(cache, repo), { recursive: true });
        if (owner) fs.writeFileSync(path.join(stateOf(cache, repo), 'owner'), `${owner}\n`);
      };
      const gone = spawnSync(process.execPath, ['-e', '']).pid; // a process that has ended
      fakeCopy(cache2, 'o/left', gone); // its helper was killed
      fakeCopy(cache2, 'o/old', null); // from a version that did not note who uses a copy
      fakeCopy(cache2, 'o/inuse', process.ppid); // a process that is running
      fs.mkdirSync(path.join(cache2, 'work', `${gone}-abc`), { recursive: true });
      fs.mkdirSync(path.join(cache2, 'work', `${process.ppid}-abc`), { recursive: true });
      fs.mkdirSync(path.join(cache2, 'home'));
      const said = [];
      const h2 = helper.createHelper({ cacheDir: cache2, log: (message) => said.push(message) });
      assert(!fs.existsSync(path.join(cache2, 'repos', 'o', 'left')) && !fs.existsSync(path.join(cache2, 'repos', 'o', 'old')), 'copies no running helper uses go at start');
      assert(!fs.existsSync(stateOf(cache2, 'o/left')), 'with what was noted about them');
      assert(fs.existsSync(path.join(cache2, 'repos', 'o', 'inuse', '.git')), 'a copy a running helper uses is left');
      assert(!fs.existsSync(path.join(cache2, 'work', `${gone}-abc`)) && fs.existsSync(path.join(cache2, 'work', `${process.ppid}-abc`)), 'scratch folders likewise');
      assert(!fs.existsSync(path.join(cache2, 'home')), 'the scratch folders of earlier versions go');
      assert(said.some((message) => message.includes('o/left') && message.includes('The results stay')), said.join('\n'));
      fakeCopy(cache2, 'o/kept', gone);
      helper.createHelper({ cacheDir: cache2, keepBuilds: true, log: () => {} });
      assert(fs.existsSync(path.join(cache2, 'repos', 'o', 'kept')), '--keep-builds removes nothing');
      assert.throws(() => helper.createHelper({ cacheDir: cache2, tidyMinutes: -1, log: () => {} }), /number of minutes/);

      // A copy that cannot be removed (here: a folder that may not be changed) does not keep the
      // helper from starting. It says so, and the next start tries again.
      if (process.getuid && process.getuid() !== 0) {
        fakeCopy(cache2, 'o/stuck', gone);
        const stuck = path.join(cache2, 'repos', 'o', 'stuck', '.git');
        fs.chmodSync(stuck, 0o555);
        const complaints = [];
        try {
          helper.createHelper({ cacheDir: cache2, log: (message) => complaints.push(message) });
          assert(complaints.some((message) => message.includes('The copy of o/stuck could not be removed now')), complaints.join('\n'));
        } finally {
          fs.chmodSync(stuck, 0o755);
        }
        helper.createHelper({ cacheDir: cache2, log: () => {} });
        assert(!fs.existsSync(path.join(cache2, 'repos', 'o', 'stuck')), 'gone at the next start');
      }

      // `clean`: everything but the settings and the results; with `results`, those too.
      fs.mkdirSync(path.join(cache2, 'extractors', 'x'), { recursive: true });
      fs.writeFileSync(path.join(cache2, 'extractors', 'x', 'subverso-extract-mod'), 'binary');
      fs.mkdirSync(path.join(cache2, 'data', 'v2'), { recursive: true });
      fs.writeFileSync(path.join(cache2, 'data', 'v2', 'r.json'), '{}');
      await assert.rejects(helper.cleanCache(cache2), /A helper is running/, 'not under a helper that is using the files');
      assert(fs.existsSync(path.join(cache2, 'repos', 'o', 'inuse')));
      const cleaned = await helper.cleanCache(cache2, { force: true });
      assert.deepStrictEqual(fs.readdirSync(cache2).sort(), ['config.json', 'data']);
      assert.strictEqual(cleaned.removed.map((entry) => entry.what).join(' | '), 'copies of repositories with their builds | SubVerso extractors | scratch files');
      assert(cleaned.bytes >= 0 && (cleaned.freed === null || cleaned.freed >= 0));
      assert.strictEqual(JSON.parse(fs.readFileSync(path.join(cache2, 'config.json'), 'utf8')).token, h2.config.token, 'the token stays');
      await helper.cleanCache(cache2, { results: true });
      assert.deepStrictEqual(fs.readdirSync(cache2), ['config.json']);
      // Builds kept in a folder of their own (--builds) are found there, at start and by `clean`.
      const builds2 = path.join(root, 'builds2');
      fakeCopy(builds2, 'o/elsewhere', gone);
      helper.createHelper({ cacheDir: cache2, buildsDir: builds2, keepBuilds: true, log: () => {} });
      assert(fs.existsSync(path.join(builds2, 'repos', 'o', 'elsewhere')) && !fs.existsSync(path.join(cache2, 'repos')));
      assert.strictEqual((await helper.cleanCache(cache2)).removed.length, 0, 'not without being told where the builds are');
      assert.strictEqual((await helper.cleanCache(cache2, { buildsDir: builds2 })).removed[0].what, 'copies of repositories with their builds');
      assert.deepStrictEqual(fs.readdirSync(builds2), []);
      fakeCopy(builds2, 'o/elsewhere', gone);
      helper.createHelper({ cacheDir: cache2, buildsDir: builds2, log: () => {} });
      assert(!fs.existsSync(path.join(builds2, 'repos', 'o', 'elsewhere')), 'a copy nobody uses goes at start, wherever builds are kept');
      assert.strictEqual((await helper.cleanCache(cache2)).removed.length, 0);
      fs.mkdirSync(path.join(cache2, 'repos', 'o'), { recursive: true });
      assert.strictEqual((await helper.cleanCache(cache2)).removed.length, 0, 'an empty folder goes without a mention');
      assert.deepStrictEqual(fs.readdirSync(cache2), ['config.json']);

      if (spawnSync('git', ['--version']).status === 0) {
        // Runs as far as git goes: a repository with one Lean file and no Lake project.
        const git = (cwd, ...args) => {
          const result = spawnSync('git', ['-c', 'user.name=t', '-c', 'user.email=t@example.invalid', '-c', 'commit.gpgsign=false', '-c', 'init.defaultBranch=main', ...args], { cwd, encoding: 'utf8' });
          assert.strictEqual(result.status, 0, result.stderr);
          return result.stdout.trim();
        };
        const origin = path.join(root, 'origin');
        fs.mkdirSync(origin);
        git(origin, 'init', '--quiet');
        fs.writeFileSync(path.join(origin, 'A.lean'), 'def a := 1\n');
        git(origin, 'add', 'A.lean');
        git(origin, 'commit', '--quiet', '-m', 'one');
        const commit = git(origin, 'rev-parse', 'HEAD');
        fs.mkdirSync(path.join(root, 'remotes', 'o'), { recursive: true });
        git(root, 'clone', '--quiet', '--bare', origin, path.join(root, 'remotes', 'o', 'r.git'));
        const cloneBase = pathToFileURL(path.join(root, 'remotes')).href;
        const cache3 = path.join(root, 'cache3');
        const copy3 = path.join(cache3, 'repos', 'o', 'r');
        // The copy itself is a folder in there, named in the helper's notes.
        // (One per context, the one used last first: `[{context, id}]`.)
        const copiesIn = (cache) => JSON.parse(fs.readFileSync(path.join(stateOf(cache, 'o/r'), 'copies.json'), 'utf8'));
        const copyIn = (cache) => path.join(cache, 'repos', 'o', 'r', copiesIn(cache)[0].id);
        const runOnce = async (options) => {
          const made = helper.createHelper(Object.assign({ cacheDir: cache3, cloneBase, log: () => {} }, options));
          made.allow('o/r');
          made.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
          while (made.status('o/r', commit).state === 'pending') await tick(20);
          assert.strictEqual(made.status('o/r', commit).state, 'done', made.status('o/r', commit).error);
          assert.strictEqual(made.fileState('o/r', commit, 'A.lean').error, 'This file is not inside a Lake project');
          await made.idle();
          return made;
        };
        // The copy stays for a while after a run, and goes when the helper stops.
        const h3 = await runOnce({});
        assert.strictEqual(fs.readFileSync(path.join(copyIn(cache3), 'A.lean'), 'utf8'), 'def a := 1\n', 'the commit is checked out in the copy');
        assert.strictEqual(fs.readFileSync(path.join(stateOf(cache3, 'o/r'), 'owner'), 'utf8').trim(), String(process.pid), 'and this helper is noted as using it');
        h3.shutdown();
        assert(!fs.existsSync(copy3) && !fs.existsSync(stateOf(cache3, 'o/r')), 'stopping removes the copy');
        assert.deepStrictEqual(fs.readdirSync(path.join(cache3, 'work')), [], 'and the scratch folders');
        // --tidy-after 0: it goes as soon as its run is over.
        const h4 = await runOnce({ tidyMinutes: 0 });
        assert(!fs.existsSync(copy3), 'removed when the run is over');
        h4.shutdown();
        // A clone base with credentials in it (`--clone-base https://<user>:<token>@host/`, a
        // private mirror): git is given them for the clone and later fetches, and the copy keeps
        // the URL without them as its `origin`. Served here over git's plain HTTP, which asks
        // for them (401) and notes whether they came.
        {
          const SECRET = 'clone-base-secret';
          const bare = path.join(root, 'remotes', 'o', 'r.git');
          const served = [];
          // (git's own server for HTTP, `git http-backend`, behind a check of the credentials.)
          const backend = path.join(spawnSync('git', ['--exec-path'], { encoding: 'utf8' }).stdout.trim(), 'git-http-backend');
          const server = require('http').createServer((request, response) => {
            const auth = request.headers.authorization;
            served.push({ url: request.url, auth: Boolean(auth) });
            if (auth !== `Basic ${Buffer.from(`me:${SECRET}`).toString('base64')}`) { response.writeHead(401, { 'WWW-Authenticate': 'Basic realm="mirror"' }); response.end(); return; }
            const url = new URL(request.url, 'http://x');
            const cgi = require('child_process').spawn(backend, [], { env: {
              GIT_PROJECT_ROOT: path.join(root, 'remotes'), GIT_HTTP_EXPORT_ALL: '1', PATH_INFO: decodeURIComponent(url.pathname), QUERY_STRING: url.search.slice(1),
              REQUEST_METHOD: request.method, CONTENT_TYPE: request.headers['content-type'] || '', REMOTE_USER: 'me', PATH: process.env.PATH,
              // (As GitHub does: a clone may leave out the files' contents, and fetch them when it checks them out.)
              GIT_CONFIG_COUNT: '1', GIT_CONFIG_KEY_0: 'uploadpack.allowFilter', GIT_CONFIG_VALUE_0: 'true',
              ...(request.headers['content-encoding'] ? { HTTP_CONTENT_ENCODING: request.headers['content-encoding'] } : {}), ...(request.headers['git-protocol'] ? { GIT_PROTOCOL: request.headers['git-protocol'] } : {}),
            } });
            request.pipe(cgi.stdin);
            const out = [];
            cgi.stdout.on('data', (chunk) => out.push(chunk));
            cgi.on('close', () => {
              const all = Buffer.concat(out);
              const split = all.indexOf('\r\n\r\n');
              const headers = {};
              let status = 200;
              for (const line of all.subarray(0, split).toString().split('\r\n')) {
                const [name, ...rest] = line.split(':');
                if (/^status$/i.test(name)) status = Number.parseInt(rest.join(':'), 10); else headers[name] = rest.join(':').trim();
              }
              response.writeHead(status, headers);
              response.end(all.subarray(split + 4));
            });
          });
          await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
          const host = `127.0.0.1:${server.address().port}`;
          const cacheAuth = path.join(root, 'cache-auth');
          const progress = [];
          // The reader's git may have a credential helper (on macOS one that keeps what works in
          // the keychain). Here it is one that notes when it is asked, in place of the user's.
          const asked = path.join(root, 'credential-helper-asked');
          const askedHelper = path.join(root, 'credential-helper');
          fs.writeFileSync(askedHelper, `#!/bin/sh\necho "$1" >> '${asked}'\ncat > /dev/null\n`, { mode: 0o755 });
          const envBefore = { count: process.env.GIT_CONFIG_COUNT, keys: [0, 1].map((i) => [process.env[`GIT_CONFIG_KEY_${i}`], process.env[`GIT_CONFIG_VALUE_${i}`]]) };
          Object.assign(process.env, { GIT_CONFIG_COUNT: '2', GIT_CONFIG_KEY_0: 'credential.helper', GIT_CONFIG_VALUE_0: '', GIT_CONFIG_KEY_1: 'credential.helper', GIT_CONFIG_VALUE_1: askedHelper });
          const authed = helper.createHelper({ cacheDir: cacheAuth, cloneBase: `http://me:${SECRET}@${host}/`, keepBuilds: true, log: (line) => progress.push(line) });
          // (Both commits on one pull request's side, so that the second is fetched into its copy.)
          const at = { pr: 7, side: 'head' };
          const authedRun = async (sha) => {
            authed.allow('o/r');
            authed.start({ repo: 'o/r', sha, paths: ['A.lean'], ...at });
            while (authed.status('o/r', sha, at).state === 'pending') await tick(20);
            assert.strictEqual(authed.status('o/r', sha, at).state, 'done', authed.status('o/r', sha, at).error);
            await authed.idle();
          };
          try {
            await authedRun(commit);
            const copyA = copyIn(cacheAuth);
            assert.strictEqual(fs.readFileSync(path.join(copyA, 'A.lean'), 'utf8'), 'def a := 1\n', 'cloned, with the credentials');
            assert(served.some((one) => one.auth), 'which git sent');
            assert.strictEqual(git(copyA, 'config', 'remote.origin.partialclonefilter'), 'blob:none', '(a copy without the files\' contents, which checking out fetched)');
            // A commit the copy does not have yet: fetched from `origin`, with them too.
            const work = path.join(root, 'auth-work');
            git(root, 'clone', '--quiet', bare, work);
            fs.writeFileSync(path.join(work, 'A.lean'), 'def a := 2\n');
            git(work, 'commit', '--quiet', '-am', 'two');
            const later = git(work, 'rev-parse', 'HEAD');
            git(work, 'push', '--quiet', 'origin', 'HEAD:main');
            await authedRun(later);
            assert.strictEqual(copyIn(cacheAuth), copyA, 'the same copy');
            assert.strictEqual(fs.readFileSync(path.join(copyA, 'A.lean'), 'utf8'), 'def a := 2\n', 'fetched');
            assert.strictEqual(git(copyA, 'remote', 'get-url', 'origin'), `http://${host}/o/r.git`, 'the copy\'s origin is the URL without them');
            const everyFile = (dir) => fs.readdirSync(dir, { withFileTypes: true }).flatMap((entry) => (entry.isDirectory()
              ? everyFile(path.join(dir, entry.name)) : [[path.join(dir, entry.name), entry.isFile() ? fs.readFileSync(path.join(dir, entry.name), 'latin1') : '']]));
            const inCopy = everyFile(copyA).filter(([, text]) => text.includes(SECRET)).map(([file]) => path.relative(copyA, file));
            assert.deepStrictEqual(inCopy, [], 'and they are nowhere in it');
            assert(!fs.existsSync(path.join(copyA, '.git', 'FETCH_HEAD')));
            assert(!progress.some((line) => line.includes(SECRET)) && progress.some((line) => line.includes(`Cloning http://${host}/o/r.git`)), 'nor in what the run says');
            assert.strictEqual(fs.existsSync(asked) ? fs.readFileSync(asked, 'utf8') : '', '', 'nor given to a credential helper, which would keep them');
          } finally {
            authed.shutdown();
            server.close();
            const restore = (name, value) => { if (value === undefined) delete process.env[name]; else process.env[name] = value; };
            restore('GIT_CONFIG_COUNT', envBefore.count);
            envBefore.keys.forEach(([key, value], i) => { restore(`GIT_CONFIG_KEY_${i}`, key); restore(`GIT_CONFIG_VALUE_${i}`, value); });
          }
          // A query or fragment in it (where a signed URL or a token goes) leaves no place for the
          // repository's path, which git puts at the end: refused as the helper starts.
          for (const base of [`https://${host}/mirror?token=${SECRET}`, `https://${host}/mirror/#${SECRET}`]) {
            assert.throws(() => helper.createHelper({ cacheDir: path.join(root, 'cache-auth-query'), cloneBase: base, log: () => {} }), /--clone-base takes a URL without a query or fragment/, base);
          }
          assert(!fs.existsSync(path.join(root, 'cache-auth-query')), 'before anything is written');
        }

        // From a linked checkout, the copy (which the project's code can read) takes only what
        // is public: the commit being read, not the checkout's other branches; its origin without
        // the token the URL carries; nothing of its build; and of its dependencies only those
        // the commit's manifest names, as far as they are what the manifest says.
        const linked = path.join(root, 'linked');
        git(root, 'clone', '--quiet', origin, linked);
        // (A token in the user part, and a signed URL's in the query.)
        git(linked, 'remote', 'set-url', 'origin', 'https://me:secret-token@example.invalid/o/r.git?X-Signature=secret-query#secret-fragment');
        git(linked, 'checkout', '--quiet', '-b', 'wip');
        fs.writeFileSync(path.join(linked, 'Secret.lean'), 'theorem unpublished : True := trivial\n');
        git(linked, 'add', 'Secret.lean');
        git(linked, 'commit', '--quiet', '-m', 'not pushed');
        const unpushed = git(linked, 'rev-parse', 'HEAD');
        git(linked, 'checkout', '--quiet', 'main');
        fs.writeFileSync(path.join(linked, 'lakefile.lean'), 'import Lake\n');
        git(linked, 'add', 'lakefile.lean');
        git(linked, 'commit', '--quiet', '-m', 'a later commit, so the one read is not the tip');
        fs.mkdirSync(path.join(linked, '.lake', 'build'), { recursive: true });
        fs.writeFileSync(path.join(linked, '.lake', 'build', 'Secret.olean'), 'built');
        // A dependency as Lake keeps it: a git checkout of its own. This one has a token in its
        // settings, a commit and an edit that were never published, and a build of that edit.
        // Beside it, a package the manifest no longer names, left from another branch.
        const MARK = 'synthetic-private-marker';
        const dep = path.join(linked, '.lake', 'packages', 'dep');
        fs.mkdirSync(dep, { recursive: true });
        git(dep, 'init', '--quiet');
        fs.writeFileSync(path.join(dep, 'Dep.lean'), 'def dep := 1\n');
        git(dep, 'add', 'Dep.lean');
        git(dep, 'commit', '--quiet', '-m', `unpublished ${MARK}`);
        git(dep, 'remote', 'add', 'origin', `https://me:${MARK}@example.invalid/o/dep.git`);
        fs.writeFileSync(path.join(dep, 'Dep.lean'), `def dep := 1 -- ${MARK}\n`);
        fs.writeFileSync(path.join(dep, 'Dep.olean'), `built from ${MARK}`);
        fs.mkdirSync(path.join(linked, '.lake', 'packages', 'stale'));
        fs.writeFileSync(path.join(linked, '.lake', 'packages', 'stale', 'Stale.lean'), `-- ${MARK}\n`);
        fs.writeFileSync(path.join(linked, 'lake-manifest.json'), JSON.stringify({ version: '1.1.0', packages: [{ name: 'dep', type: 'git', url: 'https://example.invalid/o/dep.git', rev: git(dep, 'rev-parse', 'HEAD') }] }));
        // Every file of a copy, with what it holds. (A git object is compressed, so a commit's
        // message is looked for by asking git, below.)
        const filesOf = (dir) => fs.readdirSync(dir, { withFileTypes: true }).flatMap((entry) => (entry.isDirectory()
          ? filesOf(path.join(dir, entry.name)) : [[path.join(dir, entry.name), entry.isFile() ? fs.readFileSync(path.join(dir, entry.name), 'latin1') : '']]));
        const linkedRun = async (options) => {
          const made = helper.createHelper(Object.assign({ cacheDir: cache3, cloneBase, log: () => {} }, options));
          made.link('o/r', linked);
          made.allow('o/r');
          made.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
          while (made.status('o/r', commit).state === 'pending') await tick(20);
          assert.strictEqual(made.status('o/r', commit).state, 'done', made.status('o/r', commit).error);
          return made;
        };
        // (The commit read here has no manifest, so it names no dependency to take: see below
        // for one that does.)
        const hl = await linkedRun({});
        const copyL = copyIn(cache3);
        assert(!fs.existsSync(path.join(copyL, '.lake')), 'nothing of the checkout\'s .lake: no dependency, no build');
        const taken = filesOf(copyL);
        assert.deepStrictEqual(taken.filter(([file, text]) => text.includes(MARK) || /stale|Dep\./i.test(path.relative(copyL, file))).map(([file]) => path.relative(copyL, file)), [], 'no file of a dependency, nor what one holds');
        assert(!spawnSync('git', ['-C', copyL, 'log', '--all', '--format=%B'], { encoding: 'utf8' }).stdout.includes(MARK) && !spawnSync('git', ['-C', copyL, 'config', '--list', '--local'], { encoding: 'utf8' }).stdout.includes(MARK), 'nor in the copy\'s own git');
        assert.strictEqual(spawnSync('git', ['-C', copyL, 'count-objects', '-v'], { encoding: 'utf8' }).stdout.match(/^count: (\d+)/m)[1], '3', 'one commit, its tree and its file: nothing else of any object store');
        assert.strictEqual(git(copyL, 'remote', 'get-url', 'origin'), `${cloneBase}/o/r.git`, 'the repository\'s own URL, as without a link: not the checkout\'s');
        assert(!/secret-(token|query|fragment)|example\.invalid/.test(fs.readFileSync(path.join(copyL, '.git', 'config'), 'utf8')), 'no token in the copy');
        assert.strictEqual(git(copyL, 'remote'), 'origin', 'no remote for the checkout');
        assert.notStrictEqual(spawnSync('git', ['-C', copyL, 'cat-file', '-e', `${unpushed}^{commit}`]).status, 0, 'no unpushed commit');
        assert(!fs.existsSync(path.join(copyL, '.git', 'FETCH_HEAD')), 'no note of the checkout\'s path');
        assert.strictEqual(fs.readFileSync(path.join(copyL, 'A.lean'), 'utf8'), 'def a := 1\n', 'the commit read is checked out');
        await hl.idle();
        hl.shutdown();
        assert(!fs.existsSync(copy3), 'stopping removes the copy');
        const settings3 = JSON.parse(fs.readFileSync(path.join(cache3, 'config.json'), 'utf8'));
        fs.writeFileSync(path.join(cache3, 'config.json'), JSON.stringify(Object.assign(settings3, { links: {} })));

        // --- The dependencies of a linked checkout. A package is taken, with its build, when the
        // manifest of the commit read names it at the commit it is at, and nothing in it is the
        // user's own work; with a git folder made anew. Lake fetches the others. (No Lean is
        // needed: a `lake` that only notes what it is asked stands in, as `elan` names it.)
        {
          const NOTE = 'synthetic-private-note';
          const vet = path.join(root, 'vetted');
          const script = (file, lines) => { fs.mkdirSync(path.dirname(file), { recursive: true }); fs.writeFileSync(file, `#!/bin/sh\n${lines.join('\n')}\n`, { mode: 0o755 }); };
          const lake = path.join(vet, 'toolchain', 'bin', 'lake');
          fs.mkdirSync(path.join(vet, 'toolchain', 'lib', 'lean'), { recursive: true });
          script(lake, [
            'case "$1 $2" in',
            '  "env true") echo asked > fetched.txt;;', // (the step that fetches what is missing)
            '  "build subverso-extract-mod") mkdir -p .lake/build/bin && echo "#!/bin/sh" > .lake/build/bin/subverso-extract-mod;;',
            '  "env printenv") ;;',
            '  *) exit 1;;',
            'esac',
          ]);
          script(path.join(vet, 'bin', 'elan'), ['case "$1 $2" in', '  "toolchain list") echo vet-toolchain;;', `  "which lake") echo '${lake}';;`, '  *) exit 1;;', 'esac']);
          // What each package is upstream: one commit, or two.
          const upstream = (name, commits = 1) => {
            const dir = path.join(vet, 'up', name);
            fs.mkdirSync(dir, { recursive: true });
            git(dir, 'init', '--quiet');
            fs.writeFileSync(path.join(dir, '.gitignore'), '.lake\nnotes.txt\n');
            const revs = [];
            for (let i = 0; i < commits; i++) {
              fs.writeFileSync(path.join(dir, 'Lib.lean'), `def ${name} := ${i}\n`);
              git(dir, 'add', '-A');
              git(dir, 'commit', '--quiet', '-m', `${name} ${i}`);
              revs.push(git(dir, 'rev-parse', 'HEAD'));
            }
            return revs;
          };
          const names = ['good', 'edited', 'unpublished', 'moved', 'stashed', 'elsewhere'];
          const revs = Object.fromEntries(names.map((name) => [name, upstream(name, name === 'moved' ? 2 : 1)]));
          const urlOf = (name) => `https://example.invalid/o/${name}.git`;
          const manifestOf = (some) => JSON.stringify({ version: '1.1.0', packagesDir: '.lake/packages', packages: some.map((name) => ({ name, type: 'git', url: urlOf(name), rev: revs[name][revs[name].length - 1] })) });
          // The project: its first commit depends on `good` alone, its second on all of them.
          const project = path.join(vet, 'project');
          fs.mkdirSync(project);
          git(project, 'init', '--quiet');
          fs.writeFileSync(path.join(project, 'lakefile.toml'), 'name = "v"\n');
          fs.writeFileSync(path.join(project, 'lean-toolchain'), 'vet-toolchain\n');
          fs.writeFileSync(path.join(project, 'A.lean'), 'def a := 1\n');
          fs.writeFileSync(path.join(project, '.gitignore'), '.lake\n');
          const commitWith = (some) => {
            fs.writeFileSync(path.join(project, 'lake-manifest.json'), manifestOf(some));
            git(project, 'add', '-A');
            git(project, 'commit', '--quiet', '-m', `depends on ${some.join(', ')}`);
            return git(project, 'rev-parse', 'HEAD');
          };
          const one = commitWith(['good']);
          const all = commitWith(names);
          fs.mkdirSync(path.join(vet, 'remotes', 'o'), { recursive: true });
          git(vet, 'clone', '--quiet', '--bare', project, path.join(vet, 'remotes', 'o', 'v.git'));
          // The reader's checkout, at the first commit, with every package as Lake or they left it.
          const mine = path.join(vet, 'mine');
          git(vet, 'clone', '--quiet', project, mine);
          git(mine, 'checkout', '--quiet', '--detach', one);
          const pkg = (name) => path.join(mine, '.lake', 'packages', name);
          fs.mkdirSync(path.join(mine, '.lake', 'packages'), { recursive: true });
          for (const name of names) {
            git(vet, 'clone', '--quiet', path.join(vet, 'up', name), pkg(name));
            // (The remote's URL carries a token, as one for a private fork would: in the user
            // part, or for `good` in the query too, as a signed URL does.)
            git(pkg(name), 'remote', 'set-url', 'origin', `https://me:${NOTE}@example.invalid/o/${name}.git${name === 'good' ? `?token=${NOTE}` : ''}`);
            fs.mkdirSync(path.join(pkg(name), '.lake', 'build', 'lib'), { recursive: true });
            fs.writeFileSync(path.join(pkg(name), '.lake', 'build', 'lib', 'Lib.olean'), `built ${name}`);
          }
          // `good` is as the manifest says. What is the user's own around it does not matter,
          // and does not come along: settings, a hook, an ignored file, Lake's old output folder.
          git(pkg('good'), 'config', 'credential.helper', `store --file=/${NOTE}`);
          fs.mkdirSync(path.join(pkg('good'), '.git', 'hooks'), { recursive: true });
          fs.writeFileSync(path.join(pkg('good'), '.git', 'hooks', 'post-checkout'), `#!/bin/sh\necho ${NOTE}\n`, { mode: 0o755 });
          fs.writeFileSync(path.join(pkg('good'), 'notes.txt'), NOTE);
          fs.mkdirSync(path.join(pkg('good'), 'build'));
          fs.writeFileSync(path.join(pkg('good'), 'build', 'Old.olean'), NOTE);
          // The others are not: a file edited; a commit never pushed, on a branch; another
          // commit than the manifest's; something stashed; another remote than the manifest's.
          fs.writeFileSync(path.join(pkg('edited'), 'Lib.lean'), `def edited := 0 -- ${NOTE}\n`);
          git(pkg('unpublished'), 'checkout', '--quiet', '-b', 'wip');
          fs.writeFileSync(path.join(pkg('unpublished'), 'Wip.lean'), `-- ${NOTE}\n`);
          git(pkg('unpublished'), 'add', '-A');
          git(pkg('unpublished'), 'commit', '--quiet', '-m', NOTE);
          git(pkg('unpublished'), 'checkout', '--quiet', '--detach', revs.unpublished[0]);
          git(pkg('moved'), 'checkout', '--quiet', '--detach', revs.moved[0]);
          fs.writeFileSync(path.join(pkg('stashed'), 'Lib.lean'), `def stashed := 0 -- ${NOTE}\n`);
          git(pkg('stashed'), 'stash', '--quiet');
          git(pkg('elsewhere'), 'remote', 'set-url', 'origin', 'https://example.invalid/me/private-fork.git');
          // And one that no manifest names any more.
          fs.mkdirSync(path.join(pkg('stale'), '.lake', 'build'), { recursive: true });
          fs.writeFileSync(path.join(pkg('stale'), 'Stale.lean'), `-- ${NOTE}\n`);
          const before = filesOf(mine).map(([file, text]) => `${file}\0${text}`).filter((entry) => !/\.git\/index\0/.test(entry)).sort();

          const cacheV = path.join(vet, 'cache');
          const copyOf = (sha) => path.join(cacheV, 'repos', 'o', 'v', JSON.parse(fs.readFileSync(path.join(stateOf(cacheV, 'o/v'), 'copies.json'), 'utf8')).find((copy) => copy.context === `commit:${sha}`).id);
          const said = [];
          const pathBefore = process.env.PATH;
          process.env.PATH = `${path.join(vet, 'bin')}${path.delimiter}${pathBefore}`;
          // (`relink`: false for a helper started without `--link`, which goes by the link it remembers.)
          const runAt = async (sha, options = {}, onSay = null, relink = true) => {
            said.length = 0;
            const made = helper.createHelper(Object.assign({ cacheDir: cacheV, cloneBase: pathToFileURL(path.join(vet, 'remotes')).href, subverso: project, subversoRev: one, keepBuilds: true, copies: 4, sandbox: false, log: (message) => { said.push(message); if (onSay) onSay(message); } }, options));
            if (relink) made.link('o/v', mine);
            made.allow('o/v');
            made.start({ repo: 'o/v', sha, pr: null, paths: ['A.lean'] });
            while (made.status('o/v', sha).state === 'pending') await tick(20);
            await made.idle();
            assert.strictEqual(made.fileState('o/v', sha, 'A.lean').error.split(':')[0], 'Lean could not process the file', `the run went through every step: ${JSON.stringify(made.fileState('o/v', sha, 'A.lean'))}\n${said.join('\n')}`);
            made.shutdown();
            return copyOf(sha);
          };
          try {
            // All that the commit asks for is there and as it says: taken, and nothing is fetched.
            const copyOne = await runAt(one);
            const good = path.join(copyOne, '.lake', 'packages', 'good');
            assert.deepStrictEqual(fs.readdirSync(path.join(copyOne, '.lake', 'packages')), ['good']);
            assert.strictEqual(fs.readFileSync(path.join(good, 'Lib.lean'), 'utf8'), 'def good := 0\n', 'its files, checked out');
            assert.strictEqual(fs.readFileSync(path.join(good, '.lake', 'build', 'lib', 'Lib.olean'), 'utf8'), 'built good', 'and its build');
            assert.deepStrictEqual(fs.readdirSync(good).sort(), ['.git', '.gitignore', '.lake', 'Lib.lean'], 'not what is ignored or untracked there');
            assert(!fs.existsSync(path.join(copyOne, 'fetched.txt')), 'no step with the network: there was nothing to fetch');
            // Its git folder is a new one: what Lake asks of it, and nothing of the package's own.
            assert.strictEqual(git(good, 'rev-parse', 'HEAD'), revs.good[0], 'at the manifest\'s commit');
            assert.strictEqual(git(good, 'status', '--porcelain'), '', 'as that commit has it');
            assert.strictEqual(git(good, 'config', '--local', '--list').split('\n').filter((line) => !/^core\.(repositoryformatversion|filemode|bare|logallrefupdates|ignorecase|precomposeunicode|symlinks)=/.test(line)).sort().join('\n'),
              `remote.origin.fetch=+refs/heads/*:refs/remotes/origin/*\nremote.origin.url=${urlOf('good')}`, 'its settings: the remote, without the token, and no more');
            assert.strictEqual(git(good, 'for-each-ref'), '', 'no branch, no tag, no stash');
            assert.strictEqual(spawnSync('git', ['-C', good, 'count-objects', '-v'], { encoding: 'utf8' }).stdout.match(/^count: (\d+)/m)[1], '4', 'one commit, its tree and its two files');
            for (const gone of ['hooks', 'logs', 'FETCH_HEAD', 'ORIG_HEAD', 'packed-refs']) assert(!fs.existsSync(path.join(good, '.git', gone)), `no ${gone}`);
            assert.deepStrictEqual(filesOf(copyOne).filter(([, text]) => text.includes(NOTE)).map(([file]) => path.relative(copyOne, file)), [], 'none of what was the user\'s own');
            assert(said.some((line) => line.includes('stale is not taken from the linked checkout: the manifest does not name it')), said.join('\n'));
            // Only into a copy this run has just made. In this one the project's code has run:
            // it can remove `.lake`, and leave a program behind to wait for the helper to write
            // there. Another run of the same commit takes nothing then, and says why.
            fs.rmSync(path.join(copyOne, '.lake'), { recursive: true, force: true });
            assert.strictEqual(await runAt(one), copyOne, 'the same copy');
            assert(!fs.existsSync(path.join(copyOne, '.lake', 'packages')), 'nothing is taken into a copy the project\'s code has run in');
            assert(said.some((line) => line.includes('no dependency is taken from the linked checkout: the project\'s code has run in this copy before')), said.join('\n'));
            assert(!said.some((line) => line.includes('Taking dependencies from')), 'nor looked for');

            // A commit that asks for the others too: `good` again, and each of the others left to
            // Lake, with a word why. (So there is a step that fetches.)
            const copyAll = await runAt(all);
            assert.deepStrictEqual(fs.readdirSync(path.join(copyAll, '.lake', 'packages')), ['good']);
            assert(fs.existsSync(path.join(copyAll, 'fetched.txt')), 'the rest is for Lake to fetch');
            assert.deepStrictEqual(filesOf(copyAll).filter(([, text]) => text.includes(NOTE)).map(([file]) => path.relative(copyAll, file)), []);
            const reasons = {
              edited: 'it has changes that are not committed',
              unpublished: 'it has commits that are not on its remote',
              moved: `it is at ${revs.moved[0].slice(0, 10)}, and the manifest names ${revs.moved[1].slice(0, 10)}`,
              stashed: 'it has stashed changes',
              elsewhere: 'its remote is not the one the manifest names',
              stale: 'the manifest does not name it',
            };
            const skipped = said.filter((line) => line.includes('is not taken from the linked checkout'));
            assert.deepStrictEqual(skipped.map((line) => line.replace(/^.*?: /, '')).sort(), Object.entries(reasons).map(([name, why]) => `${name} is not taken from the linked checkout: ${why}`).sort(), 'one line for each, saying why');

            // --commits-only: none of them.
            fs.rmSync(path.join(cacheV, 'repos'), { recursive: true, force: true });
            fs.rmSync(stateOf(cacheV, 'o/v'), { recursive: true, force: true });
            const copyBare = await runAt(one, { linkedBuilds: false });
            assert(!fs.existsSync(path.join(copyBare, '.lake', 'packages')) && fs.existsSync(path.join(copyBare, 'fetched.txt')), 'with --commits-only nothing is taken, and Lake fetches');
            assert(!fs.existsSync(path.join(copyBare, '.git', 'logs', 'HEAD')), 'the copy keeps no reflog, which would name whoever runs the helper');
            assert(!said.some((line) => line.includes('linked checkout:')), 'nor looked at');
            // The restriction holds for every later run, whatever copy it uses. A copy that took
            // the checkout's dependencies, kept between runs (`--keep-builds`), is not used by a
            // run started with --commits-only: that run gets a new copy, without them.
            const fresh = () => {
              fs.rmSync(path.join(cacheV, 'repos'), { recursive: true, force: true });
              fs.rmSync(stateOf(cacheV, 'o/v'), { recursive: true, force: true });
            };
            const takenInto = (copy) => fs.existsSync(path.join(copy, '.lake', 'packages', 'good', '.lake', 'build'));
            const restricted = () => Object.entries(JSON.parse(fs.readFileSync(path.join(cacheV, 'config.json'), 'utf8')).links).filter(([, link]) => link.mode === 'commits-only').map(([repo]) => repo);
            fresh();
            const copyShared = await runAt(one);
            assert(takenInto(copyShared) && restricted().length === 0, 'linked without --commits-only, the dependencies are taken');
            const copyNarrowed = await runAt(one, { linkedBuilds: false }, null, false);
            assert.notStrictEqual(copyNarrowed, copyShared, 'a new copy');
            assert(!fs.existsSync(copyShared), 'and the one that holds the dependencies is gone');
            assert(!fs.existsSync(path.join(copyNarrowed, '.lake', 'packages')) && fs.existsSync(path.join(copyNarrowed, 'fetched.txt')), 'nothing of them is in the new copy: Lake fetches');
            assert(said.some((line) => line.includes('it may hold dependencies taken from the linked checkout')), said.join('\n'));
            assert.deepStrictEqual(restricted(), ['o/v'], 'and the restriction is kept with the link');
            // Linked with --commits-only, then started again without it (and without --link): the
            // link is remembered, and so is the restriction, in a fresh copy too.
            fresh();
            assert(!takenInto(await runAt(one, { linkedBuilds: false })), 'linked with --commits-only');
            fresh();
            const copyPlain = await runAt(one, {}, null, false);
            assert(!fs.existsSync(path.join(copyPlain, '.lake', 'packages')) && fs.existsSync(path.join(copyPlain, 'fetched.txt')), 'a plain start keeps it');
            assert(!said.some((line) => line.includes('Taking dependencies from')), said.join('\n'));
            // `--link` given again without --commits-only lifts it.
            fresh();
            assert(takenInto(await runAt(one)), 'linked again: the dependencies are taken');
            assert.deepStrictEqual(restricted(), []);
            // The packages are not written where the project's code can reach. A program that
            // an earlier run left behind in the copy could otherwise put a link to one of the
            // user's folders where they are about to be written; here one appears the moment
            // the helper says it is taking them. Nothing is written through it.
            fs.rmSync(path.join(cacheV, 'repos'), { recursive: true, force: true });
            fs.rmSync(stateOf(cacheV, 'o/v'), { recursive: true, force: true });
            const victim = path.join(vet, 'victim');
            fs.mkdirSync(victim);
            let planted = 0;
            const copyRaced = await runAt(one, {}, (message) => {
              if (!message.includes('Taking dependencies from') || planted++) return;
              fs.symlinkSync(victim, path.join(copyOf(one), '.lake'));
            });
            assert.strictEqual(planted, 1, 'the link was put there while the packages were prepared');
            assert.deepStrictEqual(fs.readdirSync(victim), [], 'nothing was written through the link');
            assert(fs.lstatSync(path.join(copyRaced, '.lake')).isSymbolicLink(), 'which is left as it is');
            assert(said.some((line) => line.includes('no dependency is taken from the linked checkout: its place in the copy changed')), said.join('\n'));
            // The checkout itself is as it was.
            assert.deepStrictEqual(filesOf(mine).map(([file, text]) => `${file}\0${text}`).filter((entry) => !/\.git\/index\0/.test(entry)).sort(), before, 'nothing in the checkout was touched');
          } finally {
            process.env.PATH = pathBefore;
          }
          // What a manifest may name: a plain folder name and a full commit hash, or it is left out.
          const R = 'a'.repeat(40);
          const parsed = helper.manifestPackages(JSON.stringify({ packages: [
            { type: 'git', name: 'ok', url: 'https://example.invalid/x', rev: R, extra: 1 }, { type: 'path', name: 'local', dir: 'sub' },
            { type: 'git', name: '../up', url: 'u', rev: R }, { type: 'git', name: 'a/b', url: 'u', rev: R }, { type: 'git', name: '.git', url: 'u', rev: R }, { type: 'git', name: '', url: 'u', rev: R },
            { type: 'git', name: 'short', url: 'u', rev: 'abc123' }, { type: 'git', name: 'branch', url: 'u', rev: 'main' }, { type: 'git', name: 'option', url: 'u', rev: `--upload-pack=${'a'.repeat(26)}` },
            { type: 'git', name: 'OK', url: 'u', rev: R }, { type: 'git', name: 'nourl', rev: R }, null, 'text',
          ] }));
          assert.deepStrictEqual([...parsed], [{ name: 'ok', url: 'https://example.invalid/x', rev: R }]);
          assert.strictEqual(parsed.complete, false, 'and then not all there is to fetch');
          assert.strictEqual(helper.manifestPackages(JSON.stringify({ packages: [{ type: 'git', name: 'ok', url: 'u', rev: R }, { type: 'path', name: 'local' }] })).complete, true);
          for (const bad of ['not json', '[]', '{}', '{"packages":{}}', JSON.stringify({ packagesDir: '../elsewhere', packages: [] })]) assert.strictEqual(helper.manifestPackages(bad), null, bad);
        }
        assert.strictEqual(helper.withoutCredentials('https://x-access-token:t0k@github.com/o/r.git'), 'https://github.com/o/r.git');
        assert.strictEqual(helper.withoutCredentials('https://t0k@github.com/o/r.git'), 'https://github.com/o/r.git');
        assert.strictEqual(helper.withoutCredentials('ssh://git:pw@github.com/o/r.git'), 'ssh://git@github.com/o/r.git');
        // A signed URL, or a token in the query: neither is part of which repository it is.
        assert.strictEqual(helper.withoutCredentials('https://github.com/o/r.git?access_token=t0k'), 'https://github.com/o/r.git');
        assert.strictEqual(helper.withoutCredentials('https://u:p@git.example.com/o/r?X-Amz-Signature=s1g#frag'), 'https://git.example.com/o/r');
        assert.strictEqual(helper.withoutCredentials('http://example.com/o/r.git?'), 'http://example.com/o/r.git');
        for (const kept of ['ssh://git@github.com/o/r.git', 'git@github.com:o/r.git', 'https://github.com/o/r.git', 'https://github.com/leanprover-community/batteries', '/path/to/checkout']) {
          assert.strictEqual(helper.withoutCredentials(kept), kept);
        }
        // --keep-builds: it stays, also when the helper stops.
        (await runOnce({ keepBuilds: true })).shutdown();
        assert(fs.existsSync(path.join(copyIn(cache3), 'A.lean')));
        // Something else where the copy should be, a link to another checkout: the helper makes
        // its own copy there, and leaves alone what the link points to.
        fs.rmSync(copy3, { recursive: true, force: true });
        const theirs = path.join(root, 'theirs');
        fs.mkdirSync(path.join(theirs, '.git'), { recursive: true });
        fs.writeFileSync(path.join(theirs, 'mine.txt'), 'mine');
        fs.symlinkSync(theirs, copy3);
        (await runOnce({ keepBuilds: true })).shutdown();
        assert(fs.lstatSync(copy3).isDirectory(), 'a real folder now');
        assert.strictEqual(fs.readFileSync(path.join(theirs, 'mine.txt'), 'utf8'), 'mine');
        assert(!fs.existsSync(path.join(theirs, 'A.lean')), 'nothing was checked out through the link');

        // --- Whose code a run executes. Code that ran in a copy can leave files there that shape
        // later runs. So a pull request's own commits ('head') run in a copy only they use, and
        // every other commit in a copy only that commit uses: the base side of a pull request, a
        // commit outside any, a side that was not named.
        fs.writeFileSync(path.join(origin, 'B.lean'), 'def b := 2\n');
        git(origin, 'add', 'B.lean');
        git(origin, 'commit', '--quiet', '-m', 'two');
        const commit2 = git(origin, 'rev-parse', 'HEAD');
        git(origin, 'push', '--quiet', path.join(root, 'remotes', 'o', 'r.git'), 'HEAD:refs/heads/pushed');
        const said3 = [];
        const hc = helper.createHelper({ cacheDir: cache3, cloneBase, keepBuilds: true, log: (message) => said3.push(message) });
        assert.strictEqual(hc.maxCopies, 2, 'two copies of a repository unless told otherwise');
        hc.allow('o/r');
        const runWith = async (made, sha, pr, side) => {
          const begun = made.start({ repo: 'o/r', sha, pr, side, paths: ['A.lean'] });
          assert.strictEqual(begun.state, 'pending', 'a run was started');
          while (made.status('o/r', sha, { pr, side }).state === 'pending') await tick(20);
          assert.strictEqual(made.status('o/r', sha, { pr, side }).state, 'done', made.status('o/r', sha, { pr, side }).error);
          await made.idle();
          return copyIn(cache3);
        };
        const runFor = (sha, pr, side) => runWith(hc, sha, pr, side);
        const contexts = () => copiesIn(cache3).map((copy) => copy.context).join(' ');
        const ofPR7 = await runFor(commit, 7, 'head');
        fs.writeFileSync(path.join(ofPR7, 'planted.olean'), 'from #7');
        assert.strictEqual(await runFor(commit2, 7, 'head'), ofPR7, 'commits of one pull request share a copy');
        // The base side: the commit's own copy, whichever pull request it is the base of. The
        // pull request's copy stays for now: two are kept.
        const ofBase = await runFor(commit, 7, 'base');
        assert(ofBase !== ofPR7 && fs.existsSync(path.join(ofPR7, 'planted.olean')), 'a base commit gets a copy of its own, and the pull request keeps its');
        assert(!fs.existsSync(path.join(ofBase, 'planted.olean')), 'without what the pull request left');
        assert.strictEqual(contexts(), `commit:${commit} pr:7`);
        assert.strictEqual(await runFor(commit, 8, 'base'), ofBase, 'the same commit as the base of another pull request: the same copy');
        assert.strictEqual(await runFor(commit, null, null), ofBase, 'and outside any pull request');
        assert.strictEqual(await runFor(commit, 9, null), ofBase, 'and when the side is not known');
        assert.strictEqual(contexts(), `commit:${commit} pr:7`);
        // A third context: the copy used longest ago goes. Another base commit shares nothing
        // with the first (a base is a branch's tip, and whose branch is not known).
        const ofBase2 = await runFor(commit2, 8, 'base');
        assert(ofBase2 !== ofBase && !fs.existsSync(path.join(ofBase2, 'planted.olean')), 'another base commit gets another copy');
        assert(!fs.existsSync(ofPR7) && fs.existsSync(ofBase), 'the copy used longest ago went, the other stayed');
        assert.strictEqual(contexts(), `commit:${commit2} commit:${commit}`);
        assert.strictEqual(fs.readdirSync(copy3).length, 2, 'two copies at most');
        assert(!fs.existsSync(path.join(ofBase2, '.git', 'logs')), 'a cloned copy keeps no reflog, which would name whoever runs the helper');
        assert(said3.some((message) => /Removing a copy of o\/r and its build \(it ran the code of pull request #7, and room is needed for that of commit [0-9a-f]{10}\)/.test(message)), said3.join('\n'));
        // The pull request again: a fresh copy, with nothing of what its code had planted.
        const ofPR7again = await runFor(commit2, 7, 'head');
        assert(ofPR7again !== ofPR7 && !fs.existsSync(path.join(ofPR7again, 'planted.olean')));
        assert(!fs.existsSync(ofBase) && fs.existsSync(ofBase2));
        // Using a copy again makes it the one used last: the next to go is the other.
        fs.writeFileSync(path.join(ofPR7again, 'planted.olean'), 'from #7');
        assert.strictEqual(await runFor(commit2, null, null), ofBase2);
        assert.strictEqual(contexts(), `commit:${commit2} pr:7`);
        const ofPR8 = await runFor(commit2, 8, 'head');
        assert(!fs.existsSync(ofPR7again) && fs.existsSync(ofBase2) && ofPR8 !== ofBase2, 'another pull request gets a new copy, in place of the one used longest ago');
        assert(!fs.existsSync(path.join(ofPR8, 'planted.olean')) && !fs.existsSync(path.join(ofBase2, 'planted.olean')), 'what pull request 7 planted is in neither');
        assert.strictEqual(contexts(), `pr:8 commit:${commit2}`);
        // A folder that is there without being noted (a copy whose making was cut short) goes.
        fs.mkdirSync(path.join(copy3, '0123456789ab', '.git'), { recursive: true });
        assert.strictEqual(await runFor(commit2, 8, 'head'), ofPR8);
        assert.deepStrictEqual(fs.readdirSync(copy3).sort(), [ofPR8, ofBase2].map((dir) => path.basename(dir)).sort());

        // --- The same for results: kept and shown by where the commit is read. The attack this
        // is for: pull request 7 runs code that plants files in its copy, then its head is moved
        // to Z, the head of pull request 8 (or any other commit). The next run on 7 makes
        // "results" for Z in that copy. They are 7's alone.
        const Z = commit2;
        const on7 = { pr: 7, side: 'head' };
        const on8 = { pr: 8, side: 'head' };
        const kept3 = (context, sha, file) => path.join(results(cache3), context, sha, `${file}.json`);
        assert.strictEqual(hc.fileState('o/r', Z, 'A.lean', on7).error, 'This file is not inside a Lake project', 'what the run in 7 came to');
        hc.start({ repo: 'o/r', sha: Z, pr: 10, side: 'head', paths: ['A.lean'] });
        assert.strictEqual(hc.status('o/r', Z, { pr: 10, side: 'head' }).state, 'pending');
        assert.strictEqual(hc.status('o/r', Z, { pr: 11, side: 'head' }).state, 'idle', 'a run is one context\'s: no other sees it');
        assert.strictEqual(hc.fileState('o/r', Z, 'A.lean', { pr: 10, side: 'head' }).state, 'pending');
        assert.strictEqual(hc.fileState('o/r', Z, 'A.lean', { pr: 11, side: 'head' }).state, 'missing');
        assert.strictEqual(JSON.parse(hc.handle('GET', `/job?repo=o/r&sha=${Z}&pr=10&side=head`).body).state, 'pending');
        assert.strictEqual(JSON.parse(hc.handle('GET', `/job?repo=o/r&sha=${Z}&pr=11&side=head`).body).state, 'idle');
        assert.strictEqual(JSON.parse(hc.handle('GET', `/job?repo=o/r&sha=${Z}&pr=10&side=base`).body).state, 'done', 'the base side is the commit\'s own context, which ran above');
        assert.strictEqual(JSON.parse(hc.handle('POST', '/file', { repo: 'o/r', sha: Z, pr: 11, side: 'head', path: 'A.lean' }).body).state, 'missing');
        await hc.idle();
        assert.strictEqual(hc.fileState('o/r', Z, 'A.lean', { pr: 10, side: 'head' }).state, 'error');
        assert.strictEqual(hc.fileState('o/r', Z, 'A.lean', { pr: 11, side: 'head' }).state, 'missing', 'nor what it came to');
        // The forged result, where a run in 7's copy puts it.
        keep(kept3('pr-7', Z, 'A.lean'), Object.assign({}, data, { lean: 'forged' }));
        assert.strictEqual(JSON.parse(hc.readData('o/r', Z, 'A.lean', on7)).lean, 'forged', 'shown on pull request 7');
        assert.strictEqual(hc.start({ repo: 'o/r', sha: Z, pr: 7, side: 'head', paths: ['A.lean'] }).state, 'done', 'which has it, and runs nothing more');
        for (const at of [on8, {}, { pr: 7, side: 'base' }, { pr: 8, side: 'base' }, { pr: 7 }]) {
          assert.notStrictEqual(hc.fileState('o/r', Z, 'A.lean', at).state, 'ready', `not shown for ${JSON.stringify(at)}`);
          assert.notStrictEqual(JSON.parse(hc.handle('POST', '/file', Object.assign({ repo: 'o/r', sha: Z, path: 'A.lean' }, at)).body).state, 'ready');
        }
        assert.throws(() => hc.readData('o/r', Z, 'A.lean', on8));
        // Pull request 8 and the commit itself each run Lean for themselves, in their own copies.
        assert.strictEqual(await runFor(Z, 8, 'head'), ofPR8);
        const ofZ = await runFor(Z, null, null);
        assert(ofZ !== ofPR8 && fs.existsSync(ofPR8) && !fs.existsSync(path.join(ofZ, 'planted.olean')));
        assert.strictEqual(hc.fileState('o/r', Z, 'A.lean', on8).error, 'This file is not inside a Lake project');
        // What ran for the commit alone is shown wherever the commit is, and saves the run there.
        keep(kept3('commit', Z, 'A.lean'), Object.assign({}, data, { lean: 'its own' }));
        for (const at of [{}, on7, on8, { pr: 8, side: 'base' }, { pr: 12, side: 'head' }]) {
          assert.strictEqual(JSON.parse(hc.readData('o/r', Z, 'A.lean', at)).lean, 'its own', JSON.stringify(at));
        }
        assert.strictEqual(hc.start({ repo: 'o/r', sha: Z, pr: 12, side: 'head', paths: ['A.lean'] }).state, 'idle', 'nothing to run');
        // A result an earlier version kept for the commit is not shown, and a run is made.
        keep(path.join(cache3, 'data', `v${DATA_FORMAT_VERSION}`, 'o', 'r', commit, 'A.lean.json'), data);
        assert.strictEqual(hc.fileState('o/r', commit, 'A.lean', on8).state, 'missing');
        assert.strictEqual(hc.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] }).state, 'pending');
        await hc.idle();
        fs.rmSync(path.join(cache3, 'data'), { recursive: true, force: true });

        // When the disk is too full for a build, the repository's other copies go first.
        assert.strictEqual(copiesIn(cache3).length, 2);
        const [newer, older] = copiesIn(cache3);
        assert.strictEqual(await hc.makeRoom('o/r', newer.id, 100, () => null), null, 'nothing goes when the free space is not known');
        assert.strictEqual(await hc.makeRoom('o/r', newer.id, 100, () => 100), 100, 'nor when there is room');
        assert.strictEqual(fs.readdirSync(copy3).length, 2);
        assert.strictEqual(await hc.makeRoom('o/r', newer.id, 100, () => (fs.existsSync(path.join(copy3, older.id)) ? 50 : 200)), 200);
        assert.deepStrictEqual(fs.readdirSync(copy3), [newer.id]);
        assert.deepStrictEqual(copiesIn(cache3), [newer]);
        assert.strictEqual(await hc.makeRoom('o/r', newer.id, 100, () => 50), 50, 'the copy the run is in stays');
        assert.deepStrictEqual(fs.readdirSync(copy3), [newer.id]);

        // Stopping, the start of the next helper and `clean` take all of a repository's copies.
        await runFor(commit, 7, 'head');
        assert.strictEqual(fs.readdirSync(copy3).length, 2);
        hc.shutdown();
        assert.strictEqual(fs.readdirSync(copy3).length, 2, '--keep-builds keeps them');
        const hd = helper.createHelper({ cacheDir: cache3, cloneBase, log: () => {} });
        hd.allow('o/r');
        assert.strictEqual(fs.readdirSync(copy3).length, 2, 'a running helper (this process) is noted as using them');
        await runWith(hd, commit2, 7, 'head');
        await runWith(hd, commit2, 8, 'head');
        assert.strictEqual(fs.readdirSync(copy3).length, 2);
        hd.shutdown();
        assert(!fs.existsSync(copy3) && !fs.existsSync(stateOf(cache3, 'o/r')), 'stopping removes every copy, and what was noted');
        const he = helper.createHelper({ cacheDir: cache3, cloneBase, keepBuilds: true, log: () => {} });
        await runWith(he, commit2, 7, 'head');
        await runWith(he, commit2, 8, 'head');
        he.shutdown();
        fs.writeFileSync(path.join(stateOf(cache3, 'o/r'), 'owner'), `${gone}\n`); // as if its helper had been killed
        const swept = [];
        helper.createHelper({ cacheDir: cache3, log: (message) => swept.push(message) }).shutdown();
        assert(!fs.existsSync(copy3) && !fs.existsSync(stateOf(cache3, 'o/r')), 'copies no running helper uses go at start, all of them');
        assert(swept.some((message) => message.includes('Removing the 2 copies of o/r and their builds')), swept.join('\n'));
        const hf = helper.createHelper({ cacheDir: cache3, cloneBase, keepBuilds: true, log: () => {} });
        await runWith(hf, commit2, 7, 'head');
        await runWith(hf, commit2, 8, 'head');
        assert.strictEqual(fs.readdirSync(copy3).length, 2);
        hf.shutdown();
        assert.strictEqual((await helper.cleanCache(cache3)).removed[0].what, 'copies of repositories with their builds');
        assert(!fs.existsSync(path.join(cache3, 'repos')) && !fs.existsSync(path.join(cache3, 'state')));
        // Unused for --tidy-after: all of them go.
        const tidied = [];
        const hg = helper.createHelper({ cacheDir: cache3, cloneBase, tidyMinutes: 0, copies: 3, log: (message) => tidied.push(message) });
        hg.allow('o/r');
        hg.start({ repo: 'o/r', sha: commit2, pr: 7, side: 'head', paths: ['A.lean'] });
        hg.start({ repo: 'o/r', sha: commit2, pr: 8, side: 'head', paths: ['A.lean'] });
        hg.start({ repo: 'o/r', sha: commit2, pr: null, paths: ['A.lean'] });
        await hg.idle();
        assert(!fs.existsSync(copy3), 'removed when the runs are over');
        assert(tidied.some((message) => message.includes('Removing the 3 copies of o/r and their builds (its run is over)')), `--copies 3 keeps three: ${tidied.join(' | ')}`);
        hg.shutdown();
        // --copies 1: one at a time.
        const h1 = helper.createHelper({ cacheDir: cache3, cloneBase, keepBuilds: true, copies: '1', log: () => {} });
        const only7 = await runWith(h1, commit2, 7, 'head');
        const only8 = await runWith(h1, commit2, 8, 'head');
        assert(!fs.existsSync(only7) && fs.existsSync(only8));
        assert.deepStrictEqual(fs.readdirSync(copy3), [path.basename(only8)]);
        h1.shutdown();
        for (const copies of [0, -1, 1.5, 'many']) {
          assert.throws(() => helper.createHelper({ cacheDir: cache3, copies, log: () => {} }), /number of copies/);
        }
        fs.rmSync(copy3, { recursive: true, force: true });
        fs.rmSync(stateOf(cache3, 'o/r'), { recursive: true, force: true });

        // --- The Lean of a run is resolved once, before the project's code runs. Lean, Lake and
        // elan are played by scripts: `lean-a` and `lean-b` are two installed Leans, each of whose
        // `lake` signs the extractor it builds. The project o/s asks for lean-a, and its code
        // (which `lake` runs while preparing the project) then rewrites `lean-toolchain` to
        // lean-b. Its files are still elaborated by lean-a, with an extractor kept for lean-a,
        // and their results say lean-a; a project that asks for lean-b gets one built by lean-b.
        if (process.platform !== 'win32') {
          const stubs = path.join(root, 'stub-lean');
          const toolchains = path.join(stubs, 'toolchains');
          const script = (file, lines) => { fs.mkdirSync(path.dirname(file), { recursive: true }); fs.writeFileSync(file, ['#!/bin/sh', ...lines, ''].join('\n'), { mode: 0o755 }); };
          script(path.join(stubs, 'bin', 'elan'), [
            'name="${ELAN_TOOLCHAIN:-$(cat lean-toolchain 2>/dev/null)}"',
            'case "$1 $2" in',
            `  "toolchain list") ls "${toolchains}" ;;`,
            `  "which lake") [ -x "${toolchains}/$name/bin/lake" ] && echo "${toolchains}/$name/bin/lake" ;;`,
            '  *) exit 1 ;;',
            'esac',
          ]);
          const lakeLines = [
            'me="$(basename "$(dirname "$(dirname "$0")")")"',
            'case "$1 $2" in',
            // (the project's own code, as its lakefile would run it)
            `  "env true") if [ -f next-lean ]; then cp next-lean lean-toolchain; echo "$me" >> "${stubs}/switched"; fi ;;`,
            '  "build subverso-extract-mod")',
            '    mkdir -p .lake/build/bin',
            `    printf '#!/bin/sh\\necho "%s" >> "${stubs}/used"\\ncp "${path.join(__dirname, 'fixtures', 'Sample.subverso.json')}" "$2"\\n' "$me" > .lake/build/bin/subverso-extract-mod`,
            '    chmod +x .lake/build/bin/subverso-extract-mod',
            '    echo "$me" > built-by ;;',
            '  "build "*) ;;',
            '  "env printenv") pwd ;;',
            '  "env "*) shift; exec "$@" ;;',
            '  *) exit 1 ;;',
            'esac',
          ];
          for (const name of ['lean-a', 'lean-b']) {
            script(path.join(toolchains, name, 'bin', 'lake'), lakeLines);
            fs.mkdirSync(path.join(toolchains, name, 'lib', 'lean'), { recursive: true });
          }
          // A Lean elan lists but has no Lake for, and one whose `lake` is not in a Lean installation.
          fs.mkdirSync(path.join(toolchains, 'lean-c'));
          script(path.join(toolchains, 'lean-d', 'bin', 'lake'), lakeLines);
          const subverso = path.join(stubs, 'subverso');
          fs.mkdirSync(subverso);
          git(subverso, 'init', '--quiet');
          fs.writeFileSync(path.join(subverso, 'lakefile.toml'), 'name = "subverso"\n');
          git(subverso, 'add', '.');
          git(subverso, 'commit', '--quiet', '-m', 'subverso');
          const subversoRev = git(subverso, 'rev-parse', 'HEAD');
          const projectAt = (name, files) => {
            const at = path.join(stubs, name);
            fs.mkdirSync(at);
            git(at, 'init', '--quiet');
            for (const [file, text] of Object.entries(files)) fs.writeFileSync(path.join(at, file), text);
            git(at, 'add', '.');
            git(at, 'commit', '--quiet', '-m', 'one');
            git(root, 'clone', '--quiet', '--bare', at, path.join(root, 'remotes', 'o', `${name}.git`));
            return git(at, 'rev-parse', 'HEAD');
          };
          const sample = fs.readFileSync(path.join(__dirname, 'fixtures', 'Sample.lean'), 'utf8');
          const lakefile = 'name = "p"\n';
          const shaS = projectAt('s', { 'lean-toolchain': 'lean-a\n', 'next-lean': 'lean-b\n', 'lakefile.toml': lakefile, 'Sample.lean': sample });
          const shaT = projectAt('t', { 'lean-toolchain': 'lean-b\n', 'lakefile.toml': lakefile, 'Sample.lean': sample, 'Again.lean': sample, 'More.lean': sample });
          const shaU = projectAt('u', { 'lean-toolchain': 'lean-c\n', 'lakefile.toml': lakefile, 'Sample.lean': sample });
          const shaV = projectAt('v', { 'lean-toolchain': 'lean-d\n', 'lakefile.toml': lakefile, 'Sample.lean': sample });
          const cache5 = path.join(root, 'cache5');
          const kept = path.join(cache5, 'extractors');
          // An extractor kept by an earlier version of the helper, under the name alone.
          fs.mkdirSync(path.join(kept, `lean-b-${'0'.repeat(32)}-${subversoRev.slice(0, 12)}`, '.lake', 'build', 'bin'), { recursive: true });
          fs.writeFileSync(path.join(kept, `lean-b-${'0'.repeat(32)}-${subversoRev.slice(0, 12)}`, '.lake', 'build', 'bin', 'subverso-extract-mod'), 'old');
          // (and what a helper that stopped while removing such ones left aside)
          fs.mkdirSync(path.join(kept, '.gone-1-abc', 'lean-c-old'), { recursive: true });
          const said = [];
          const h5 = helper.createHelper({ cacheDir: cache5, cloneBase, subverso, subversoRev, sandbox: false, log: (line) => said.push(line) });
          const elaborate = async (repo, sha, file) => {
            h5.allow(repo);
            h5.start({ repo, sha, pr: null, paths: [file] });
            while (h5.status(repo, sha).state === 'pending') await tick(20);
            assert.strictEqual(h5.fileState(repo, sha, file).state, 'ready', `${h5.status(repo, sha).error || h5.fileState(repo, sha, file).error}\n${said.join('\n')}`);
            await h5.idle();
            return JSON.parse(h5.readData(repo, sha, file));
          };
          const builtBy = () => fs.readdirSync(path.join(kept, `v${helper.EXTRACTOR_FORMAT}`)).sort().map((entry) =>
            `${entry.replace(/-[0-9a-f]{32}$/, '')} by ${fs.readFileSync(path.join(kept, `v${helper.EXTRACTOR_FORMAT}`, entry, 'built-by'), 'utf8').trim()}`);
          const read = (file) => fs.readFileSync(path.join(stubs, file), 'utf8').trim().split('\n').join(' ');
          const pathBefore = process.env.PATH;
          process.env.PATH = `${path.join(stubs, 'bin')}${path.delimiter}${pathBefore}`;
          try {
            assert.strictEqual((await elaborate('o/s', shaS, 'Sample.lean')).lean, 'lean-a', 'the results name the Lean that was resolved');
            assert.strictEqual(read('switched'), 'lean-a', "the project's code did rewrite lean-toolchain");
            assert.deepStrictEqual(builtBy(), ['lean-a by lean-a'], 'the extractor is kept for the Lean that built it');
            assert.strictEqual(read('used'), 'lean-a');
            assert.deepStrictEqual(fs.readdirSync(kept), [`v${helper.EXTRACTOR_FORMAT}`], 'extractors kept the earlier way are removed');
            // A project that asks for lean-b: its extractor is built by lean-b.
            assert.strictEqual((await elaborate('o/t', shaT, 'Sample.lean')).lean, 'lean-b');
            assert.deepStrictEqual(builtBy(), ['lean-a by lean-a', 'lean-b by lean-b']);
            assert.strictEqual(read('used'), 'lean-a lean-b');
            const stamp = JSON.parse(fs.readFileSync(path.join(kept, `v${helper.EXTRACTOR_FORMAT}`, fs.readdirSync(path.join(kept, `v${helper.EXTRACTOR_FORMAT}`)).sort()[1], 'lean-lens-extractor.json'), 'utf8'));
            assert.strictEqual(stamp.lean, 'lean-b');
            assert.strictEqual(stamp.toolchain, fs.realpathSync(path.join(toolchains, 'lean-b')));
            // The same name is another Lean once its programs changed (`stable` after a release, a
            // local build made again): it gets a new extractor. Unchanged, it uses the one it has.
            const builds = () => said.filter((line) => /Building the SubVerso extractor/.test(line)).length;
            assert.strictEqual(builds(), 2);
            assert.strictEqual((await elaborate('o/t', shaT, 'More.lean')).lean, 'lean-b');
            assert.strictEqual(builds(), 2, 'an unchanged Lean uses the extractor it has');
            assert.deepStrictEqual(builtBy(), ['lean-a by lean-a', 'lean-b by lean-b']);
            assert.strictEqual(read('used'), 'lean-a lean-b lean-b');
            script(path.join(toolchains, 'lean-b', 'bin', 'lake'), [...lakeLines, '# a later release']);
            assert.strictEqual((await elaborate('o/t', shaT, 'Again.lean')).lean, 'lean-b');
            assert.deepStrictEqual(builtBy(), ['lean-a by lean-a', 'lean-b by lean-b', 'lean-b by lean-b']);
            assert.strictEqual(builds(), 3);
            // When elan has no Lake for the Lean a project names, the run says so: it does not go
            // on with whichever `lake` is on the PATH (elan's own stand-in, which reads the
            // project's file again). And the Lake found has to be in a Lean installation.
            for (const [repo, sha, why] of [['o/u', shaU, /^elan could not find Lake for lean-c/], ['o/v', shaV, /is not in a Lean installation/]]) {
              h5.allow(repo);
              h5.start({ repo, sha, pr: null, paths: ['Sample.lean'] });
              while (h5.status(repo, sha).state === 'pending') await tick(20);
              assert.match(h5.fileState(repo, sha, 'Sample.lean').error || '', why);
              await h5.idle();
            }
            assert.deepStrictEqual(builtBy(), ['lean-a by lean-a', 'lean-b by lean-b', 'lean-b by lean-b']);
          } finally {
            process.env.PATH = pathBefore;
            h5.shutdown();
          }
        }

        // No working sandbox on this system (the check's answer is given here, since the machine
        // the tests run on usually has one): a project's code is not run, and nothing is looked
        // up or installed for it. `elan` and `lake` are stand-ins that note each call.
        const lakeOrigin = path.join(root, 'lake-origin');
        fs.mkdirSync(lakeOrigin);
        git(lakeOrigin, 'init', '--quiet');
        fs.writeFileSync(path.join(lakeOrigin, 'lakefile.toml'), 'name = "p"\n');
        fs.writeFileSync(path.join(lakeOrigin, 'lean-toolchain'), 'leanprover/lean4:v4.0.0\n');
        fs.writeFileSync(path.join(lakeOrigin, 'P.lean'), 'def p := 1\n');
        git(lakeOrigin, 'add', '.');
        git(lakeOrigin, 'commit', '--quiet', '-m', 'a Lake project');
        const lakeCommit = git(lakeOrigin, 'rev-parse', 'HEAD');
        git(root, 'clone', '--quiet', '--bare', lakeOrigin, path.join(root, 'remotes', 'o', 'p.git'));
        const stubBin = path.join(root, 'stub-bin');
        const stubCalls = path.join(root, 'stub-calls');
        fs.mkdirSync(stubBin);
        // (The stand-in Lean is laid out as one is, `bin/lake` with `lib/lean` beside it.)
        const stubLean = path.join(root, 'stand-in-lean');
        fs.mkdirSync(path.join(stubLean, 'bin'), { recursive: true });
        fs.mkdirSync(path.join(stubLean, 'lib', 'lean'), { recursive: true });
        fs.writeFileSync(path.join(stubLean, 'bin', 'lake'), `#!/bin/sh\necho "lake $*" >> '${stubCalls}'\nexit 1\n`, { mode: 0o755 });
        fs.writeFileSync(path.join(stubBin, 'elan'), `#!/bin/sh\necho "elan $*" >> '${stubCalls}'\ncase "$1" in toolchain) echo leanprover/lean4:v4.0.0 ;; which) echo '${path.join(stubLean, 'bin', 'lake')}' ;; esac\n`, { mode: 0o755 });
        const pathBefore = process.env.PATH;
        process.env.PATH = `${stubBin}${path.delimiter}${pathBefore}`;
        try {
          const lakeRun = async (options) => {
            const made = helper.createHelper(Object.assign({ cacheDir: path.join(root, 'cache-lake'), cloneBase, tidyMinutes: 0, log: () => {} }, options));
            made.allow('o/p');
            made.start({ repo: 'o/p', sha: lakeCommit, pr: null, paths: ['P.lean'] });
            while (made.status('o/p', lakeCommit).state === 'pending') await tick(20);
            await made.idle();
            const status = made.status('o/p', lakeCommit);
            const reported = JSON.parse(made.handle('GET', '/status').body).sandbox;
            made.shutdown();
            return { status, reported, calls: fs.existsSync(stubCalls) ? fs.readFileSync(stubCalls, 'utf8') : '' };
          };
          for (const answer of [null, undefined, false, 'none', 'another-kind']) {
            const refused = await lakeRun({ detectSandbox: async () => answer });
            assert.strictEqual(refused.reported, 'none', `the check said ${answer}`);
            assert.strictEqual(refused.status.state, 'error');
            assert(/no working sandbox.*Lean is not run.*--no-sandbox/.test(refused.status.error), refused.status.error);
            assert.strictEqual(refused.calls, '', 'refused before the Lean version is looked up, and before `lake` runs');
          }
          // A check that fails altogether is no sandbox either.
          const broken = await lakeRun({ detectSandbox: () => Promise.reject(new Error('the check broke')) });
          assert.strictEqual(broken.reported, 'none');
          assert(/no working sandbox/.test(broken.status.error), broken.status.error);
          assert.strictEqual(broken.calls, '');
          // The one function that runs a project's command refuses by itself as well, whoever
          // calls it and whatever was checked before.
          const direct = helper.createHelper({ cacheDir: path.join(root, 'cache-lake'), log: () => {}, detectSandbox: async () => null });
          await assert.rejects(direct.untrusted(path.join(stubLean, 'bin', 'lake'), ['env', 'true'], { scratch: path.join(root, 'scratch-direct') }), /no working sandbox.*Lean is not run/);
          assert(!fs.existsSync(stubCalls), 'the command was not run');
          direct.shutdown();
          // Until the check has answered, the helper says so to one who asks it directly, and
          // does not answer over its port: what is read there is the check's answer.
          const slow = helper.createHelper({ cacheDir: path.join(root, 'cache-lake'), log: () => {}, detectSandbox: () => new Promise((resolve) => setTimeout(() => resolve(null), 300)) });
          assert.strictEqual(JSON.parse(slow.handle('GET', '/status').body).sandbox, 'checking');
          const statusPort = await new Promise((resolve) => {
            const probe = require('net').createServer();
            probe.listen(0, '127.0.0.1', () => { const { port } = probe.address(); probe.close(() => resolve(port)); });
          });
          const listening = await helper.serve(slow, statusPort);
          try {
            const answer = await fetch(`http://127.0.0.1:${statusPort}/status`, { headers: { 'X-Lean-Lens-Token': slow.config.token } });
            assert.strictEqual((await answer.json()).sandbox, 'none', 'over its port, never "checking"');
          } finally {
            listening.close();
            slow.shutdown();
          }
          assert(fs.readFileSync(path.join(__dirname, '..', 'options', 'options.js'), 'utf8').includes("details.sandbox === 'checking'"), 'the options page has words for a check still under way');
          // --no-sandbox: the reader asked for it, so the project's `lake` runs (here it fails).
          const asked = await lakeRun({ sandbox: false, detectSandbox: async () => null });
          assert.strictEqual(asked.reported, 'off');
          assert(asked.calls.includes('elan which lake') && asked.calls.includes('lake env true'), asked.calls);
          assert(!/no working sandbox/.test(asked.status.error || ''), asked.status.error);
        } finally {
          process.env.PATH = pathBefore;
        }

        // The same refusal on the ways into a run that only this helper has: a pull request's
        // own copy and its base side, and a linked checkout whose dependencies' builds a new
        // copy takes. Whichever copy the run would use, nothing of the project is run in it.
        fs.mkdirSync(path.join(lakeOrigin, '.lake', 'packages', 'dep'), { recursive: true });
        fs.writeFileSync(path.join(lakeOrigin, '.lake', 'packages', 'dep', 'Dep.olean'), 'built');
        // (This `lake` also says on its error output that it ran, which a sandbox does not stop.)
        fs.writeFileSync(path.join(stubLean, 'bin', 'lake'), `#!/bin/sh\necho 'the stand-in lake ran' >&2\necho "lake $*" >> '${stubCalls}'\nexit 1\n`, { mode: 0o755 });
        fs.rmSync(stubCalls, { force: true });
        process.env.PATH = `${stubBin}${path.delimiter}${pathBefore}`;
        try {
          const runAt = async (options, at, linked) => {
            const made = helper.createHelper(Object.assign({ cacheDir: path.join(root, 'cache-lake-at'), cloneBase, tidyMinutes: 0, log: () => {} }, options));
            made.allow('o/p');
            if (linked) made.link('o/p', lakeOrigin);
            made.start(Object.assign({ repo: 'o/p', sha: lakeCommit, paths: ['P.lean'] }, at));
            while (made.status('o/p', lakeCommit, at).state === 'pending') await tick(20);
            await made.idle();
            const status = made.status('o/p', lakeCommit, at);
            made.shutdown();
            return { status, calls: fs.existsSync(stubCalls) ? fs.readFileSync(stubCalls, 'utf8') : '' };
          };
          for (const linked of [false, true]) {
            for (const at of [{ pr: 7, side: 'head' }, { pr: 7, side: 'base' }, { pr: null }]) {
              const refused = await runAt({ detectSandbox: async () => null }, at, linked);
              assert.strictEqual(refused.status.state, 'error', JSON.stringify(at));
              assert(/no working sandbox.*Lean is not run/.test(refused.status.error), refused.status.error);
              assert.strictEqual(refused.calls, '', `nothing was looked up or run for ${JSON.stringify(at)}${linked ? ', linked' : ''}`);
            }
          }
          // With the real sandbox, where there is one, the same run reaches `lake`, confined:
          // it runs, and cannot write outside its copy (its note of the call is not made). So
          // the refusal above is what stands between a failed check and this command unconfined.
          const real = await helper.createHelper({ cacheDir: path.join(root, 'cache-lake-at'), log: () => {} }).sandbox();
          if (sandboxCheck(real === 'seatbelt', 'the helper found no macOS sandbox, so a run that reaches `lake` in it was not checked', `its check answered ${real}`)) {
            const confined = await runAt({}, { pr: 7, side: 'head' }, true);
            assert(confined.status.error.includes('the stand-in lake ran') && !/no working sandbox/.test(confined.status.error), confined.status.error);
            assert(confined.calls.includes('elan which lake') && !/^lake /m.test(confined.calls), confined.calls);
          }
        } finally {
          process.env.PATH = pathBefore;
        }

        // --- Lean in a codespace. The helper here hands the run to the same helper there, shows
        // its progress and keeps its results. `gh` is played by test/fixtures/fake-gh.mjs: its
        // codespace is a folder, and the helper "in" it runs on this machine.
        if (spawnSync('bash', ['--version']).status === 0) {
          const fakeDir = path.join(root, 'fake-gh');
          fs.mkdirSync(fakeDir);
          const before = process.env.FAKE_GH_DIR;
          process.env.FAKE_GH_DIR = fakeDir;
          const fakeState = () => JSON.parse(fs.readFileSync(path.join(fakeDir, 'state.json'), 'utf8'));
          const running = (pid) => { try { process.kill(pid, 0); return true; } catch { return false; } };
          const thereHome = path.join(fakeDir, 'homes', 'fake-1');
          const therePid = () => Number(fs.readFileSync(path.join(thereHome, '.lean-lens', 'helper.pid'), 'utf8'));
          let remotePort = null;
          try {
            remotePort = await new Promise((resolve) => {
              const probe = require('net').createServer();
              probe.listen(0, '127.0.0.1', () => { const { port } = probe.address(); probe.close(() => resolve(port)); });
            });
            const here = path.join(root, 'cache-here');
            const heard = [];
            const withCodespaces = (extra) => helper.createHelper(Object.assign({
              cacheDir: here, codespaces: cs.createCodespaces, gh: path.join(__dirname, 'fixtures', 'fake-gh.mjs'), remotePort, cloneBase, pollMs: 40, log: (message) => heard.push(message),
            }, extra));
            const finish = async (made, sha) => {
              for (let i = 0; made.status('o/r', sha).state === 'pending'; i++) { assert(i < 1500, `still pending: ${heard.join(' | ')}`); await tick(20); }
              await made.idle();
            };
            // With a clone base that carries credentials the helper does not start, before it
            // asks anything of GitHub: no codespace is made, and no script is sent to one.
            const ghCalls = () => (fs.existsSync(path.join(fakeDir, 'state.json')) ? fakeState().calls.length : 0);
            const callsBeforeRefusal = ghCalls();
            assert.throws(() => withCodespaces({ cloneBase: 'https://me:secret-token@mirror.example/' }), (error) => /--clone-base with a user name or password is not given to a codespace/.test(error.message) && !error.message.includes('secret-token'));
            assert.strictEqual(ghCalls(), callsBeforeRefusal, 'gh was not called');
            const h7 = withCodespaces({});
            await h7.remote.check();
            assert.strictEqual(JSON.parse(h7.handle('GET', '/status').body).runs, 'codespaces');
            assert.strictEqual(JSON.parse(h.handle('GET', '/status').body).runs, 'here');
            // One file the codespace already has a result for, and one Lean can't process.
            const thereResults = results(path.join(thereHome, '.lean-lens', 'cache'));
            keep(path.join(thereResults, 'commit', commit, 'Sample.lean.json'), data);
            // (And one that an earlier version of the helper there kept: not served.)
            keep(path.join(thereHome, '.lean-lens', 'cache', 'data', `v${DATA_FORMAT_VERSION}`, 'o', 'r', commit, 'A.lean.json'), data);
            const begun = h7.start({ repo: 'o/r', sha: commit, pr: 7, paths: ['A.lean', 'Sample.lean'] });
            assert.strictEqual(begun.state, 'pending', 'answered at once, before any codespace exists');
            await finish(h7, commit);
            assert.strictEqual(h7.status('o/r', commit).state, 'done', h7.status('o/r', commit).error);
            assert.strictEqual(h7.fileState('o/r', commit, 'A.lean').error, 'This file is not inside a Lake project', 'the error from the codespace');
            assert.strictEqual(h7.fileState('o/r', commit, 'Sample.lean').state, 'ready');
            assert.strictEqual(JSON.parse(h7.readData('o/r', commit, 'Sample.lean')).hovers.length, data.hovers.length, 'the result is kept here');
            let fake = fakeState();
            assert.strictEqual(fake.codespaces.length, 1);
            assert.strictEqual(fake.codespaces[0].repository, 'o/r', 'a codespace on the repository being read');
            assert.strictEqual(fake.codespaces[0].displayName, 'Lean Lens r');
            assert.strictEqual(fake.codespaces[0].machine, 'basicLinux32gb');
            assert.strictEqual(h7.config.codespaces['o/r'].name, 'fake-1', 'and remembered');
            assert.notStrictEqual(h7.config.codespaces['o/r'].token, h7.config.token, 'the helper there has a token of its own');
            assert(heard.some((message) => message.includes('Creating a codespace for o/r')), heard.join(' | '));
            assert(heard.some((message) => message.includes('Setting up Lean in the codespace fake-1')) && heard.some((message) => message.includes('Done (2 files)')), heard.join(' | '));
            assert(!fs.existsSync(path.join(here, 'repos')), 'no copy of the repository on this machine');
            // Where the commit is read goes along to the codespace, with the run and with every
            // question about it, and the results are kept apart here as they are there. A result
            // the helper there made among pull request 7's own commits is for 7 alone.
            keep(path.join(thereResults, 'pr-7', commit, 'Relay.lean.json'), Object.assign({}, data, { lean: 'from #7 there' }));
            const seven = { pr: 7, side: 'head' };
            const eight = { pr: 8, side: 'head' };
            h7.start({ repo: 'o/r', sha: commit, pr: 7, side: 'head', paths: ['Relay.lean', 'A.lean'] });
            for (let i = 0; h7.status('o/r', commit, seven).state === 'pending'; i++) { assert(i < 1500, `still pending: ${heard.join(' | ')}`); await tick(20); }
            await h7.idle();
            assert.strictEqual(h7.fileState('o/r', commit, 'Relay.lean', seven).state, 'ready');
            assert.strictEqual(JSON.parse(h7.readData('o/r', commit, 'Relay.lean', seven)).lean, 'from #7 there');
            assert(fs.existsSync(path.join(results(here), 'pr-7', commit, 'Relay.lean.json')), 'kept here as pull request 7\'s');
            assert.strictEqual(h7.fileState('o/r', commit, 'A.lean', seven).error, 'This file is not inside a Lake project', 'the run there was followed to its end');
            assert.strictEqual(JSON.parse(fs.readFileSync(path.join(stateOf(path.join(thereHome, '.lean-lens', 'cache'), 'o/r'), 'copies.json'), 'utf8'))[0].context, 'pr:7', 'and ran in a copy for pull request 7');
            assert.strictEqual(h7.fileState('o/r', commit, 'Relay.lean', eight).state, 'missing');
            assert.strictEqual(h7.fileState('o/r', commit, 'Relay.lean').state, 'missing');
            h7.start({ repo: 'o/r', sha: commit, pr: 8, side: 'head', paths: ['Relay.lean'] });
            for (let i = 0; h7.status('o/r', commit, eight).state === 'pending'; i++) { assert(i < 1500, `still pending: ${heard.join(' | ')}`); await tick(20); }
            await h7.idle();
            assert.strictEqual(h7.fileState('o/r', commit, 'Relay.lean', eight).error, 'This file does not exist at that commit', 'pull request 8 gets its own run there, not 7\'s result');
            h7.start({ repo: 'o/r', sha: commit, pr: 8, side: 'base', paths: ['Relay.lean'] });
            await finish(h7, commit);
            assert.strictEqual(h7.fileState('o/r', commit, 'Relay.lean').error, 'This file does not exist at that commit', 'and so does the commit on a base side');
            assert(!fs.existsSync(path.join(results(here), 'commit', commit, 'Relay.lean.json')) && !fs.existsSync(path.join(results(here), 'pr-8')));
            const pid = therePid();
            assert(running(pid));
            // The infoview's requests go to the helper in the codespace too, and what it says
            // comes back: here, why Lean's server cannot open this file.
            const liveAsk = async (pathname, body) => JSON.parse((await h7.handle('POST', pathname, Object.assign({ repo: 'o/r', sha: commit }, body))).body);
            assert.strictEqual((await liveAsk('/v2/live/open', { path: 'A.lean' })).state, 'not_allowed', 'a repository is allowed here first, as for a run');
            h7.allow('o/r');
            let relayed = await liveAsk('/v2/live/open', { path: 'A.lean' });
            assert.strictEqual(relayed.state, 'preparing');
            const relayedId = relayed.session;
            for (let i = 0; relayed.state === 'preparing'; i++) {
              assert(i < 400, `the relayed session is still preparing: ${JSON.stringify(relayed)}`);
              relayed = await liveAsk('/v2/live/poll', { session: relayedId, rev: relayed.rev, wait: 200 });
            }
            assert.strictEqual(relayed.session, relayedId, 'under the name this helper gave it');
            assert.strictEqual(relayed.state, 'error');
            assert(/not inside a Lake project/.test(relayed.error), relayed.error);
            assert.strictEqual((await liveAsk('/v2/live/send', { session: relayedId, messages: [] })).state, 'closed');
            // Stopping the helper stops the codespace.
            h7.shutdown();
            assert.strictEqual(fakeState().codespaces[0].state, 'Shutdown');
            for (let i = 0; running(pid) && i < 200; i++) await tick(20);
            assert(!running(pid), 'the helper there has stopped');
            // The results are here: reading them needs no codespace.
            const h8 = withCodespaces({});
            assert.strictEqual(h8.fileState('o/r', commit, 'Sample.lean').state, 'ready');
            assert.strictEqual(fakeState().codespaces[0].state, 'Shutdown', 'a hover starts nothing');
            // A new run uses the same codespace, started again.
            h8.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(h8, commit);
            fake = fakeState();
            assert.strictEqual(fake.codespaces.length, 1);
            assert.strictEqual(fake.codespaces[0].state, 'Available');
            assert.strictEqual(fake.calls.filter((call) => call === 'codespace create').length, 1, 'created once');
            assert.strictEqual(h8.config.codespaces['o/r'].token, h7.config.codespaces['o/r'].token);
            // --tidy-after 0: the codespace is stopped as soon as the run is over.
            h8.shutdown();
            const h9 = withCodespaces({ tidyMinutes: 0 });
            fs.rmSync(path.join(here, 'data'), { recursive: true, force: true });
            h9.start({ repo: 'o/r', sha: commit, pr: null, paths: ['Sample.lean'] });
            await finish(h9, commit);
            assert.strictEqual(h9.fileState('o/r', commit, 'Sample.lean').state, 'ready');
            assert.strictEqual(fakeState().codespaces[0].state, 'Shutdown', 'stopped when idle');
            h9.shutdown();
            // --keep-codespaces: left running.
            const h10 = withCodespaces({ keepCodespaces: true, tidyMinutes: 0 });
            h10.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(h10, commit);
            h10.shutdown();
            assert.strictEqual(fakeState().codespaces[0].state, 'Available');
            // A helper still running in the codespace is left alone when the connection is made
            // again (this machine slept, or the helper here was started anew), and its runs with it.
            const stillThere = therePid();
            assert(running(stillThere), 'left running by --keep-codespaces');
            const sshBefore = fakeState().calls.filter((call) => call === 'codespace ssh').length;
            const h11 = withCodespaces({ keepCodespaces: true, keepAliveMs: 0, retryMs: 10 });
            fs.rmSync(path.join(here, 'data'), { recursive: true, force: true });
            h11.start({ repo: 'o/r', sha: commit, pr: null, paths: ['Sample.lean'] });
            await finish(h11, commit);
            assert.strictEqual(h11.fileState('o/r', commit, 'Sample.lean').state, 'ready');
            assert.strictEqual(therePid(), stillThere, 'the same helper, not a new one');
            // The connection goes (the forwarded port closes): the next request makes it again.
            spawnSync('pkill', ['-f', `ports forward ${remotePort}:`]);
            h11.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(h11, commit);
            assert.strictEqual(h11.fileState('o/r', commit, 'A.lean').error, 'This file is not inside a Lake project');
            assert.strictEqual(therePid(), stillThere);
            // While a run lasts, the helper connects over ssh now and then: GitHub stops a codespace
            // nobody has connected to for 30 minutes, whatever is running in it.
            assert(fakeState().calls.filter((call) => call === 'codespace ssh').length > sshBefore + 2, 'two connections and at least one more to keep it alive');
            h11.shutdown();
            // Its own codespaces can be listed and deleted; nothing else is touched.
            fake = fakeState();
            fake.codespaces.push({ name: 'mine', displayName: 'my own work', repository: 'o/r', state: 'Available' });
            fs.writeFileSync(path.join(fakeDir, 'state.json'), JSON.stringify(fake));
            const spaces = cs.createCodespaces({ config: h10.config, update: h10.updateConfig, run: h10.remote.run, log: () => {}, gh: path.join(__dirname, 'fixtures', 'fake-gh.mjs') });
            assert.strictEqual((await spaces.ours()).map((space) => space.name).join(), 'fake-1');
            await spaces.remove('fake-1');
            assert.strictEqual(fakeState().codespaces.map((space) => space.name).join(), 'mine');
            assert.strictEqual(h10.config.codespaces['o/r'], undefined, 'and forgotten');
            // --- Without a sandbox (--no-sandbox), a run gets a codespace made for it, known by the
            // identifier GitHub gave it and by nothing else, and deleted after the run.
            const notesDir = path.join(here, 'codespaces');
            const notesIn = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir).sort() : []);
            const putFake = (change) => { const now = fakeState(); change(now); fs.writeFileSync(path.join(fakeDir, 'state.json'), JSON.stringify(now)); };
            const namesThere = () => fakeState().codespaces.map((space) => space.name).sort();
            const callsNaming = (from, name) => fakeState().argv.slice(from).filter((argv) => argv.includes(name));
            // The helper "in" a deleted codespace takes a moment to stop, and they all listen on one port here.
            const portFree = async () => {
              for (let i = 0; i < 500; i++) {
                const taken = await new Promise((resolve) => {
                  const socket = require('net').connect(remotePort, '127.0.0.1');
                  socket.on('connect', () => { socket.destroy(); resolve(true); });
                  socket.on('error', () => resolve(false));
                });
                if (!taken) return;
                await tick(20);
              }
              assert.fail('the port of the helper in the codespace stayed taken');
            };
            // `gh` as the helper calls it, with something done before or after a call.
            const ghWith = ({ before = async () => {}, after = (argv, result) => result }) => (given) => cs.createCodespaces(Object.assign({}, given, {
              run: async (command, argv, options) => { await before(argv); return after(argv, await given.run(command, argv, options)); },
            }));
            // What is there already: the repository's lasting codespace, which sandboxed runs use
            // (stopped, with a file in it), the reader's own, and one that looks like a codespace
            // of a run without a sandbox, on the same repository, but is not one this helper noted.
            const hs = withCodespaces({});
            hs.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(hs, commit);
            assert.strictEqual(hs.status('o/r', commit).state, 'done', hs.status('o/r', commit).error);
            const lasting = hs.config.codespaces['o/r'].name;
            const lastingToken = hs.config.codespaces['o/r'].token;
            hs.shutdown();
            await portFree();
            fs.writeFileSync(path.join(fakeDir, 'homes', lasting, 'kept.txt'), 'kept');
            putFake((now) => now.codespaces.push({ name: 'lookalike', displayName: cs.unsandboxedNameFor('o/r'), repository: 'o/r', state: 'Available' }));
            assert.deepStrictEqual(namesThere(), [lasting, 'lookalike', 'mine'].sort());
            let from = fakeState().argv.length;
            // Its identifier is noted before anything is started in it.
            const notedAtFirstConnection = [];
            const hn = withCodespaces({ sandbox: false, keepCodespaces: true, codespaces: ghWith({
              before: async (argv) => { if (argv[1] === 'ssh') notedAtFirstConnection.push({ name: argv[argv.indexOf('-c') + 1], notes: notesIn(notesDir) }); },
            }) });
            hn.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(hn, commit);
            assert.strictEqual(hn.status('o/r', commit).state, 'done', hn.status('o/r', commit).error);
            assert.strictEqual(hn.fileState('o/r', commit, 'A.lean').error, 'This file is not inside a Lake project', 'the run was made there');
            let made = fakeState().argv.slice(from).filter((argv) => argv[1] === 'create');
            assert.strictEqual(made.length, 1, 'a codespace was made for the run');
            assert.strictEqual(made[0][made[0].indexOf('--display-name') + 1], 'Lean Lens unsandboxed r');
            assert.strictEqual(made[0][made[0].indexOf('--retention-period') + 1], '1h', 'should it ever be left behind, GitHub deletes it soon');
            const fresh = notedAtFirstConnection[0].name;
            assert(fresh !== lasting && fresh !== 'lookalike' && fresh !== 'mine', fresh);
            assert.deepStrictEqual(notedAtFirstConnection[0].notes, [`${fresh}.json`], 'noted before the first connection to it');
            assert(notedAtFirstConnection.every((entry) => entry.name === fresh), 'every connection went to that codespace');
            assert.deepStrictEqual(namesThere(), [lasting, 'lookalike', 'mine'].sort(), 'only the new one was deleted (--keep-codespaces does not keep it)');
            assert.deepStrictEqual(fakeState().argv.slice(from).filter((argv) => argv[1] === 'delete').map((argv) => argv[argv.indexOf('-c') + 1]), [fresh]);
            for (const other of [lasting, 'lookalike', 'mine']) assert.deepStrictEqual(callsNaming(from, other), [], `nothing was asked of ${other}`);
            assert.strictEqual(fakeState().codespaces.find((space) => space.name === lasting).state, 'Shutdown', 'the lasting codespace was not even started');
            assert.strictEqual(fs.readFileSync(path.join(fakeDir, 'homes', lasting, 'kept.txt'), 'utf8'), 'kept');
            assert.deepStrictEqual(hn.config.codespaces['o/r'], { name: lasting, token: lastingToken, confined: true }, 'and it is still the one sandboxed runs use');
            assert.deepStrictEqual(notesIn(notesDir), [], 'the note goes with the codespace');
            assert(heard.some((message) => message.includes(`Deleting the codespace ${fresh} for o/r: its run without a sandbox is over`)), heard.join(' | '));
            hn.shutdown();
            await portFree();
            // The next such run gets another new one.
            from = fakeState().argv.length;
            const hn2 = withCodespaces({ sandbox: false });
            hn2.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(hn2, commit);
            assert.strictEqual(hn2.status('o/r', commit).state, 'done', hn2.status('o/r', commit).error);
            made = fakeState().argv.slice(from).filter((argv) => argv[1] === 'create');
            assert.strictEqual(made.length, 1);
            assert.deepStrictEqual(namesThere(), [lasting, 'lookalike', 'mine'].sort());
            hn2.shutdown();
            await portFree();
            // Two helpers on the same repository, each with a run without a sandbox: each keeps
            // its own codespace. The first is held just before it connects to its codespace, while
            // a second helper with the same settings folder, then one with another, runs and ends.
            let release = null;
            const held = new Promise((resolve) => { release = resolve; });
            let holding = true;
            const first = withCodespaces({ sandbox: false, codespaces: ghWith({ before: async (argv) => { if (argv[1] === 'ssh' && holding) await held; } }) });
            first.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            for (let i = 0; !notesIn(notesDir).length; i++) { assert(i < 1500, `no codespace noted: ${heard.join(' | ')}`); await tick(20); }
            const firstName = notesIn(notesDir)[0].replace(/\.json$/, '');
            assert(namesThere().includes(firstName));
            // To a helper or a command started in another time zone, the first helper is as much
            // running as to any: when its process started is noted and asked in one way everywhere.
            const elsewhere = spawnSync(process.execPath, [path.join(helperDir, 'lean-lens-helper.mjs'), 'codespaces', '--cache', here, '--gh', path.join(__dirname, 'fixtures', 'fake-gh.mjs')],
              { encoding: 'utf8', env: Object.assign({}, process.env, { TZ: (process.env.TZ || '') === 'Pacific/Kiritimati' ? 'Pacific/Pago_Pago' : 'Pacific/Kiritimati' }) });
            assert(new RegExp(`${firstName} .*in use by a running helper`).test(elsewhere.stdout), elsewhere.stdout + elsewhere.stderr);
            if (cs.startOf(process.pid)) assert(/^(proc:[0-9a-f-]+:\d+|ps:\d+)$/.test(JSON.parse(fs.readFileSync(path.join(notesDir, `${firstName}.json`), 'utf8')).started), 'noted with when its process started');
            // Readings that surely differ, and those that leave a doubt (then the helper is taken to run).
            assert(cs.startsDiffer('ps:1000', 'ps:1003') && cs.startsDiffer('proc:ab-1:5', 'proc:ab-1:6') && cs.startsDiffer('proc:ab-1:5', 'proc:ab-2:5'));
            for (const [noted, now] of [['ps:1000', 'ps:1002'], ['ps:1000', 'ps:999'], ['ps:1000', null], [undefined, 'ps:1000'], ['ps:1000', 'proc:ab-1:5'], ['Thu Jan  1 00:00:00 1970', 'ps:1000'], ['proc:ab-1:5', 'proc:ab-1:5']]) {
              assert(!cs.startsDiffer(noted, now), `${noted} and ${now}`);
            }
            for (const cacheDir of [here, path.join(root, 'cache-elsewhere')]) {
              from = fakeState().argv.length;
              // (The same commit would wait behind the first helper's run only within one helper.)
              const second = withCodespaces({ sandbox: false, cacheDir });
              second.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
              await finish(second, commit);
              assert.strictEqual(second.status('o/r', commit).state, 'done', second.status('o/r', commit).error);
              assert.deepStrictEqual(callsNaming(from, firstName), [], "the second helper asked nothing of the first one's codespace");
              assert.strictEqual(fakeState().argv.slice(from).filter((argv) => argv[1] === 'delete').length, 1, 'and deleted its own only');
              assert.deepStrictEqual(namesThere(), [firstName, lasting, 'lookalike', 'mine'].sort());
              assert.deepStrictEqual(notesIn(notesDir), [`${firstName}.json`], "the first helper's note stays");
              second.shutdown();
              await portFree();
            }
            holding = false;
            release();
            await finish(first, commit);
            assert.strictEqual(first.status('o/r', commit).state, 'done', first.status('o/r', commit).error);
            assert.deepStrictEqual(namesThere(), [lasting, 'lookalike', 'mine'].sort(), 'the first deleted its own when its run was over');
            assert.deepStrictEqual(notesIn(notesDir), []);
            first.shutdown();
            await portFree();
            // A helper that stops in the middle of such a run deletes the codespace as it stops.
            let stopNow = null;
            const reached = new Promise((resolve) => { stopNow = resolve; });
            const never = new Promise(() => {});
            const stopped = withCodespaces({ sandbox: false, codespaces: ghWith({ before: async (argv) => { if (argv[1] === 'ssh') { stopNow(); await never; } } }) });
            stopped.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await reached;
            assert.strictEqual(notesIn(notesDir).length, 1);
            stopped.shutdown();
            assert.deepStrictEqual(namesThere(), [lasting, 'lookalike', 'mine'].sort());
            assert.deepStrictEqual(notesIn(notesDir), []);
            // What a helper that stopped without doing so left behind: the next helper deletes what
            // that one noted, and nothing else. `left-1` was noted by a helper that no longer runs;
            // `gone-1` too, and is gone already; `busy-1` by one that still runs; and no note names
            // `lookalike`, for all that it looks like the others.
            const deadPid = spawnSync(process.execPath, ['-e', '']).pid;
            const noteOf = (name, pid, more = {}) => fs.writeFileSync(path.join(notesDir, `${name}.json`), JSON.stringify(Object.assign({ name, repo: 'o/r', pid, instance: 'another-helper' }, more)));
            // (When a process started, as the helper reads it: that may be out of reach where the tests run.)
            const parentStart = cs.startOf(process.ppid);
            // A process number alone does not say that a helper still runs. `left-3` was noted
            // under this process's own number by a helper that is none of this process's (a helper
            // started anew in a container gets its number again); `left-4` under the number of a
            // process that runs, but started at another time than the note says (after a restart of
            // the machine, that number is some other program's).
            const left = ['left-1', 'left-3'].concat(parentStart ? ['left-4'] : []);
            putFake((now) => {
              for (const name of [...left, 'busy-1']) now.codespaces.push({ name, displayName: cs.unsandboxedNameFor('o/r'), repository: 'o/r', state: 'Available' });
            });
            noteOf('left-1', deadPid);
            noteOf('gone-1', deadPid);
            noteOf('left-3', process.pid);
            if (parentStart) noteOf('left-4', process.ppid, { started: parentStart.startsWith('ps:') ? 'ps:1' : 'proc:00000000-0000:1' });
            noteOf('busy-1', process.ppid, parentStart ? { started: parentStart } : {});
            // (Not notes: these name nothing that is deleted.)
            fs.writeFileSync(path.join(notesDir, 'mine.json'), JSON.stringify({ name: 'lookalike', repo: 'o/r', pid: deadPid, instance: 'x' }));
            fs.writeFileSync(path.join(notesDir, 'other.json'), JSON.stringify({ name: '--all', repo: 'o/r', pid: deadPid, instance: 'x' }));
            from = fakeState().argv.length;
            const later = withCodespaces({});
            await later.remote.tidy();
            assert.deepStrictEqual(namesThere(), ['busy-1', lasting, 'lookalike', 'mine'].sort(), 'only what the stopped helpers noted is deleted');
            assert.deepStrictEqual(fakeState().argv.slice(from).filter((argv) => argv[1] === 'delete').map((argv) => argv[argv.indexOf('-c') + 1]).sort(), ['gone-1', ...left].sort());
            assert.deepStrictEqual(notesIn(notesDir), ['busy-1.json', 'mine.json', 'other.json'], 'and forgotten, as is the one that was gone already');
            later.shutdown();
            // One that cannot be deleted stays noted, and is tried again.
            noteOf('left-2', deadPid);
            putFake((now) => { now.codespaces.push({ name: 'left-2', displayName: 'renamed since', repository: 'o/r', state: 'Available' }); now.undeletable = true; });
            const again = withCodespaces({});
            await again.remote.tidy();
            assert(namesThere().includes('left-2') && notesIn(notesDir).includes('left-2.json'));
            assert(heard.some((message) => message.includes('The codespace left-2 could not be deleted') && message.includes('gh codespace delete -c left-2')), heard.join(' | '));
            putFake((now) => { delete now.undeletable; });
            await again.remote.tidy();
            assert(!namesThere().includes('left-2') && !notesIn(notesDir).includes('left-2.json'), 'whatever it is called by now');
            again.shutdown();
            // `codespaces`, `--stop` and `--delete` act on the codespaces the settings and notes
            // name, by their identifiers, and not on whatever carries the helper's name: not on
            // `lookalike`, and not on `busy-1` either, which a helper that still runs is using.
            const command = (...more) => spawnSync(process.execPath, [path.join(helperDir, 'lean-lens-helper.mjs'), 'codespaces', ...more, '--cache', here, '--gh', path.join(__dirname, 'fixtures', 'fake-gh.mjs')], { encoding: 'utf8' });
            from = fakeState().argv.length;
            const listed = command();
            assert.strictEqual(listed.status, 0, listed.stderr);
            assert(listed.stdout.includes(lasting) && /busy-1 .*in use by a running helper/.test(listed.stdout) && !/lookalike|mine/.test(listed.stdout), listed.stdout);
            const stoppedAll = command('--stop');
            assert(stoppedAll.stdout.includes('Left alone: busy-1'), stoppedAll.stdout + stoppedAll.stderr);
            const deletedAll = command('--delete');
            assert.strictEqual(deletedAll.status, 0, deletedAll.stderr);
            assert(deletedAll.stdout.includes(`Deleted ${lasting}`) && deletedAll.stdout.includes('Left alone: busy-1'), deletedAll.stdout);
            assert.deepStrictEqual(namesThere(), ['busy-1', 'lookalike', 'mine'].sort(), 'only the lasting codespace, which the settings name');
            for (const other of ['busy-1', 'lookalike', 'mine']) assert.deepStrictEqual(callsNaming(from, other), [], `the command asked nothing of ${other}`);
            assert(notesIn(notesDir).includes('busy-1.json'), 'and the running helper keeps its note');
            // A sandboxed run uses the codespace its own settings name, and no other: not one
            // that carries the repository's name for it (another helper's lasting codespace, with
            // other settings: the two would stop each other's runs), not a noted one whatever it
            // is called, and not the one an earlier version noted without saying that code only
            // ever ran confined in it. That one is set aside, and `codespaces` lists it.
            putFake((now) => {
              now.codespaces.find((space) => space.name === 'busy-1').displayName = cs.displayNameFor('o/r');
              for (const name of ['theirs-1', 'legacy-1']) now.codespaces.push({ name, displayName: cs.displayNameFor('o/r'), repository: 'o/r', state: 'Shutdown' });
            });
            const settings = JSON.parse(fs.readFileSync(path.join(here, 'config.json'), 'utf8'));
            settings.codespaces['o/r'] = { name: 'legacy-1', token: 'a-token-from-before' };
            // Right after the upgrade, before any run on o/r, the settings still name legacy-1 as
            // the earlier version left them: without `confined`, so not known to be a helper's.
            // `codespaces` lists it apart, and `--stop` and `--delete` leave it alone, while they
            // stop and delete fresh-1, which this version made for o/s.
            settings.codespaces['o/s'] = { name: 'fresh-1', token: 'its-own-token', confined: true };
            fs.writeFileSync(path.join(here, 'config.json'), JSON.stringify(settings));
            putFake((now) => {
              now.codespaces.find((space) => space.name === 'legacy-1').state = 'Available';
              now.codespaces.push({ name: 'fresh-1', displayName: cs.displayNameFor('o/s'), repository: 'o/s', state: 'Available' });
            });
            from = fakeState().argv.length;
            const beforeAnyRun = command();
            assert(/fresh-1 .*Available[^]*not stopped or deleted here[^]*legacy-1 .*gh codespace delete -c legacy-1/.test(beforeAnyRun.stdout), beforeAnyRun.stdout + beforeAnyRun.stderr);
            const stoppedBeforeAnyRun = command('--stop');
            assert(stoppedBeforeAnyRun.stdout.includes('Stopped fresh-1') && !stoppedBeforeAnyRun.stdout.includes('Stopped legacy-1'), stoppedBeforeAnyRun.stdout + stoppedBeforeAnyRun.stderr);
            const deletedBeforeAnyRun = command('--delete');
            assert(deletedBeforeAnyRun.stdout.includes('Deleted fresh-1') && !deletedBeforeAnyRun.stdout.includes('Deleted legacy-1'), deletedBeforeAnyRun.stdout + deletedBeforeAnyRun.stderr);
            assert.deepStrictEqual(callsNaming(from, 'fresh-1').map((argv) => argv[1]), ['stop', 'delete']);
            assert.deepStrictEqual(callsNaming(from, 'legacy-1'), [], 'nothing was asked of legacy-1');
            assert.strictEqual(fakeState().codespaces.find((space) => space.name === 'legacy-1').state, 'Available');
            assert(!namesThere().includes('fresh-1'));
            const untouched = JSON.parse(fs.readFileSync(path.join(here, 'config.json'), 'utf8'));
            assert.deepStrictEqual([untouched.codespaces, untouched.retired], [{ 'o/r': { name: 'legacy-1', token: 'a-token-from-before' } }, []], 'and the settings still name it, for the next run to retire');
            putFake((now) => { now.codespaces.find((space) => space.name === 'legacy-1').state = 'Shutdown'; });
            from = fakeState().argv.length;
            const adopting = withCodespaces({});
            adopting.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(adopting, commit);
            assert.strictEqual(adopting.status('o/r', commit).state, 'done', adopting.status('o/r', commit).error);
            const ownName = adopting.config.codespaces['o/r'].name;
            assert(!['busy-1', 'lookalike', 'theirs-1', 'legacy-1'].includes(ownName), ownName);
            assert.strictEqual(adopting.config.codespaces['o/r'].confined, true);
            assert.notStrictEqual(adopting.config.codespaces['o/r'].token, 'a-token-from-before');
            assert.strictEqual(fakeState().argv.slice(from).filter((argv) => argv[1] === 'create').length, 1, 'a codespace of its own was made');
            for (const other of ['busy-1', 'lookalike', 'theirs-1', 'legacy-1']) assert.deepStrictEqual(callsNaming(from, other), [], `nothing was asked of ${other}`);
            assert.deepStrictEqual(adopting.config.retired, [{ name: 'legacy-1', repo: 'o/r' }]);
            assert(heard.some((message) => message.includes('the codespace legacy-1, which an earlier version of the helper used, is not used any more')), heard.join(' | '));
            // The next run uses the one it made, again.
            adopting.start({ repo: 'o/r', sha: commit, pr: 3, paths: ['A.lean'] });
            await finish(adopting, commit);
            assert.strictEqual(adopting.config.codespaces['o/r'].name, ownName);
            assert.strictEqual(fakeState().argv.slice(from).filter((argv) => argv[1] === 'create').length, 1);
            // With a sandbox asked for and none working in the codespace, nothing runs there,
            // whether or not the reader may push to the repository (they may not, here).
            adopting.shutdown();
            await portFree();
            const unconfined = withCodespaces({ codespaces: ghWith({
              after: (argv, result) => (argv[1] === 'ssh' ? Object.assign({}, result, { stdout: result.stdout.replace(/^(LEANLENS READY .*"sandbox":)"[a-z]+"/m, '$1"none"') }) : result),
            }) });
            from = fakeState().argv.length;
            unconfined.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(unconfined, commit);
            assert(/has no working sandbox, so a pull request's code is not run there.*--no-sandbox/.test(unconfined.status('o/r', commit).error), unconfined.status('o/r', commit).error);
            assert(!fakeState().argv.slice(from).some((argv) => argv[1] === 'ports' || argv[1] === 'delete' || argv[1] === 'create'), 'no run was handed over, and the codespace stays for when the sandbox works');
            unconfined.shutdown();
            await portFree();
            // The set-aside codespace may be one of the reader's that an earlier version took over
            // by its name, not one a helper made. The command lists it apart, with what deletes
            // it, and neither stops nor deletes it with the others; the new one it does.
            putFake((now) => { now.codespaces.find((space) => space.name === 'legacy-1').state = 'Available'; });
            from = fakeState().argv.length;
            const listedApart = command();
            assert(/not stopped or deleted here/.test(listedApart.stdout) && /legacy-1 .*gh codespace delete -c legacy-1/.test(listedApart.stdout), listedApart.stdout + listedApart.stderr);
            const stoppedApart = command('--stop');
            assert(stoppedApart.stdout.includes('Left alone: busy-1') && !stoppedApart.stdout.includes('Stopped legacy-1'), stoppedApart.stdout + stoppedApart.stderr);
            const cleared = command('--delete');
            assert(cleared.stdout.includes(`Deleted ${ownName}`) && !cleared.stdout.includes('Deleted legacy-1') && cleared.stdout.includes('Left alone: busy-1'), cleared.stdout + cleared.stderr);
            assert(/legacy-1 .*gh codespace delete -c legacy-1/.test(cleared.stdout), cleared.stdout);
            assert.deepStrictEqual(callsNaming(from, 'legacy-1'), [], 'nothing was asked of legacy-1');
            assert.deepStrictEqual(namesThere(), ['busy-1', 'legacy-1', 'lookalike', 'mine', 'theirs-1'].sort());
            assert.strictEqual(fakeState().codespaces.find((space) => space.name === 'legacy-1').state, 'Available');
            assert.deepStrictEqual(JSON.parse(fs.readFileSync(path.join(here, 'config.json'), 'utf8')).retired, [{ name: 'legacy-1', repo: 'o/r' }], 'and it stays listed');
            for (const name of ['mine.json', 'other.json', 'busy-1.json']) fs.rmSync(path.join(notesDir, name));
            putFake((now) => { now.codespaces = now.codespaces.filter((space) => space.name === 'mine'); });
            // A repository that allows only a larger machine (mathlib4 does) gets that one, and the
            // log says so. A machine asked for by name is not swapped for another.
            fake = fakeState();
            fake.machines = ['standardLinux32gb', 'premiumLinux'];
            fs.writeFileSync(path.join(fakeDir, 'state.json'), JSON.stringify(fake));
            const h12 = withCodespaces({});
            h12.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(h12, commit);
            assert.strictEqual(h12.status('o/r', commit).state, 'done', h12.status('o/r', commit).error);
            assert.strictEqual(fakeState().codespaces.find((space) => space.displayName === 'Lean Lens r').machine, 'standardLinux32gb');
            assert(heard.some((message) => message.includes('needs a larger codespace than the smallest: using standardLinux32gb')), heard.join(' | '));
            h12.shutdown();
            await spaces.remove(fakeState().codespaces.find((space) => space.displayName === 'Lean Lens r').name);
            const h13 = withCodespaces({ machine: 'largeLinux' });
            h13.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(h13, commit);
            assert(/no such machine for the repository: largeLinux/.test(h13.status('o/r', commit).error), h13.status('o/r', commit).error);
            h13.shutdown();
            // GitHub may take long to set a codespace up (a repository's own dev container): the
            // helper waits. If that setup failed, GitHub starts the codespace in recovery mode,
            // where Lean cannot run: the helper says so, stops it, and names the way out.
            fake = fakeState();
            delete fake.machines;
            fake.slow = 3;
            fs.writeFileSync(path.join(fakeDir, 'state.json'), JSON.stringify(fake));
            const h14 = withCodespaces({ retryMs: 10 });
            h14.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
            await finish(h14, commit);
            assert.strictEqual(h14.status('o/r', commit).state, 'done', h14.status('o/r', commit).error);
            assert(heard.some((message) => message.includes('Waiting for GitHub to set up the codespace')), heard.join(' | '));
            h14.shutdown();
            fs.writeFileSync(path.join(root, 'recovery-reason'), 'Error code: 1302 (UnifiedContainersErrorFatalCreatingContainer)');
            process.env.LEAN_LENS_RECOVERY_FILE = path.join(root, 'recovery-reason');
            try {
              const h15 = withCodespaces({ retryMs: 10 });
              h15.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
              await finish(h15, commit);
              const refusal = h15.status('o/r', commit).error;
              assert(/recovery mode/.test(refusal) && /Error code: 1302/.test(refusal) && /--here o\/r/.test(refusal), refusal);
              assert.strictEqual(fakeState().codespaces.find((space) => space.displayName === 'Lean Lens r').state, 'Shutdown', 'not left running');
              h15.shutdown();
              // --here: that repository runs on this machine, whatever its codespace is like.
              const creations = fakeState().calls.filter((call) => call === 'codespace ssh').length;
              const h16 = withCodespaces({ here: ['o/r'], keepBuilds: true });
              h16.start({ repo: 'o/r', sha: commit, pr: null, paths: ['A.lean'] });
              await finish(h16, commit);
              assert.strictEqual(h16.fileState('o/r', commit, 'A.lean').error, 'This file is not inside a Lake project');
              assert(fs.existsSync(path.join(copyIn(here), 'A.lean')), 'its copy is on this machine');
              assert.strictEqual(fakeState().calls.filter((call) => call === 'codespace ssh').length, creations, 'and no codespace was touched');
              h16.shutdown();
              fs.rmSync(path.join(here, 'repos'), { recursive: true, force: true });
            } finally {
              delete process.env.LEAN_LENS_RECOVERY_FILE;
            }
            // Without the scope, it says what to run.
            fake = fakeState();
            fake.scope = false;
            fs.writeFileSync(path.join(fakeDir, 'state.json'), JSON.stringify(fake));
            await assert.rejects(withCodespaces({}).remote.check(), /gh auth refresh -h github\.com -s codespace/);
            await assert.rejects(withCodespaces({ gh: path.join(root, 'no-such-gh') }).remote.check(), /not installed/);
            assert.throws(() => withCodespaces({ machine: 'big; rm -rf' }), /Not a codespace machine name/);
          } finally {
            // Whatever happened above, no helper is left running "in a codespace", and no forwarding.
            if (typeof remotePort === 'number') spawnSync('pkill', ['-f', `ports forward ${remotePort}:`]);
            for (const name of fs.existsSync(path.join(fakeDir, 'homes')) ? fs.readdirSync(path.join(fakeDir, 'homes')) : []) {
              try { process.kill(Number(fs.readFileSync(path.join(fakeDir, 'homes', name, '.lean-lens', 'helper.pid'), 'utf8')), 'SIGKILL'); } catch { /* it has stopped */ }
            }
            if (before === undefined) delete process.env.FAKE_GH_DIR; else process.env.FAKE_GH_DIR = before;
          }
        }
      }
    } finally {
      fs.rmSync(root, { recursive: true, force: true });
    }

    // --- The worker: asks the helper, keeps a file's data once Lean has run.
    const send = (message, sender = EXTENSION_PAGE) => new Promise((resolve) => workerListeners[0](message, sender, resolve));
    const calls = [];
    const redirectable = []; // requests to the helper that would follow a redirect
    let fileAnswer = { state: 'missing' };
    // A helper as it answers (see `handle` in helper/lean-lens-helper.mjs), keeping what it was
    // allowed and what it started. A `legacy` one is from before results were kept by where a
    // commit is read (as on 0b1648d): it takes `/allow` and `/run`, ignores `pr` and `side`,
    // checks the repository and commit before it looks at the route, and answers in the same
    // form, without saying who it is.
    const mockHelper = (legacy) => {
      const helper = { legacy, allow: ['o/r'], started: [] };
      const routes = legacy ? { allow: '/allow', run: '/run' } : { allow: '/v2/allow', run: '/v2/run' };
      helper.answer = (pathname, body) => {
        const json = (status, value) => ({ status, value: legacy ? value : Object.assign({ helper: 2 }, value) });
        const request = body || {};
        if (pathname === '/status') return json(200, { ok: true, name: 'lean-lens-helper', version: legacy ? 1 : 2, allow: helper.allow });
        if (pathname === routes.allow) {
          if (!helper.allow.includes(request.repo)) helper.allow.push(request.repo);
          return json(200, { ok: true, allow: helper.allow });
        }
        if (!/^[\w.-]+\/[\w.-]+$/.test(request.repo || '') || !/^[0-9a-f]{40}$/.test(request.sha || '')) return json(400, { error: 'Bad repository or commit' });
        if (legacy && !helper.allow.includes(request.repo)) return json(403, { state: 'not_allowed', repo: request.repo });
        if (pathname === routes.run) {
          helper.started.push(request);
          return json(200, { state: 'pending', phase: 'queued', message: 'Waiting for the previous run', done: 0, total: 2 });
        }
        if (pathname === '/file') return json(200, request.path === 'Old.lean' ? { state: 'ready', data: { version: 1 } } : (helper.fileAnswer || fileAnswer));
        return json(404, { error: 'Unknown request' });
      };
      return helper;
    };
    // The helpers by address, and something to do while the next request is under way.
    const helpers = { '127.0.0.1:5326': mockHelper(false) };
    let whileAsked = null;
    context.URL = URL;
    context.AbortController = AbortController;
    context.fetch = async (url, init = {}) => {
      const u = new URL(url);
      const helper = helpers[u.host]; // (the one listening when the request is made answers it)
      if (!helper) throw new TypeError('Failed to fetch');
      const body = init.body ? JSON.parse(init.body) : null;
      calls.push({ host: u.host, path: u.pathname, body });
      if (init.redirect !== 'error') redirectable.push(u.pathname);
      if (whileAsked) { const then = whileAsked; whileAsked = null; await then(); }
      if ((init.headers || {})['X-Lean-Lens-Token'] !== (helper.token || 'tok')) return { ok: false, status: 401, json: async () => ({ error: 'no' }) };
      const { status, value } = helper.answer(u.pathname, body);
      return { ok: status >= 200 && status < 300, status, json: async () => value };
    };
    const settingsWith = (extra) => send({ action: 'SET_SETTINGS', settings: Object.assign({ enableHelper: true, helperUrl: 'http://127.0.0.1:5326', helperToken: 'tok' }, extra) });
    const fileRef = { owner: 'o', repo: 'r', pr: '7', sha: 'a'.repeat(40), side: 'right', path: 'Sample.lean', line: 4 };
    const hover = (extra = {}) => send(Object.assign({ action: 'EXACT_HOVER', fileRef, column: col(4, 'double', 1), columnEnd: col(4, 'double', 1) + 6, caret: col(4, 'double', 1) + 2 }, extra));
    try {
      await settingsWith({});
      let res = await hover();
      assert.strictEqual(res.state, 'missing');
      assert.strictEqual(res.repo, 'o/r');
      assert.strictEqual(res.sha, 'a'.repeat(40));
      assert.strictEqual(JSON.stringify(calls[0].body), JSON.stringify({ repo: 'o/r', sha: 'a'.repeat(40), pr: 7, side: 'head', path: 'Sample.lean' }), 'with where the commit is read');
      const run = await send({ action: 'HELPER_RUN', owner: 'o', repo: 'r', pr: '7', sha: 'a'.repeat(40), paths: ['Sample.lean', 'Other.lean'] });
      assert.strictEqual(run.state, 'pending');
      assert.strictEqual(JSON.stringify(calls[calls.length - 1]), JSON.stringify({ host: '127.0.0.1:5326', path: '/v2/run', body: { repo: 'o/r', sha: 'a'.repeat(40), pr: 7, paths: ['Sample.lean', 'Other.lean'] } }));
      const allowFirst = calls.length;
      const allowed = await send({ action: 'HELPER_RUN', owner: 'o', repo: 'r', sha: 'a'.repeat(40), paths: ['Sample.lean'], allow: true });
      assert.strictEqual(allowed.state, 'pending');
      assert.deepStrictEqual(calls.slice(allowFirst).map((call) => call.path), ['/v2/allow', '/v2/run'], 'allowing comes first, and nothing else is asked');
      // The page says which side of the pull request a run is for, and the helper is told.
      for (const [side, told] of [['head', 'head'], ['base', 'base'], ['right', 'head'], ['left', 'base'], ['other', undefined]]) {
        await send({ action: 'HELPER_RUN', owner: 'o', repo: 'r', pr: '7', side, sha: 'a'.repeat(40), paths: ['Sample.lean'] });
        assert.strictEqual(JSON.stringify(calls[calls.length - 1].body), JSON.stringify({ repo: 'o/r', sha: 'a'.repeat(40), pr: 7, side: told, paths: ['Sample.lean'] }));
      }
      await send({ action: 'HELPER_RUN', owner: 'o', repo: 'r', side: 'head', sha: 'a'.repeat(40), paths: ['Sample.lean'] });
      assert.strictEqual(JSON.stringify(calls[calls.length - 1].body), JSON.stringify({ repo: 'o/r', sha: 'a'.repeat(40), paths: ['Sample.lean'] }), 'no side without a pull request');
      fileAnswer = { state: 'ready', data };
      res = await hover();
      assert.strictEqual(res.state, 'ready', 'asked again after a run was started');
      assert.strictEqual(res.token.typeSignature, 'double (n : Nat) : Nat');
      const before = calls.length;
      fileAnswer = { state: 'missing' };
      res = await hover({ fileRef: Object.assign({}, fileRef, { line: 5 }), column: col(5, 'unfold'), columnEnd: col(5, 'unfold') + 6, caret: col(5, 'unfold') });
      assert.strictEqual(res.goals.tactic, 'unfold double');
      assert.strictEqual(calls.length, before, 'a commit\'s file is fetched once');
      // Once for each place it is read: what pull request 7's own side was given is not what
      // another pull request, or a base side, is shown for the same commit and file.
      res = await hover({ fileRef: Object.assign({}, fileRef, { pr: '8' }) });
      assert.strictEqual(res.state, 'missing', 'pull request 8 is not shown what 7 was given');
      assert.strictEqual(JSON.stringify(calls[calls.length - 1].body), JSON.stringify({ repo: 'o/r', sha: 'a'.repeat(40), pr: 8, side: 'head', path: 'Sample.lean' }));
      res = await hover({ fileRef: Object.assign({}, fileRef, { side: 'left' }) });
      assert.strictEqual(res.state, 'missing', 'nor is the base side');
      assert.strictEqual(JSON.stringify(calls[calls.length - 1].body), JSON.stringify({ repo: 'o/r', sha: 'a'.repeat(40), pr: 7, side: 'base', path: 'Sample.lean' }));
      const asked = calls.length;
      res = await hover({ fileRef: Object.assign({}, fileRef, { pr: undefined }) });
      assert.strictEqual(res.state, 'missing', 'nor the commit outside a pull request');
      assert.strictEqual(calls.length, asked, 'which is the commit on its own, as a base side is: the answer just given');
      assert.strictEqual((await send({ action: 'EXACT_STEPS', fileRef: Object.assign({}, fileRef, { line: 5 }), index: 0 })).steps.length > 0, true, 'the steps of a proof come from the same data');
      const stepsBefore = calls.length;
      await new Promise((resolve) => setTimeout(resolve, 1100)); // (a "not there yet" answer is asked for again after a second)
      assert.strictEqual((await send({ action: 'EXACT_STEPS', fileRef: Object.assign({}, fileRef, { pr: '8', line: 5 }), index: 0 })).steps.length, 0, 'and are 7\'s alone too');
      assert.strictEqual(JSON.stringify(calls[calls.length - 1].body), JSON.stringify({ repo: 'o/r', sha: 'a'.repeat(40), pr: 8, side: 'head', path: 'Sample.lean' }));
      assert.strictEqual(calls.length, stepsBefore + 1);
      assert.strictEqual((await hover()).state, 'ready', 'pull request 7 still has its own');
      res = await hover({ fileRef: Object.assign({}, fileRef, { path: 'Old.lean' }) });
      assert.strictEqual(res.state, 'error', 'data in another format is not used');
      assert.strictEqual((await send({ action: 'TEST_HELPER', url: 'http://127.0.0.1:5326', token: 'tok' })).success, true);
      assert.strictEqual((await send({ action: 'TEST_HELPER', url: 'http://127.0.0.1:5326', token: 'bad' })).state, 'unauthorized');
      // The extension was updated and the helper was not: an older one is still running. What
      // it has is one result for a commit, whichever pull request's code made it, and it runs
      // code where it always did. Nothing it has is shown and nothing is started on it; the
      // reader is told to replace it.
      const current = helpers['127.0.0.1:5326'];
      const legacy = helpers['127.0.0.1:5326'] = mockHelper(true);
      fileAnswer = { state: 'ready', data };
      const onLegacy = { fileRef: Object.assign({}, fileRef, { path: 'Legacy.lean' }) };
      res = await hover(onLegacy);
      assert.strictEqual(res.state, 'outdated', 'its result is not shown');
      assert(!res.token && !res.data && !res.goals);
      assert.strictEqual((await send({ action: 'EXACT_STEPS', fileRef: Object.assign({}, onLegacy.fileRef, { line: 5 }), index: 0 })).steps.length, 0);
      fileAnswer = { state: 'missing' };
      assert.strictEqual((await hover({ fileRef: Object.assign({}, fileRef, { path: 'LegacyMissing.lean' }) })).state, 'outdated', 'nor is "Run Lean" offered');
      // It is asked to run and to allow where it has nothing to do so: it refuses (404 for a
      // repository it allows, 403 for one it does not, 400 for an allowing, which has no
      // commit), and does nothing.
      for (const [repo, allow, asked] of [['r', false, ['/v2/run']], ['r', true, ['/v2/allow']], ['new', false, ['/v2/run']], ['new', true, ['/v2/allow']]]) {
        const from = calls.length;
        const refused = await send({ action: 'HELPER_RUN', owner: 'o', repo, pr: '7', side: 'head', sha: 'a'.repeat(40), paths: ['Legacy.lean'], allow });
        assert.strictEqual(refused.state, 'outdated', `o/${repo}, allow: ${allow}`);
        assert.deepStrictEqual(calls.slice(from).map((call) => call.path), asked);
      }
      assert.deepStrictEqual(legacy.allow, ['o/r'], 'it allowed nothing, which it would have done and kept');
      assert.deepStrictEqual(legacy.started, [], 'and started nothing');
      const tested = await send({ action: 'TEST_HELPER', url: 'http://127.0.0.1:5326', token: 'tok' });
      assert.strictEqual(tested.success, false);
      assert.strictEqual(tested.state, 'outdated', 'Test Connection says so');
      // Replaced by the current helper: its answers are used, and the refusal was not kept.
      helpers['127.0.0.1:5326'] = current;
      fileAnswer = { state: 'ready', data };
      assert.strictEqual((await send({ action: 'HELPER_RUN', owner: 'o', repo: 'r', pr: '7', side: 'head', sha: 'a'.repeat(40), paths: ['Legacy.lean'] })).state, 'pending');
      assert.strictEqual((await hover(onLegacy)).state, 'ready');
      const allowNow = calls.length;
      assert.strictEqual((await send({ action: 'HELPER_RUN', owner: 'o', repo: 'r', pr: '7', side: 'head', sha: 'a'.repeat(40), paths: ['Legacy.lean'], allow: true })).state, 'pending');
      assert.deepStrictEqual(calls.slice(allowNow).map((call) => call.path), ['/v2/allow', '/v2/run']);
      // An older helper takes the address while a run is being asked for: the reader stopped
      // this one and started the old one again, just after the first request of it. That an
      // answer said `helper: 2` holds for that answer alone: what follows it is not anything
      // the older helper can carry out either.
      for (const [repo, allow] of [['r', false], ['swap', true]]) {
        const swapped = mockHelper(true);
        whileAsked = () => { helpers['127.0.0.1:5326'] = swapped; };
        const raced = await send({ action: 'HELPER_RUN', owner: 'o', repo, pr: '7', side: 'head', sha: 'a'.repeat(40), paths: ['A.lean'], allow });
        assert.deepStrictEqual(swapped.started, [], `the older helper started nothing (o/${repo}, allow: ${allow})`);
        assert.deepStrictEqual(swapped.allow, ['o/r'], `and allowed nothing (o/${repo}, allow: ${allow})`);
        assert.strictEqual(raced.state, allow ? 'outdated' : 'pending', JSON.stringify(raced));
        helpers['127.0.0.1:5326'] = current;
      }
      // The options name another helper while the allowing is under way: the run goes to the
      // helper that was allowed the repository, the one the options named at the click, and
      // the other one is asked nothing (current or older).
      for (const legacyOther of [false, true]) {
        const other = helpers['127.0.0.1:5327'] = mockHelper(legacyOther);
        const startedHere = current.started.length;
        const from = calls.length;
        whileAsked = () => settingsWith({ helperUrl: 'http://127.0.0.1:5327' });
        const run = await send({ action: 'HELPER_RUN', owner: 'o', repo: 'r', pr: '7', side: 'head', sha: 'a'.repeat(40), paths: ['A.lean'], allow: true });
        assert.deepStrictEqual(calls.slice(from).map((call) => `${call.host}${call.path}`), ['127.0.0.1:5326/v2/allow', '127.0.0.1:5326/v2/run'], `the run goes where the allowing went (the other helper ${legacyOther ? 'older' : 'current'})`);
        assert.strictEqual(run.state, 'pending');
        assert.strictEqual(current.started.length, startedHere + 1);
        assert.deepStrictEqual([other.started, other.allow], [[], ['o/r']], 'the other helper was asked nothing');
        await settingsWith({});
        delete helpers['127.0.0.1:5327'];
      }
      // The token goes only to a helper on this machine, and only the extension's pages see it.
      for (const url of ['https://evil.example:5326', 'http://127.0.0.1.evil.example:5326', 'http://192.168.1.2:5326', 'file:///x']) {
        assert.strictEqual((await send({ action: 'TEST_HELPER', url, token: 'tok' })).state, 'not_local', url);
      }
      assert.strictEqual((await send({ action: 'GET_SETTINGS' })).settings.helperToken, 'tok', 'the options page sees the token');
      const inPage = (await send({ action: 'GET_SETTINGS' }, GITHUB_TAB)).settings;
      assert(inPage.enableHelper && !('helperToken' in inPage), 'a GitHub page gets the settings without the token');
      // Nor is the token where a page's script could read it itself (`chrome.storage.local`),
      // or anything else that decides where the token goes: those are in the extension's own
      // IndexedDB, and the other settings stay where they were.
      await settingsWith({ theme: 'dark' });
      assert.deepStrictEqual(fakeStorage.lean_lens_settings, { theme: 'dark' });
      assert.deepStrictEqual(fakePrivate.lean_lens_private.values.helper_settings, { enableHelper: true, helperUrl: 'http://127.0.0.1:5326', helperToken: 'tok' });
      assert(!JSON.stringify(fakeStorage).includes('tok'), 'the token is nowhere in chrome.storage.local');
      // A redirect from the helper's address is an error, not somewhere else to send the token:
      // the request fails as the browser makes it fail.
      const fetchBefore = context.fetch;
      context.fetch = async (url, init) => { if (init.redirect === 'error') throw new TypeError('Failed to fetch'); return fetchBefore('http://127.0.0.1:5326/status', init); };
      assert.strictEqual((await send({ action: 'TEST_HELPER', url: 'http://127.0.0.1:5326', token: 'tok' })).state, 'offline');
      context.fetch = fetchBefore;
      assert(calls.length > 5);
      assert.deepStrictEqual(redirectable, [], 'no request that carries the token follows a redirect');

      // --- A browser that had the token in `chrome.storage.local` (saved by an earlier version)
      // and cannot close that to content scripts (Firefox has no `setAccessLevel`): when the
      // extension is updated, the token is moved out of there, and still used.
      {
        const HELPER = { enableHelper: true, helperUrl: 'http://127.0.0.1:5326', helperToken: 'tok' };
        const earlier = () => ({ lean_lens_settings: Object.assign({ theme: 'dark' }, HELPER), cache_x: { kept: true } });
        const recordIn = (idb) => idb.lean_lens_private && idb.lean_lens_private.values.helper_settings;
        const settingsOf = async (worker, sender) => (await worker({ action: 'GET_SETTINGS' }, sender)).settings;
        const local = earlier();
        const idb = {};
        const asked = [];
        const helperFetch = async (url, init) => { asked.push(init.headers['X-Lean-Lens-Token']); return fetchBefore(url, init); };
        let worker = startWorker({ local, idb, fetch: helperFetch, installed: 'update' });
        const [first, second] = await Promise.all([worker({ action: 'GET_SETTINGS' }), worker({ action: 'GET_SETTINGS' }, GITHUB_TAB)]);
        assert.deepStrictEqual([first.settings.helperToken, first.helperKept], ['tok', 'saved'], 'the options page still shows the token');
        assert(second.settings.enableHelper && second.settings.theme === 'dark' && !('helperToken' in second.settings) && !('helperKept' in second));
        assert.deepStrictEqual(local, { lean_lens_settings: { theme: 'dark' }, cache_x: { kept: true } }, 'the old copy is gone, the rest is as it was');
        assert.deepStrictEqual(recordIn(idb), HELPER);
        // The worker stops and starts again (an event page does): the token is read from there.
        worker = startWorker({ local, idb, fetch: helperFetch });
        assert.strictEqual((await worker({ action: 'HELPER_RUN', owner: 'o', repo: 'r', sha: 'a'.repeat(40), paths: ['Sample.lean'] })).state, 'pending');
        assert.deepStrictEqual(asked, ['tok'], 'and goes to the helper as before');
        // What a page's script writes there afterwards is not taken for the helper's settings,
        // now or at the next update.
        const planted = { enableHelper: true, helperUrl: 'http://127.0.0.1:9999', helperToken: 'theirs' };
        for (const installed of [undefined, 'update']) {
          local.lean_lens_settings = Object.assign({ theme: 'light' }, planted);
          const after = await settingsOf(startWorker({ local, idb, installed }));
          assert.deepStrictEqual([after.theme, after.helperUrl, after.helperToken], ['light', 'http://127.0.0.1:5326', 'tok']);
          assert.deepStrictEqual(local.lean_lens_settings, { theme: 'light' });
        }
        // Saved under the extension's former name: moved the same way.
        const former = { verso_settings: earlier().lean_lens_settings };
        const formerIdb = {};
        assert.strictEqual((await settingsOf(startWorker({ local: former, idb: formerIdb, installed: 'update' }))).helperToken, 'tok');
        assert.deepStrictEqual(former, { lean_lens_settings: { theme: 'dark' } });
        assert.strictEqual(recordIn(formerIdb).helperToken, 'tok');

        // Only an update moves anything. A new installation gives the private store an empty
        // record, and what a page's script then plants is not used, by that worker, by a later
        // one, or at an update. Nor is it when the store is found empty with no update under
        // way (its data were cleared, say).
        const fresh = {};
        const freshIdb = {};
        worker = startWorker({ local: fresh, idb: freshIdb, installed: 'install' });
        await tick(20);
        assert.deepStrictEqual(recordIn(freshIdb), {}, 'the private store has its record from installation');
        for (const reader of [worker, startWorker({ local: fresh, idb: freshIdb }), startWorker({ local: fresh, idb: freshIdb, installed: 'update' })]) {
          fresh.lean_lens_settings = Object.assign({ theme: 'light' }, planted);
          const got = await settingsOf(reader);
          assert.deepStrictEqual([got.theme, got.enableHelper, got.helperUrl, got.helperToken], ['light', false, 'http://127.0.0.1:5326', ''], 'planted settings are not adopted');
          assert.deepStrictEqual(recordIn(freshIdb), {});
        }
        const cleared = { lean_lens_settings: Object.assign({ theme: 'light' }, planted) };
        const clearedIdb = {};
        worker = startWorker({ local: cleared, idb: clearedIdb });
        assert.deepStrictEqual([(await settingsOf(worker)).helperToken, (await settingsOf(worker)).enableHelper], ['', false], 'nor with the private store empty');
        assert.strictEqual(recordIn(clearedIdb), undefined);

        // An update during which the private store fails: the settings are taken out of
        // `chrome.storage.local` at once, kept where no page's script reads them (session
        // storage, else the worker's memory), and moved from there once the store works. What
        // a page's script plants meanwhile is not taken, nor is it by a second update.
        {
          const late = earlier();
          const lateIdb = {};
          const flaky = { failing: true };
          const clock = { ahead: 0 };
          const session = {};
          worker = startWorker({ local: late, idb: lateIdb, trouble: flaky, clock, session, installed: 'update' });
          const shown = await worker({ action: 'GET_SETTINGS' });
          assert.deepStrictEqual([shown.settings.helperToken, shown.helperKept], ['', 'unread']);
          assert.deepStrictEqual(late, { lean_lens_settings: { theme: 'dark' }, cache_x: { kept: true } }, 'the token is out of chrome.storage.local at once');
          assert.strictEqual((await worker({ action: 'SET_SETTINGS', settings: { theme: 'light' } })).helperKept, undefined);
          assert.deepStrictEqual(late.lean_lens_settings, { theme: 'light' });
          late.lean_lens_settings = Object.assign({ theme: 'light' }, planted);
          worker = startWorker({ local: late, idb: lateIdb, trouble: flaky, clock, session, installed: 'update' });
          assert.strictEqual((await settingsOf(worker)).helperToken, '');
          assert.deepStrictEqual(late.lean_lens_settings, { theme: 'light' }, 'and what is planted there goes too');
          flaky.failing = false;
          clock.ahead = 60 * 1000;
          worker = startWorker({ local: late, idb: lateIdb, trouble: flaky, clock, session }); // (also after the worker restarted)
          assert.strictEqual((await settingsOf(worker)).helperToken, 'tok', 'the settings taken at the update are moved');
          assert.deepStrictEqual(late.lean_lens_settings, { theme: 'light' });
          assert.deepStrictEqual(recordIn(lateIdb), HELPER);
          assert.deepStrictEqual(session, {});
          // Without session storage they are held in the worker's memory: moved by that worker
          // once the store works, and lost if it stops first (the token is then pasted again).
          for (const stops of [false, true]) {
            const bareLocal = earlier();
            const bareIdb = {};
            const down = { failing: true };
            const later = { ahead: 0 };
            worker = startWorker({ local: bareLocal, idb: bareIdb, trouble: down, clock: later, session: null, installed: 'update' });
            assert.strictEqual((await settingsOf(worker)).helperToken, '');
            assert.deepStrictEqual(bareLocal.lean_lens_settings, { theme: 'dark' }, 'out of chrome.storage.local at once here too');
            down.failing = false;
            later.ahead = 60 * 1000;
            if (stops) worker = startWorker({ local: bareLocal, idb: bareIdb, trouble: down, clock: later, session: null });
            assert.strictEqual((await settingsOf(worker)).helperToken, stops ? '' : 'tok');
            assert.deepStrictEqual(recordIn(bareIdb), stops ? undefined : HELPER);
          }
        }

        // A private store that never answers is given up on after a few seconds, like one that
        // fails: the settings are still read, and saved for the session.
        const stuck = { silent: true };
        const stuckLocal = { lean_lens_settings: { theme: 'dark' } };
        worker = startWorker({ local: stuckLocal, idb: {}, trouble: stuck, session: {} });
        const answered = await Promise.race([worker({ action: 'GET_SETTINGS' }), tick(2000).then(() => null)]);
        assert(answered && answered.settings.theme === 'dark' && answered.settings.helperToken === '' && answered.helperKept === 'unread', 'the settings are read although the private store is silent');
        assert.strictEqual((await worker({ action: 'SET_SETTINGS', settings: { theme: 'dark', helperToken: 'new' } })).helperKept, 'session');

        // A private store that fails for a while, with the helper's settings in it. The options
        // page, opened then, is told they could not be read, and so sends none when it saves
        // the others: the record stays, whichever worker gets that save, and is read again once
        // the store works.
        {
          const flakyIdb = { lean_lens_private: { values: { helper_settings: Object.assign({}, HELPER) } } };
          const flakyLocal = { lean_lens_settings: { theme: 'dark' } };
          const flaky = { failing: true };
          const clock = { ahead: 0 };
          worker = startWorker({ local: flakyLocal, idb: flakyIdb, trouble: flaky, clock });
          const blank = await worker({ action: 'GET_SETTINGS' });
          assert.deepStrictEqual([blank.settings.enableHelper, blank.settings.helperToken, blank.helperKept], [false, '', 'unread']);
          flaky.failing = false;
          assert.strictEqual((await settingsOf(worker)).helperToken, '', 'not tried again at once');
          // (The page's save reaches a worker started since, which never saw the failure.)
          const next = startWorker({ local: flakyLocal, idb: flakyIdb, trouble: flaky, clock });
          assert.strictEqual((await settingsOf(next)).helperToken, 'tok');
          assert.strictEqual((await next({ action: 'SET_SETTINGS', settings: { theme: 'light', hoverDelay: 300 } })).helperKept, undefined);
          assert.deepStrictEqual(recordIn(flakyIdb), HELPER, 'the record is not replaced by the blanks that were shown');
          clock.ahead = 60 * 1000;
          const again = await settingsOf(worker);
          assert.deepStrictEqual([again.theme, again.enableHelper, again.helperToken], ['light', true, 'tok']);
        }

        // A save the private store does not take, after it was read: what was saved is what is
        // read from then on (the helper switched off stays off), by this worker and the next,
        // and it reaches the store when the store works again.
        {
          const downIdb = { lean_lens_private: { values: { helper_settings: Object.assign({}, HELPER) } } };
          const down = {};
          const clock = { ahead: 0 };
          const session = {};
          const changed = { enableHelper: false, helperUrl: 'http://127.0.0.1:5326', helperToken: 'new' };
          worker = startWorker({ local: {}, idb: downIdb, trouble: down, clock, session, fetch: helperFetch });
          assert.strictEqual((await settingsOf(worker)).helperToken, 'tok');
          down.failing = true;
          assert.strictEqual((await worker({ action: 'SET_SETTINGS', settings: Object.assign({ theme: 'dark' }, changed) })).helperKept, 'session');
          for (const reader of [worker, startWorker({ local: {}, idb: downIdb, trouble: down, clock, session })]) {
            const got = await reader({ action: 'GET_SETTINGS' });
            assert.deepStrictEqual([got.settings.enableHelper, got.settings.helperToken, got.helperKept], [false, 'new', 'session'], 'the save is not undone by the older record');
          }
          assert.deepStrictEqual(recordIn(downIdb), HELPER);
          down.failing = false;
          clock.ahead = 60 * 1000;
          const got = await worker({ action: 'GET_SETTINGS' });
          assert.deepStrictEqual([got.settings.helperToken, got.helperKept], ['new', 'saved']);
          assert.deepStrictEqual(recordIn(downIdb), changed);
          assert.deepStrictEqual(session, {});
        }

        // No IndexedDB for the extension. What `chrome.storage.local` has for the helper is not
        // used, and is removed at once: after an update it is kept for the session in case the
        // store comes back, until the helper's settings are saved anew or the browser restarts.
        // What is saved is kept for the session, where content scripts cannot read, and the
        // page is told.
        const bare = earlier();
        const session = {};
        worker = startWorker({ local: bare, idb: null, session, installed: 'update' });
        assert.strictEqual((await settingsOf(worker)).helperToken, '');
        assert.strictEqual((await worker({ action: 'SET_SETTINGS', settings: Object.assign({ theme: 'dark' }, HELPER, { helperToken: 'new' }) })).helperKept, 'session');
        assert.strictEqual((await settingsOf(startWorker({ local: bare, idb: null, session }))).helperToken, 'new');
        assert.deepStrictEqual(bare.lean_lens_settings, { theme: 'dark' });
        assert(!JSON.stringify(bare).includes('new'));
        const restarted = earlier();
        assert.strictEqual((await settingsOf(startWorker({ local: restarted, idb: null, session: {} }))).helperToken, '');
        assert.deepStrictEqual(restarted.lean_lens_settings, { theme: 'dark' });
        // Not even session storage: what is saved lasts as long as the worker does.
        const none = earlier();
        worker = startWorker({ local: none, idb: null, session: null });
        assert.strictEqual((await settingsOf(worker)).helperToken, '');
        assert.deepStrictEqual(none.lean_lens_settings, { theme: 'dark' });
        assert.strictEqual((await worker({ action: 'SET_SETTINGS', settings: { helperToken: 'new' } })).helperKept, 'memory');
        assert.strictEqual((await settingsOf(worker)).helperToken, 'new');
        assert.strictEqual((await settingsOf(startWorker({ local: none, idb: null, session: null }))).helperToken, '');
        assert.strictEqual((await startWorker({ local: {}, idb: {} })({ action: 'SET_SETTINGS', settings: { helperToken: 'kept' } })).helperKept, 'saved');
      }
      // A result is the helper's that gave it. Helper A has one ready for a file; the options
      // are switched to helper B, which has none: the first hover after that asks B, and shows
      // what B says. The same for another token at the same address (another helper started
      // on that port). Back to A, its result is asked for again.
      {
        const a = helpers['127.0.0.1:5326'];
        const switched = { fileRef: Object.assign({}, fileRef, { path: 'Switched.lean' }) };
        fileAnswer = { state: 'ready', data };
        assert.strictEqual((await hover(switched)).state, 'ready', 'A has it');
        const b = helpers['127.0.0.1:5327'] = mockHelper(false);
        b.fileAnswer = { state: 'missing' };
        await settingsWith({ helperUrl: 'http://127.0.0.1:5327' });
        let from = calls.length;
        assert.strictEqual((await hover(switched)).state, 'missing', 'B has nothing for it');
        assert.deepStrictEqual(calls.slice(from).map((call) => `${call.host}${call.path}`), ['127.0.0.1:5327/file'], 'and was asked');
        const c = helpers['127.0.0.1:5326'] = mockHelper(false);
        Object.assign(c, { token: 'other', fileAnswer: { state: 'missing' } });
        await settingsWith({ helperToken: 'other' });
        from = calls.length;
        assert.strictEqual((await hover(switched)).state, 'missing', 'nor does a helper with another token there');
        assert.deepStrictEqual(calls.slice(from).map((call) => `${call.host}${call.path}`), ['127.0.0.1:5326/file']);
        helpers['127.0.0.1:5326'] = a;
        delete helpers['127.0.0.1:5327'];
        await settingsWith({});
        from = calls.length;
        assert.strictEqual((await hover(switched)).state, 'ready', 'A again');
        assert.deepStrictEqual(calls.slice(from).map((call) => `${call.host}${call.path}`), ['127.0.0.1:5326/file'], 'asked again');
      }
      // Switched off: the helper is not contacted.
      await settingsWith({ enableHelper: false });
      const quiet = calls.length;
      assert.strictEqual((await hover()).state, 'off');
      assert.strictEqual(calls.length, quiet);
    } finally {
      delete context.fetch;
      await send({ action: 'SET_SETTINGS', settings: {} });
    }

    // --- The page: Lean's hover when it has one; its goals added to any hover; a run only on a click.
    const shown = [];
    const sentMessages = [];
    let exactAnswer = null;
    const pctx = {
      console, setTimeout, clearTimeout, location: { pathname: '/o/r/pull/7/changes' },
      document: { addEventListener: () => {}, getElementById: () => null, querySelectorAll: () => [], body: {} },
      Node: { ELEMENT_NODE: 1, TEXT_NODE: 3 }, MutationObserver: function () { this.observe = () => {}; },
      chrome: { runtime: { onMessage: { addListener: () => {} }, lastError: null, sendMessage: (message, cb) => {
        sentMessages.push(message);
        if (message.action === 'GET_SETTINGS') cb({ settings: { enableHelper: true } });
        else if (message.action === 'EXACT_HOVER') cb(exactAnswer && JSON.parse(JSON.stringify(exactAnswer)));
        else if (message.action === 'HELPER_RUN') cb({ state: 'pending', phase: 'queued', message: 'Waiting for the previous run' });
        else cb(null);
      } }, storage: { local: { get: (k, cb) => cb({}), set: () => {} } } }
    };
    pctx.window = pctx; pctx.self = pctx; pctx.addEventListener = () => {};
    pctx.VersoTooltipView = {
      isPinned: false, isVisible: () => true, clearHideTimer: () => {}, scheduleHide: () => {}, showLoading: () => {},
      show: (card, rect, shade, extras) => shown.push({ card, extras }),
      hide: () => shown.push({ hidden: true }),
      setExtras: (extras) => shown.push({ update: extras })
    };
    vm.createContext(pctx);
    for (const f of ['content/builtins_db.js', 'content/lean_tokenizer.js', 'content/lean_terms.js', 'content/binder_context.js', 'content/term_hover.js', 'content/pr_scanner.js', 'content/content.js']) {
      vm.runInContext(fs.readFileSync(path.join(__dirname, '..', f), 'utf8'), pctx);
    }
    const PI = pctx.VersoContentInternals;
    pctx.VersoBinderContext.fileRefFromDom = () => ({ owner: 'o', repo: 'r', pr: '7', sha: 'a'.repeat(40), side: 'right', path: 'Sample.lean', line: 5 });
    pctx.VersoBinderContext.contextFromDom = () => 'theorem double_eq (n : Nat) : double n = 2 * n := by\n  unfold double';
    const hoverToken = async (token, extra = {}) => {
      shown.length = 0;
      sentMessages.length = 0;
      PI.hovering(token);
      PI.triggerHoverLookup(Object.assign({ token, subToken: token, chainUpToCursor: token, fullChain: token, linePrefix: '  ', lineSuffix: '',
        boundingRect: {}, shade: [], textNode: {}, column: 2, columnEnd: 2 + token.length, caret: 3 }, extra));
      await tick(5);
      return shown[shown.length - 1];
    };
    const afterUnfold = { at: false, tactic: 'unfold double', goals: ['n : Nat\n⊢ n + n = 2 * n'] };
    // Lean has a hover for the token: that is the card, with the proof state under it.
    exactAnswer = { state: 'ready', repo: 'o/r', sha: 'a'.repeat(40), lean: 'leanprover/lean4:v4.35.0', messages: [], goals: afterUnfold,
      token: { name: 'double', kind: 'const', typeSignature: 'double (n : Nat) : Nat', docstring: 'Doubles a number.', definedHere: false } };
    let last = await hoverToken('double');
    assert.strictEqual(last.card.source, 'lean');
    assert.strictEqual(last.card.typeSignature, 'double (n : Nat) : Nat');
    assert(last.card.sourceUrl.endsWith('find/?pattern=double#doc'), last.card.sourceUrl);
    assert.strictEqual(last.extras.goals.tactic, 'unfold double');
    assert.strictEqual(sentMessages.filter((m) => m.action === 'EXACT_HOVER').length, 1);
    assert.strictEqual(sentMessages.find((m) => m.action === 'EXACT_HOVER').column, 2);
    assert.strictEqual(sentMessages.find((m) => m.action === 'EXACT_HOVER').chain, 'double', 'the dotted name goes along');
    assert(!sentMessages.some((m) => m.action === 'LOOKUP_TOKEN'), 'no estimate is looked up');
    // A field shown in its place: the card is titled by the chain.
    exactAnswer = Object.assign({}, exactAnswer, { token: { name: 'Iff.mp', display: 'h.mp', kind: 'const', typeSignature: 'h.mp : p → q', docstring: 'd' } });
    last = await hoverToken('mp', { chainUpToCursor: 'h.mp', chainColumn: 2, column: 4, columnEnd: 6, caret: 5 });
    assert.strictEqual(last.card.name, 'h.mp');
    assert(last.card.sourceUrl.endsWith('find/?pattern=Iff.mp#doc'), last.card.sourceUrl);
    assert.strictEqual(JSON.stringify([sentMessages[0].chain, sentMessages[0].chainColumn]), JSON.stringify(['h.mp', 2]));
    // A keyword Lean has no docs for: the proof state alone; with no state either, nothing.
    exactAnswer = Object.assign({}, exactAnswer, { token: null, goals: { at: true, tactic: 'by', goals: ['n : Nat\n⊢ double n = 2 * n'] } });
    last = await hoverToken('by', { isKeyword: true });
    assert.strictEqual(last.card, null, 'the goals-only card');
    assert.strictEqual(last.extras.goals.at, true);
    exactAnswer = Object.assign({}, exactAnswer, { goals: null });
    assert.strictEqual((await hoverToken('by', { isKeyword: true })).hidden, true);
    // On an operator Lean's data has documentation only: the estimate (the term and its type) is
    // kept, with Lean's proof state added.
    exactAnswer = { state: 'ready', repo: 'o/r', sha: 'a'.repeat(40), lean: 'leanprover/lean4:v4.35.0', messages: [], goals: afterUnfold,
      token: { name: '+', kind: 'syntax', typeSignature: '', docstring: '`a + b` computes the sum of `a` and `b`.' } };
    pctx.VersoBinderContext.termTypeOf = async () => 'ℕ';
    pctx.VersoBinderContext.termDisplay = () => 'n + n';
    last = await hoverToken('⟪term⟫ n + n', { kind: 'term', termText: 'n + n', termNode: {}, termSource: 'n + n' });
    assert.strictEqual(last.card.source, 'term', 'the estimated term hover');
    assert.strictEqual(last.card.typeSignature, 'n + n : ℕ');
    assert.strictEqual(last.extras.goals.tactic, 'unfold double');
    assert.strictEqual(last.extras.helper.state, 'ready');
    // A later answer for an earlier hover of a token with the same text is dropped.
    exactAnswer = { state: 'ready', repo: 'o/r', sha: 'a'.repeat(40), lean: 'l', messages: [], goals: null,
      token: { name: 'hx', kind: 'variable', typeSignature: 'hx : 0 < x', docstring: '' } };
    const answers = [];
    const realSend = pctx.chrome.runtime.sendMessage;
    pctx.chrome.runtime.sendMessage = (message, cb) => { if (message.action === 'EXACT_HOVER') answers.push(cb); else realSend(message, cb); };
    shown.length = 0;
    PI.hovering('hx');
    const hoverAgain = (column) => PI.triggerHoverLookup({ token: 'hx', subToken: 'hx', chainUpToCursor: 'hx', fullChain: 'hx', linePrefix: '  ', lineSuffix: '',
      boundingRect: {}, shade: [], textNode: {}, column, columnEnd: column + 2, caret: column });
    hoverAgain(2);
    hoverAgain(20);
    answers[1]({ state: 'ready', lean: 'l', messages: [], goals: null, token: { name: 'hx', kind: 'variable', typeSignature: 'hx : second', docstring: '' } });
    answers[0]({ state: 'ready', lean: 'l', messages: [], goals: null, token: { name: 'hx', kind: 'variable', typeSignature: 'hx : first', docstring: '' } });
    await tick(5);
    assert.strictEqual(shown.map((x) => x.card.typeSignature).join('|'), 'hx : second', 'only the hover in progress is shown');
    pctx.chrome.runtime.sendMessage = realSend;
    // Lean has not run: the estimate, with a button. Lean starts only when it is pressed.
    exactAnswer = { state: 'missing', repo: 'o/r', sha: 'a'.repeat(40) };
    last = await hoverToken('simp');
    assert.strictEqual(last.card.source, 'builtin');
    assert.strictEqual(last.extras.helper.state, 'missing');
    assert(!sentMessages.some((m) => m.action === 'HELPER_RUN'), 'hovering never starts Lean');
    last.extras.helper.run();
    await tick(5);
    const runMessage = sentMessages.find((m) => m.action === 'HELPER_RUN');
    assert.strictEqual(JSON.stringify([runMessage.owner, runMessage.repo, runMessage.pr, runMessage.sha, runMessage.paths, runMessage.allow]),
      JSON.stringify(['o', 'r', '7', 'a'.repeat(40), ['Sample.lean'], false]));
    assert.strictEqual(shown[shown.length - 1].update.helper.state, 'pending', 'the open hover shows the run');
    // A repository the helper may not run yet: the button allows it, then runs.
    exactAnswer = { state: 'not_allowed', repo: 'o/r', sha: 'a'.repeat(40) };
    last = await hoverToken('simp');
    last.extras.helper.run();
    await tick(5);
    assert.strictEqual(sentMessages.find((m) => m.action === 'HELPER_RUN').allow, true);
    // The helper switched off: nothing is asked of it.
    PI.setSettings({ enableHelper: false });
    last = await hoverToken('simp');
    assert.strictEqual(last.card.source, 'builtin');
    assert.strictEqual(last.extras, null);
    assert(!sentMessages.some((m) => m.action === 'EXACT_HOVER'));
    PI.hovering(null);

    // --- The tooltip: the proof state, Lean's messages and the helper's status row.
    const parts = {};
    const part = () => ({ innerHTML: '', textContent: '', href: '', className: '', addEventListener: () => {},
      classList: { names: new Set(), add(n) { this.names.add(n); }, remove(n) { this.names.delete(n); }, toggle(n, on) { if (on) this.names.add(n); else this.names.delete(n); }, contains(n) { return this.names.has(n); } } });
    const view = tooltipView;
    view.container = Object.assign(part(), { querySelector: (selector) => {
      if (!parts[selector]) parts[selector] = Object.assign(part(), { parentElement: part(), querySelector: () => part() });
      return parts[selector];
    } });
    view.show(null, null, null, { lean: 'leanprover/lean4:v4.35.0', goals: afterUnfold, messages: [{ severity: 'error', text: 'unsolved <goals>' }], helper: { state: 'ready' } });
    assert.strictEqual(parts['#verso-kind'].textContent, 'goal');
    assert(parts['#verso-goals-title'].innerHTML.includes('After <code class="verso-inline-code">unfold double</code>'), parts['#verso-goals-title'].innerHTML);
    assert(parts['#verso-goals-body'].innerHTML.includes('n + n'), parts['#verso-goals-body'].innerHTML);
    assert(parts['#verso-messages'].innerHTML.includes('verso-message-error') && parts['#verso-messages'].innerHTML.includes('unsolved &lt;goals&gt;'));
    assert.strictEqual(parts['#verso-footer-source'].textContent, 'Lean 4.35.0 · run on this machine');
    assert(parts['#verso-helper-bar'].classList.contains('verso-hidden'), 'no status row on Lean\'s own card');
    // A definition with a proof state is two columns (the state on the left); a proof state
    // alone, or a definition alone, is one.
    assert(!view.container.classList.contains('verso-two-col'), 'a proof state alone');
    view.show({ name: 'double', kind: 'const', source: 'lean', typeSignature: 'double (n : Nat) : Nat', docstring: 'Doubles a number.' }, null, null,
      { goals: afterUnfold, messages: [], helper: { state: 'ready' } });
    assert(view.container.classList.contains('verso-two-col'), 'a definition with a proof state');
    view.show({ name: 'simp', kind: 'tactic', source: 'builtin', typeSignature: 'simp', docstring: 'd' }, null, null,
      { goals: null, messages: [], helper: { state: 'missing', run: () => {} } });
    assert.strictEqual(parts['#verso-helper-text'].textContent, 'Estimated. Lean has not run on this file.');
    assert.strictEqual(parts['#verso-helper-btn'].textContent, 'Run Lean');
    assert(!parts['#verso-helper-btn'].classList.contains('verso-hidden'));
    assert(parts['#verso-goals'].classList.contains('verso-hidden'));
    assert(!view.container.classList.contains('verso-two-col'), 'a definition alone');
    view.setExtras({ goals: { at: false, tactic: 'omega', goals: [] }, messages: [], helper: { state: 'pending', phase: 'elaborating', message: 'Elaborating 3 files', done: 1, total: 3 } });
    assert.strictEqual(parts['#verso-helper-text'].textContent, 'Lean is running: Elaborating 3 files (1/3)');
    assert(parts['#verso-helper-btn'].classList.contains('verso-hidden'));
    assert(parts['#verso-goals-body'].innerHTML.includes('No goals'));
    assert.strictEqual(view.helperStatus({ state: 'ready' }, true).text, "Estimated: Lean's data has no hover for this spot.");
    // Lean's docstrings are hard-wrapped Markdown: line ends are spaces, also inside a list item.
    const wrapped = view.renderMarkdown('The `simp` tactic uses lemmas\nto simplify. Variants:\n- `simp` simplifies using\n  tagged lemmas.\n- `simp [h]` uses `h`\n  too.\n\nMore.', { softWrap: true });
    assert.strictEqual(wrapped, '<p>The <code class="verso-inline-code">simp</code> tactic uses lemmas to simplify. Variants:</p>' +
      '<ul><li><code class="verso-inline-code">simp</code> simplifies using tagged lemmas.</li><li><code class="verso-inline-code">simp [h]</code> uses <code class="verso-inline-code">h</code> too.</li></ul><p>More.</p>');
    assert(view.renderMarkdown('one\ntwo').includes('one<br>two'), 'other docstrings keep their line breaks');
    assert.strictEqual(view.helperStatus({ state: 'ready' }, false), null);
    assert.strictEqual(view.helperStatus({ state: 'not_allowed', repo: 'o/r' }, true).button, 'Allow and run');
    assert.strictEqual(view.helperStatus({ state: 'off' }, true), null);
    const outdated = view.helperStatus({ state: 'outdated' }, true);
    assert(/older than this extension/.test(outdated.text) && /Update it and start it again/.test(outdated.text) && !outdated.button, 'an older helper: what to do, and no button to run on it');
  })());
}
console.log("   ✓ Real Lean data verified (asynchronous checks follow).\n");

// Firefox: the background runs as an event page from `background.scripts`, with no importScripts.
asyncChecks.push(import('../scripts/build-firefox.mjs').then(({ firefoxManifest }) => {
  const chromeManifest = JSON.parse(fs.readFileSync(path.join(__dirname, '..', 'manifest.json'), 'utf8'));
  const ff = firefoxManifest(chromeManifest);
  assert(!ff.background.service_worker && ff.browser_specific_settings.gecko.id, 'Firefox manifest uses an event page and has an id');
  assert.strictEqual(chromeManifest.background.service_worker, 'background/service_worker.js', 'the Chrome manifest is left as it is');
  // The infoview: Chrome's sandboxed frame is no page of Firefox's, where only the panel's page is open to GitHub.
  assert(chromeManifest.sandbox.pages.includes('infoview/frame.html') && /blob:/.test(chromeManifest.content_security_policy.sandbox));
  assert(!/unsafe-eval'|https?:|\*/.test(chromeManifest.content_security_policy.sandbox.replace("'wasm-unsafe-eval'", '')), 'the frame gets no eval and no network');
  assert.deepStrictEqual(chromeManifest.web_accessible_resources[0].resources, ['infoview/host.html', 'infoview/frame.html']);
  assert(!ff.sandbox && !ff.content_security_policy);
  assert.deepStrictEqual(ff.web_accessible_resources, [{ resources: ['infoview/host.html'], matches: ['https://github.com/*'] }]);
  assert(chromeManifest.content_scripts[0].js.includes('content/infoview_panel.js'));
  // The event page loads what the service worker imports, then the worker itself.
  const imported = [...workerSrc.matchAll(/importScripts\(([^)]*)\)/g)]
    .flatMap(m => [...m[1].matchAll(/'([^']+)'/g)].map(s => path.posix.join('background', s[1])));
  assert.deepStrictEqual(ff.background.scripts, [...imported, 'background/service_worker.js'], 'Firefox background scripts match importScripts');
  const listeners = [];
  const fctx = {
    console, setTimeout, clearTimeout, setInterval, clearInterval, fetch: () => Promise.reject(new Error('offline')),
    AbortController, URL, URLSearchParams, TextEncoder, TextDecoder,
    chrome: { runtime: { onMessage: { addListener: (fn) => listeners.push(fn) } }, storage: { local: { get: (k, cb) => cb({}), set: (v, cb) => cb && cb(), remove: (k, cb) => cb && cb() } } }
  };
  fctx.window = fctx; fctx.self = fctx; fctx.globalThis = fctx;
  vm.createContext(fctx);
  for (const f of ff.background.scripts) vm.runInContext(fs.readFileSync(path.join(__dirname, '..', f), 'utf8'), fctx, { filename: f });
  assert(fctx.VersoBinderContext && fctx.LeanPRScanner, 'shared scripts are reachable from the event page');
  assert.strictEqual(listeners.length, 1, 'the event page listens for messages');
  console.log("   ✓ Firefox build verified.\n");
}));

// 23. A file's outline, `#where` at a declaration, and where a declaration might belong.
console.log("23. Testing the file outline, #where and placement hints...");
{
  loadScript('content/lean_outline.js');
  const O = context.LeanOutline;
  const same = (a, b, m) => assert.strictEqual(JSON.stringify(a), JSON.stringify(b), m);
  const src = fs.readFileSync(path.join(__dirname, 'fixtures', 'Outline.lean'), 'utf8');
  const entries = O.outline(src);
  same(entries.map((e) => `${e.line}:${e.kind}${e.declKind ? ' ' + e.declKind : ''}${e.name ? ' ' + e.name : ''}`), [
    '1:import', '6:open', '8:namespace TopologicalSpace', '10:variable', '13:section Open', '15:variable', '16:include',
    '20:decl theorem isOpen_foo', "22:decl theorem isOpen_foo'", '25:end Open', '28:decl theorem isClosed_bar',
    '31:decl lemma card_eq', '33:decl def f', '37:end TopologicalSpace', '39:decl theorem _root_.foo_bar'],
  'commands and declarations, not what is in comments');
  const byLine = (l) => entries.find((e) => e.line === l);
  same([byLine(20).fullName, byLine(39).fullName], ['TopologicalSpace.isOpen_foo', 'foo_bar'], 'names with their namespaces');
  same([byLine(20).startLine, byLine(22).endLine, byLine(33).endLine], [19, 23, 35], 'attributes, indented proofs and match arms belong to the declaration');
  same(byLine(28).prefixes, ['open Topology'], '`open … in` applies to the next declaration alone');
  same(byLine(31).prefixes, ['omit [TopologicalSpace X]']);
  same([byLine(15).depth, byLine(20).depth, byLine(25).depth, byLine(39).depth], [2, 2, 1, 0], 'depth in namespaces and sections');
  assert.strictEqual(byLine(10).text, 'variable {X : Type*} [TopologicalSpace X]\n  {s t : Set X}', 'a command\'s continuation lines');

  // What is in force at a line, like `#where`.
  const at20 = O.contextAt(src, 20, entries);
  assert.strictEqual(at20.namespace, 'TopologicalSpace');
  assert.strictEqual(at20.decl.name, 'isOpen_foo');
  same(at20.commands.map((c) => c.kind), ['open', 'variable', 'variable', 'include']);
  assert.strictEqual(O.whereText(at20), [
    'open Set Filter  -- line 6',
    'namespace TopologicalSpace  -- line 8',
    '  variable {X : Type*} [TopologicalSpace X]  -- line 10',
    '    {s t : Set X}',
    '  section Open  -- line 13',
    '    variable (hs : IsOpen s)  -- line 15',
    '    include hs  -- line 16'].join('\n'));
  // After `end Open`, the section's `variable` and `include` are gone; `open … in` shows.
  same(O.contextAt(src, 28, entries).commands.map((c) => c.line), [6, 10]);
  assert(O.whereText(O.contextAt(src, 28, entries)).endsWith('open Topology in  -- line 27'));
  assert.strictEqual(O.whereText(O.contextAt(src, 39, entries)), 'open Set Filter  -- line 6', 'after the namespace closes');
  assert.strictEqual(O.contextAt(src, 3, entries).decl, null, 'not in a declaration');

  // `mutual` and `meta section` have an `end` of their own: the namespace around them goes on.
  const blocks = ['namespace A', 'mutual', 'def f : Nat → Nat := g', 'def g : Nat → Nat := f', 'end', 'public meta section', 'def h : Nat := 1', 'end', 'def last : Nat := 2', 'end A', 'def out : Nat := 3'].join('\n');
  const inBlocks = O.outline(blocks);
  same(inBlocks.filter((e) => e.kind === 'decl').map((e) => [e.fullName, e.depth]), [['A.f', 2], ['A.g', 2], ['A.h', 2], ['A.last', 1], ['out', 0]]);
  assert.strictEqual(O.whereText(O.contextAt(blocks, 3, inBlocks)), 'namespace A  -- line 1\n  mutual  -- line 2');
  assert.strictEqual(O.whereText(O.contextAt(blocks, 9, inBlocks)), 'namespace A  -- line 1');
  same([...context.LeanPRScanner.scanSource(blocks, 'A.lean')].map((d) => [d.name, d.since]), [['A.f', 2], ['A.g', 2], ['A.h', 7], ['A.last', 9], ['out', 11]],
    'those of a `mutual` block can be meant from its start');
  same([3, 7, 9, 11].map((l) => [...context.scopeAt(blocks, l)].map((o) => o.ns)), [['A'], ['A'], ['A'], []]);

  // Mathlib's module system: `module` and `public import` lines are the header; a section's
  // `#where` line is written as in the file.
  const moduleSrc = ['module', '', 'public import Mathlib.A', 'public meta import Mathlib.B', 'import Mathlib.C', '',
    '@[expose] public section', '', 'noncomputable section', '', 'namespace Real -- the reals', '',
    'theorem t : True := trivial', '', 'end Real', ''].join('\n');
  const modEntries = O.outline(moduleSrc);
  same(modEntries.filter((e) => e.kind === 'import').map((e) => e.line), [1, 3, 4, 5]);
  assert.strictEqual(O.whereText(O.contextAt(moduleSrc, 13, modEntries)),
    '@[expose] public section  -- line 7\n  noncomputable section  -- line 9\n    namespace Real  -- line 11');
  // Where a declaration belongs: next to those most like it.
  const words = O.nameWords("Set.isOpen_iff'");
  same(words, ['set', 'is', 'open', 'iff']);
  const pr = [
    'theorem isOpen_iff_nhds : A := x',
    'theorem mul_comm_aux : B := y',
    'theorem foo_le : C := z',
    'theorem card_pos : D := w',
    "theorem foo_le' : C := z",
    'theorem continuous_add : E := x',
    'theorem isClosed_iff_nhds : A := x', ''].join('\n');
  const hints = O.placementHints(pr, new Set([2, 4, 7]));
  same(hints.map((h) => h.hints.map((x) => x.kind)), [[], ['split'], ['far']]);
  assert(hints[1].hints[0].text.includes('`foo_le` (line 3) from `foo_le\'` (line 5)'), hints[1].hints[0].text);
  assert(hints[2].hints[0].text.startsWith('Most like `isOpen_iff_nhds` at line 1'), '`isClosed` and `isOpen` are alike: ' + hints[2].hints[0].text);
  const together = pr.replace('theorem card_pos : D := w\n', '');
  same(O.placementHints(together, new Set([3]))[0].hints, [], '`foo_le` next to `foo_le\'` is where it belongs');
  same(O.placementHints(together, new Set([3]))[0].similar.map((x) => x.name), ["foo_le'"]);
  // The lines a pull request adds.
  same([...O.addedLines('a\nb\nc', 'a\nx\nb\nc\ny')], [2, 5]);
  same([...O.addedLines(null, 'a\nb')], [1, 2], 'a new file is all new');
  same([...O.addedLines('a\nb', 'a\nb')], []);

  // Through the worker: `#where` and the hints for a declaration the pull request adds.
  // (In a worker of its own, whose files are these two texts.)
  const base = pr.split('\n').filter((l, i) => ![1, 3, 6].includes(i)).join('\n');
  const wctx = {
    console, setTimeout, clearTimeout, AbortController, URL, fetch: () => Promise.reject(new Error('offline')),
    chrome: { runtime: { onMessage: { addListener: () => {} } }, storage: { local: { get: (k, cb) => cb({}), set: (v, cb) => cb && cb(), remove: (k, cb) => cb && cb() } } }
  };
  wctx.self = wctx; wctx.window = wctx; wctx.globalThis = wctx;
  vm.createContext(wctx);
  for (const f of ['content/lean_terms.js', 'content/binder_context.js', 'content/pr_scanner.js', 'content/lean_outline.js', 'background/exact_data.js', 'background/service_worker.js']) {
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', f), 'utf8'), wctx, { filename: f });
  }
  wctx.getFileText = (ref) => Promise.resolve(ref.side === 'left' ? base : pr);
  asyncChecks.push((async () => {
    const ref = { owner: 'o', repo: 'r', pr: '1', sha: 'h', baseSha: 'b', side: 'right', path: 'A.lean' };
    const where = await wctx.declWhere(Object.assign({}, ref, { line: 4 }));
    assert.strictEqual(where.decl.name, 'card_pos');
    assert.strictEqual(where.isNew, true);
    same(where.hints.map((h) => h.kind), ['split']);
    const old = await wctx.declWhere(Object.assign({}, ref, { line: 3 }));
    assert.strictEqual(old.isNew, false);
    same(old.hints, [], 'no hints for what was there before');
    const file = await wctx.fileOutline(ref);
    same(file.added, [2, 4, 7]);
    same(file.hints.map((h) => h.line), [4, 7]);
  })());
}
console.log("   ✓ Outline, #where and placement hints verified.\n");

// 24. The commits a pull request's page names: only what is said of that pull request counts.
console.log("24. Testing the commits a pull request's page names...");
{
  const scripts = [];
  const rctx = {
    console, setTimeout, clearTimeout, Node: { TEXT_NODE: 3, ELEMENT_NODE: 1 }, location: { pathname: '' },
    document: { querySelectorAll: (sel) => (sel.startsWith('script') ? scripts : buttons) }
  };
  const buttons = [];
  rctx.window = rctx; rctx.self = rctx;
  vm.createContext(rctx);
  for (const f of ['content/lean_tokenizer.js', 'content/lean_terms.js', 'content/binder_context.js']) {
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', f), 'utf8'), rctx);
  }
  // The page at `pathname`, holding these JSON scripts. (Another page first: the answer is kept per pull request.)
  const revisionAt = (pathname, ...payloads) => {
    rctx.location.pathname = '/_/_/pull/0';
    scripts.length = 0;
    rctx.VersoBinderContext.pageRevision();
    rctx.location.pathname = pathname;
    payloads.forEach((p) => scripts.push({ textContent: typeof p === 'string' ? p : JSON.stringify(p) }));
    const rev = rctx.VersoBinderContext.pageRevision();
    return [rev.head, rev.base];
  };
  const H437 = 'b'.repeat(40);
  const H460 = '8'.repeat(40);
  const BASE = '7'.repeat(40);
  // A pull request's conversation page, as GitHub embeds it: the pull request's own object.
  const conversation = (number, head) => ({
    payload: { pullRequest: { baseBranch: 'main', baseSha: BASE, headSha: head, number, title: 't' } },
    urls: { changes: `/o/r/pull/${number}/changes` }
  });
  assert.deepStrictEqual(revisionAt('/o/r/pull/437', conversation(437, H437)), [H437, BASE]);
  // On PR 460 after PR 437's page, moved between inside GitHub: what is left of PR 437 is not PR 460's.
  // (Its diff page names no commit: the background asks GitHub.)
  assert.deepStrictEqual(revisionAt('/o/r/pull/460/changes', conversation(437, H437)), [null, null], 'left from the page before');
  assert.deepStrictEqual(revisionAt('/o/r/pull/460', conversation(437, H437), conversation(460, H460)), [H460, BASE]);
  // A commit inside the pull request's object is its own; one inside another pull request's is not.
  assert.deepStrictEqual(revisionAt('/o/r/pull/12', { pullRequest: { number: 12, comparison: { headOid: H460, baseOid: BASE } } }), [H460, BASE]);
  assert.deepStrictEqual(revisionAt('/o/r/pull/12', { pullRequest: { number: 12, linked: [{ number: 13, headRefOid: H437 }] } }), [null, null]);
  assert.deepStrictEqual(revisionAt('/o/r/pull/12', { pullRequest: { number: '12', headRefOid: H460 } }), [H460, null], 'a number given as text');
  // With no number around it, a commit counts only where the data names this pull request's page.
  assert.deepStrictEqual(revisionAt('/O/R/pull/12/files', { route: '/o/r/pull/12/files', headRefOid: H460 }), [H460, null]);
  assert.deepStrictEqual(revisionAt('/o/r/pull/12/files', { route: '/o/r/pull/120/files', headRefOid: H460 }), [null, null], '/pull/120 is not /pull/12');
  // Not JSON, or not a pull request's page: nothing.
  assert.deepStrictEqual(revisionAt('/o/r/pull/12', `{"route":"/o/r/pull/12","headOid":"${H460}"`), [null, null]);
  assert.deepStrictEqual(revisionAt('/o/r/blob/main/A.lean', conversation(437, H437)), [null, null]);
  console.log("   ✓ Pull request commits verified.\n");

  // A file page on any branch: the ref and the path told apart, and the commit the page shows.
  const blobAt = (pathname, payloads = [], picker = null) => {
    buttons.length = 0;
    if (picker) buttons.push({ getAttribute: () => picker });
    revisionAt(pathname, ...payloads);
    const b = rctx.VersoBinderContext.blobPage();
    return b && [b.ref, b.path, b.sha];
  };
  const codeView = (name, path, oid) => ({ payload: { path, refInfo: { name, canEdit: false, currentOid: oid } } });
  assert.deepStrictEqual(blobAt('/o/r/blob/feat/x/Foo/A.lean', [codeView('feat/x', 'Foo/A.lean', H460)]), ['feat/x', 'Foo/A.lean', H460]);
  assert.deepStrictEqual(revisionAt('/o/r/blob/feat/x/Foo/A.lean', codeView('feat/x', 'Foo/A.lean', H460)), [H460, null]);
  // GitHub's data of the file shown before (moved between inside GitHub): the branch picker says the ref.
  assert.deepStrictEqual(blobAt('/o/r/blob/feat/x/Foo/B.lean', [codeView('feat/x', 'Foo/A.lean', H460)], 'feat/x branch'), ['feat/x', 'Foo/B.lean', null]);
  assert.deepStrictEqual(blobAt('/o/r/blob/v1.0/A.lean', [], 'v1.0 tag'), ['v1.0', 'A.lean', null]);
  // Nothing says: the first part is the ref. A commit in the address is the commit.
  assert.deepStrictEqual(blobAt('/o/r/blob/main/Foo%20Bar/A.lean'), ['main', 'Foo Bar/A.lean', null]);
  assert.deepStrictEqual(blobAt(`/o/r/blob/${H437}/A.lean`), [H437, 'A.lean', H437]);
  assert.strictEqual(blobAt('/o/r/pull/3/files'), null);
  buttons.length = 0;
  console.log("   ✓ File pages on any branch verified.\n");

  // A page without GitHub's data (a signed-in reader's): the page asks GitHub where its ref is,
  // and says so once it knows.
  const asked = [];
  const told = [];
  rctx.fetch = async (url, init) => { asked.push([url, init.credentials]); return { ok: true, json: async () => ({ oid: H437, url: `/o/r/commit/${H437}` }) }; };
  rctx.CustomEvent = class { constructor(type) { this.type = type; } };
  rctx.document.dispatchEvent = (event) => told.push(event.type);
  buttons.push({ getAttribute: () => 'feat/x branch' });
  rctx.location.pathname = '/o/r/blob/feat/x/Priv/A.lean';
  const first = rctx.VersoBinderContext.blobPage();
  assert.deepStrictEqual([first.ref, first.path, first.sha, first.pending], ['feat/x', 'Priv/A.lean', null, true]);
  asyncChecks.push(new Promise((resolve) => setTimeout(resolve, 0)).then(() => {
    rctx.location.pathname = '/o/r/blob/feat/x/Priv/A.lean';
    const known = rctx.VersoBinderContext.blobPage();
    assert.deepStrictEqual([known.sha, known.pending], [H437, false]);
    assert.deepStrictEqual(rctx.VersoBinderContext.pageRevision().head, H437);
    assert.deepStrictEqual(asked, [['/o/r/latest-commit/feat/x', 'same-origin']], 'asked once, of the ref');
    assert.deepStrictEqual(told, ['lean-lens:page-commit']);
    // Another file of the branch: known already.
    rctx.location.pathname = '/o/r/blob/feat/x/Priv/B.lean';
    assert.strictEqual(rctx.VersoBinderContext.blobPage().sha, H437);
    assert.strictEqual(asked.length, 1);
    buttons.length = 0;
    delete rctx.fetch;
  }));
}

// 25. The infoview: Lean's server kept running by the helper, the page that is its editor, and
// the files from NPM.
console.log("25. Testing the infoview...");
{
  const os = require('os');
  const { spawnSync } = require('child_process');
  const { pathToFileURL } = require('url');
  const tick = (ms = 0) => new Promise((resolve) => setTimeout(resolve, ms));

  // --- The helper's side (helper/live.mjs), with test/fixtures/fake-lake.mjs for `lake`.
  // (After the other checks of the helper: a helper that stops, stops the commands of every
  // helper in this process, and this check has a server running.)
  const earlier = Promise.allSettled(asyncChecks.slice());
  asyncChecks.push((async () => {
    const live = await import('../helper/live.mjs');
    const helper = await import('../helper/lean-lens-helper.mjs');
    await earlier;
    // A server's messages, however its output is cut into chunks.
    const got = [];
    const feed = live.lspReader((text) => got.push(JSON.parse(text)));
    const frames = Buffer.concat([live.lspFrame({ a: 'é∀' }), live.lspFrame({ b: 2 }), live.lspFrame('{"c":3}')]);
    feed(frames.subarray(0, 7));
    feed(frames.subarray(7, 30));
    feed(frames.subarray(30));
    assert.deepStrictEqual(got, [{ a: 'é∀' }, { b: 2 }, { c: 3 }]);
    assert(live.lspFrame({ a: 'é∀' }).toString('latin1').startsWith('Content-Length: 13\r\n\r\n'), 'the length is in bytes');

    if (spawnSync('git', ['--version']).status !== 0) return;
    const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), 'lean-lens-live-')));
    const made = [];
    try {
      const git = (cwd, ...args) => {
        const result = spawnSync('git', ['-c', 'user.name=t', '-c', 'user.email=t@example.invalid', '-c', 'commit.gpgsign=false', '-c', 'init.defaultBranch=main', ...args], { cwd, encoding: 'utf8' });
        assert.strictEqual(result.status, 0, result.stderr);
        return result.stdout.trim();
      };
      const origin = path.join(root, 'origin');
      fs.mkdirSync(path.join(origin, 'Sub'), { recursive: true });
      git(origin, 'init', '--quiet');
      fs.writeFileSync(path.join(origin, 'lakefile.toml'), 'name = "p"\n');
      fs.writeFileSync(path.join(origin, 'lean-toolchain'), 'fake/lean:1\n');
      fs.writeFileSync(path.join(origin, 'A.lean'), 'theorem a : True := trivial\n');
      fs.writeFileSync(path.join(origin, 'Sub', 'B.lean'), 'def b := 2\n');
      for (const name of ['C', 'D', 'E']) fs.writeFileSync(path.join(origin, `${name}.lean`), `def ${name.toLowerCase()} := 0\n`);
      fs.writeFileSync(path.join(root, 'secret.txt'), 'not the repository\'s');
      fs.symlinkSync(path.join(root, 'secret.txt'), path.join(origin, 'Link.lean'));
      git(origin, 'add', '-A');
      git(origin, 'commit', '--quiet', '-m', 'one');
      const first = git(origin, 'rev-parse', 'HEAD');
      fs.writeFileSync(path.join(origin, 'A.lean'), 'theorem a : True := by trivial\n');
      git(origin, 'commit', '--quiet', '-am', 'two');
      const second = git(origin, 'rev-parse', 'HEAD');
      fs.mkdirSync(path.join(root, 'remotes', 'o'), { recursive: true });
      git(root, 'clone', '--quiet', '--bare', origin, path.join(root, 'remotes', 'o', 'r.git'));
      const options = {
        cacheDir: path.join(root, 'cache'), cloneBase: pathToFileURL(path.join(root, 'remotes')).href, sandbox: false,
        lake: path.join(__dirname, 'fixtures', 'fake-lake.mjs'), log: () => {}, liveTickMs: 10,
      };
      const h = helper.createHelper(options);
      made.push(h);
      // (Read on pull request 5's own side unless said otherwise: in that pull request's copy.)
      const PR = { pr: 5, side: 'head' };
      const ask = async (pathname, body, sha = first, at = PR) => {
        const answer = await h.handle('POST', pathname, Object.assign({ repo: 'o/r', sha }, at, body));
        const parsed = JSON.parse(answer.body);
        assert.strictEqual(parsed.helper, helper.HELPER_VERSION, `${pathname}: the answer says who gives it`);
        return Object.assign(parsed, { status: answer.status });
      };
      const urlPath = (uri) => decodeURIComponent(new URL(uri).pathname);
      const noted = () => JSON.parse(fs.readFileSync(path.join(root, 'cache', 'state', helper.sha256('o/r').slice(0, 32), 'copies.json'), 'utf8'));
      assert.strictEqual(JSON.parse(h.handle('GET', '/status').body).live, live.LIVE_VERSION);
      assert.strictEqual((await ask('/v2/live/open', { path: 'A.lean' })).status, 403, 'only on a repository that is allowed');
      // (Not at the routes without `/v2/`: a helper of version 1 had those, and ignored `side`.)
      assert.strictEqual(h.handle('POST', '/live/open', { repo: 'o/r', sha: first, path: 'A.lean' }).status, 404);
      h.allow('o/r');
      assert.strictEqual((await ask('/v2/live/open', { path: '../A.lean' })).status, 400);

      // What a session says, read as the page reads it: `until` picks the event waited for.
      const reader = (session, sha = first) => {
        const state = { after: 0, rev: -1, events: [], last: null };
        state.until = async (found, what) => {
          for (let i = 0; i < 400; i++) {
            const hit = state.events.find(found);
            if (hit) return hit;
            const answer = await ask('/v2/live/poll', { session, after: state.after, rev: state.rev, wait: 100 }, sha);
            state.last = answer;
            state.rev = answer.rev;
            for (const event of answer.events) { state.after = event.seq; state.events.push(event); }
            if ((answer.state === 'closed' || answer.state === 'error') && !state.events.find(found)) return null;
          }
          throw new Error(`never came: ${what}`);
        };
        return state;
      };
      const opened = await ask('/v2/live/open', { path: 'A.lean' });
      assert.strictEqual(opened.state, 'preparing', 'answered at once');
      const page = reader(opened.session);
      const server = await page.until((e) => e.t === 'server', 'the server');
      assert.strictEqual(server.initialize.serverInfo.name, 'fake Lean');
      assert.strictEqual(server.initialize.hasWidgets, true, 'the server is told its client shows widgets');
      const doc = await page.until((e) => e.t === 'opened', 'the file');
      const copy = path.dirname(urlPath(doc.uri));
      assert.strictEqual(path.dirname(copy), path.join(root, 'cache', 'repos', 'o', 'r'), 'in a copy of the repository');
      assert.strictEqual(noted().find((one) => one.id === path.basename(copy)).context, 'pr:5', 'the pull request\'s own');
      assert.strictEqual(doc.uri, pathToFileURL(path.join(copy, 'A.lean')).href);
      assert.strictEqual(doc.dir, pathToFileURL(copy + path.sep).href);
      const diagnostics = await page.until((e) => e.t === 'lsp' && e.m.method === 'textDocument/publishDiagnostics', 'diagnostics');
      assert.strictEqual(diagnostics.m.params.diagnostics[0].message, 'read 28 characters', 'the file as the commit has it');
      assert.strictEqual(page.last.state, 'ready');
      assert(!page.events.some((e) => e.t === 'lsp' && e.m.method === 'client/registerCapability'), 'what the server asks of its client is answered here');

      // The page's messages reach the server, and its answers come back. Not everything may be sent.
      const sent = await ask('/v2/live/send', { session: opened.session, messages: [
        { id: 1, method: '$/lean/plainGoal', params: { textDocument: { uri: doc.uri }, position: { line: 0, character: 3 } } },
        { id: 2, method: 'textDocument/didOpen', params: { textDocument: { uri: 'file:///etc/passwd', text: '' } } },
        { id: 'h:1', method: '$/lean/plainGoal', params: {} },
        { method: '$/lean/rpc/keepAlive', params: {} },
        'not a message',
      ] });
      assert.strictEqual(sent.sent, 2);
      assert.deepStrictEqual((await page.until((e) => e.t === 'lsp' && e.m.id === 1, 'an answer')).m.result.goals, ['⊢ at 0:3']);
      assert.strictEqual((await page.until((e) => e.t === 'lsp' && e.m.id === 2, 'a refusal')).m.error.code, -32601, 'documents are the helper\'s to open');
      // A poll waits for something to say, and answers when there is.
      const before = Date.now();
      const waiting = ask('/v2/live/poll', { session: opened.session, after: page.after, rev: page.rev, wait: 20000 });
      await ask('/v2/live/send', { session: opened.session, messages: [{ id: 3, method: '$/lean/rpc/connect', params: { uri: doc.uri } }] });
      const woken = await waiting;
      assert(Date.now() - before < 5000 && woken.events.some((e) => e.m && e.m.id === 3 && e.m.result.sessionId), JSON.stringify(woken));
      page.after = woken.events[woken.events.length - 1].seq;
      assert.deepStrictEqual((await ask('/v2/live/poll', { session: opened.session, after: page.after, rev: page.rev })).events, [], 'what was read is not sent again');

      // Another file, in the same session. A link out of the copy is not read.
      const again = await ask('/v2/live/open', { path: 'Sub/B.lean' });
      assert.strictEqual(again.session, opened.session);
      assert.strictEqual((await page.until((e) => e.t === 'opened' && e.path === 'Sub/B.lean', 'the second file')).uri, pathToFileURL(path.join(copy, 'Sub', 'B.lean')).href);
      await ask('/v2/live/open', { path: 'Link.lean' });
      assert.strictEqual((await page.until((e) => e.t === 'failed', 'a refusal')).error, 'This file is not a plain file of the repository');
      await ask('/v2/live/open', { path: 'Gone.lean' });
      assert.strictEqual((await page.until((e) => e.t === 'failed' && e.path === 'Gone.lean', 'a refusal')).error, 'This file does not exist at that commit');
      // Restarting a file closes and opens it.
      page.events.length = 0;
      await ask('/v2/live/open', { path: 'A.lean', restart: true });
      await page.until((e) => e.t === 'opened' && e.path === 'A.lean', 'the file again');
      assert.strictEqual(page.events.filter((e) => e.t === 'closed' || e.t === 'opened').map((e) => e.t).join(), 'closed,opened');
      assert(fs.existsSync(path.join(copy, 'A.lean')), 'the copy stays while the session lasts');
      // Four files stay open. A fifth closes the one used longest ago: here `Sub/B.lean`, as
      // `A.lean` was opened again after it.
      page.events.length = 0;
      for (const name of ['C', 'D', 'E']) await ask('/v2/live/open', { path: `${name}.lean` });
      await page.until((e) => e.t === 'opened' && e.path === 'E.lean', 'the fifth file');
      assert.deepStrictEqual(page.events.filter((e) => e.t === 'closed').map((e) => e.path), ['Sub/B.lean']);
      assert.deepStrictEqual([...h.live.sessions.get('o/r').server.docs.keys()], ['A.lean', 'C.lean', 'D.lean', 'E.lean']);

      // A run of another commit outside the pull request is in a copy of its own: the server stays.
      h.start({ repo: 'o/r', sha: second, pr: null, paths: ['Gone.lean'] });
      await h.idle();
      assert.strictEqual(h.live.sessions.get('o/r').id, opened.session, 'a run in another copy leaves the server running');
      assert.strictEqual(h.live.sessions.get('o/r').state, 'ready');
      // A run on another commit of the pull request takes its copy: the server on this one stops first.
      h.start({ repo: 'o/r', sha: second, pr: 5, side: 'head', paths: ['Gone.lean'] });
      assert.strictEqual(await page.until(() => false, 'the end'), null);
      assert.strictEqual(page.last.state, 'closed');
      assert(/another commit/.test(page.last.error), page.last.error);
      assert(page.events.some((e) => e.t === 'stopped'));
      assert.strictEqual((await ask('/v2/live/send', { session: opened.session, messages: [] })).state, 'closed');
      // A session on the other commit, which opening the first one again ends.
      const other = await ask('/v2/live/open', { path: 'A.lean' }, second);
      assert.notStrictEqual(other.session, opened.session);
      const otherPage = reader(other.session, second);
      assert.strictEqual((await otherPage.until((e) => e.t === 'lsp' && e.m.method === 'textDocument/publishDiagnostics', 'diagnostics')).m.params.diagnostics[0].message, 'read 31 characters');
      const back = await ask('/v2/live/open', { path: 'A.lean' });
      assert.strictEqual(await otherPage.until(() => false, 'the end'), null);
      assert(/another commit/.test(otherPage.last.error), otherPage.last.error);
      // A server that stops says why, and the session is over.
      const backPage = reader(back.session);
      await backPage.until((e) => e.t === 'opened', 'the file');
      await ask('/v2/live/send', { session: back.session, messages: [{ method: 'crash' }] });
      assert.strictEqual(await backPage.until(() => false, 'the end'), null);
      assert.strictEqual(backPage.last.state, 'error');
      assert(/the server fell over/.test(backPage.last.error), backPage.last.error);
      // The same commit read outside the pull request is another session, in the commit's own
      // copy: the pull request's code has not run there.
      const inPr = await ask('/v2/live/open', { path: 'A.lean' });
      const inPrPage = reader(inPr.session);
      await inPrPage.until((e) => e.t === 'opened', 'the file');
      const last = await ask('/v2/live/open', { path: 'A.lean' }, first, {});
      assert.notStrictEqual(last.session, inPr.session);
      assert.strictEqual(await inPrPage.until(() => false, 'the end'), null);
      assert(/elsewhere/.test(inPrPage.last.error), inPrPage.last.error);
      const lastDoc = await reader(last.session).until((e) => e.t === 'opened', 'the file');
      assert.notStrictEqual(path.dirname(urlPath(lastDoc.uri)), copy, 'not in the pull request\'s copy');
      assert.strictEqual(noted().find((one) => one.id === path.basename(path.dirname(urlPath(lastDoc.uri)))).context, `commit:${first}`);
      // Closing ends it, and the helper's stopping removes the copies.
      assert.strictEqual((await ask('/v2/live/close', { session: last.session })).state, 'closed');
      assert.strictEqual((await ask('/v2/live/poll', { session: last.session })).state, 'closed');
      assert.strictEqual(h.live.sessions.size, 0);
      await h.idle();
      h.shutdown();
      assert(!fs.existsSync(path.dirname(copy)), 'stopping removes the copies');

      // A session nobody reads any more ends by itself, and one nothing is asked of.
      const h2 = helper.createHelper(Object.assign({}, options, { liveGoneMs: 60 }));
      made.push(h2);
      const left = JSON.parse((await h2.handle('POST', '/v2/live/open', { repo: 'o/r', sha: first, path: 'A.lean' })).body);
      for (let i = 0; h2.live.sessions.size && i < 400; i++) await tick(20);
      const gone = JSON.parse((await h2.handle('POST', '/v2/live/poll', { repo: 'o/r', sha: first, session: left.session })).body);
      assert.strictEqual(gone.state, 'closed');
      assert.strictEqual(gone.error, 'The page is no longer open');
      h2.shutdown();

      // With room for one copy, a run elsewhere removes the session's: its server stops first.
      const h3 = helper.createHelper(Object.assign({}, options, { copies: 1 }));
      made.push(h3);
      const ask3 = async (pathname, body) => JSON.parse((await h3.handle('POST', pathname, Object.assign({ repo: 'o/r', sha: first, pr: 5, side: 'head' }, body))).body);
      const s3 = await ask3('/v2/live/open', { path: 'A.lean' });
      let said3 = s3;
      for (let i = 0; said3.state !== 'ready'; i++) { assert(i < 400, JSON.stringify(said3)); await tick(20); said3 = await ask3('/v2/live/poll', { session: s3.session }); }
      h3.start({ repo: 'o/r', sha: second, pr: null, paths: ['Gone.lean'] });
      await h3.idle();
      said3 = await ask3('/v2/live/poll', { session: s3.session });
      assert.strictEqual(said3.state, 'closed');
      assert(/copy of the repository was removed/.test(said3.error), said3.error);
      assert.deepStrictEqual(noted().map((one) => one.context), [`commit:${second}`]);
      h3.shutdown();
    } finally {
      for (const h of made) { try { h.shutdown(); } catch (err) { /* stopped already */ } }
      fs.rmSync(root, { recursive: true, force: true });
    }
  })());

  // --- The editor's side (infoview/host.js): what the infoview is told, and what it may ask.
  asyncChecks.push((async () => {
    const hctx = { console, setTimeout, clearTimeout, setInterval, clearInterval };
    hctx.self = hctx;
    vm.createContext(hctx);
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', 'infoview', 'host.js'), 'utf8'), hctx, { filename: 'infoview/host.js' });
    const { Editor, pathInRepo } = hctx.LeanLensInfoviewHost;
    const dir = 'file:///cache/repos/o/r/';
    assert.strictEqual(pathInRepo(dir, `${dir}Sub/B%20C.lean`), 'Sub/B C.lean');
    assert.strictEqual(pathInRepo(dir, `${dir}.lake/packages/mathlib/Mathlib.lean`), null, 'a dependency is not the repository');
    assert.strictEqual(pathInRepo(dir, 'file:///home/me/.elan/toolchains/x/src/lean/Init.lean'), null);
    assert.strictEqual(pathInRepo(dir, `${dir}../../secret`), null);

    // A helper played by a queue of answers to `/live/poll`.
    const asked = [];
    const polls = [];
    let pollWaiting = null;
    const answerPoll = (answer) => { if (pollWaiting) { const go = pollWaiting; pollWaiting = null; go(answer); } else polls.push(answer); };
    const toFrame = [];
    const toPanel = [];
    let fromFrame = null;
    let frameLoaded = null;
    let shown = null;
    let allowed = false;
    const editor = new Editor({
      request: (pathname, body) => {
        asked.push([pathname, body]);
        if (pathname === '/v2/allow') { allowed = true; return Promise.resolve({ ok: true }); }
        if (pathname === '/v2/live/open') return Promise.resolve(allowed ? { session: 's1', state: 'preparing', message: 'Cloning', rev: 0 } : { state: 'not_allowed', repo: body.repo });
        if (pathname === '/v2/live/poll') return polls.length ? Promise.resolve(polls.shift()) : new Promise((resolve) => { pollWaiting = resolve; });
        if (pathname === '/v2/live/send') return Promise.resolve({ sent: body.messages.length });
        return Promise.resolve({ state: 'closed' });
      },
      frame: { create: (onMessage, onReady) => { fromFrame = onMessage; frameLoaded = onReady; }, destroy: () => { fromFrame = null; }, post: (message) => toFrame.push(message) },
      panel: (message) => toPanel.push(message),
      loadConfig: () => Promise.resolve({ showGoalNames: false }),
      saveConfig: () => {},
      render: (view) => { shown = view; },
    });
    const settle = async () => { for (let i = 0; i < 20; i++) await tick(); };
    editor.render();
    assert(/Click in the Lean code/.test(shown.intro) && !shown.button, 'nothing to start without a page');
    const sha = 'a'.repeat(40);
    editor.setPage({ repo: 'o/r', sha, pr: '7', current: 'A.lean' });
    assert.strictEqual(shown.button.label, 'Start Lean');
    assert(shown.intro.includes('o/r at commit aaaaaaa') && shown.detail.includes('A.lean'));
    // A click in the code before Lean runs chooses the file, and starts nothing.
    editor.setCursor({ repo: 'o/r', sha, pr: '7', path: 'Sub/B.lean', line: 4, character: 2 });
    assert.strictEqual(asked.length, 0, 'Lean starts from its button only');
    assert(shown.detail.includes('Sub/B.lean'));
    // The repository has to be allowed first, and the button says so.
    await editor.start(false);
    assert.strictEqual(shown.button.label, 'Allow o/r and start Lean');
    assert.strictEqual(shown.button.allow, true);
    await editor.start(true);
    assert.deepStrictEqual(asked.filter(([p]) => p !== '/v2/live/poll').map(([p]) => p), ['/v2/live/open', '/v2/allow', '/v2/live/open']);
    assert.strictEqual(asked[2][1].path, 'Sub/B.lean');
    assert.strictEqual(shown.dot, 'busy');
    assert.strictEqual(shown.intro, 'Cloning');
    // Lean's server starts and opens the file: the infoview hears of the place first, then the server.
    const init = { capabilities: {}, serverInfo: { name: 'Lean', version: '1' } };
    const uri = `${dir}Sub/B.lean`;
    answerPoll({ session: 's1', state: 'ready', rev: 1, events: [{ seq: 1, t: 'server', initialize: init }, { seq: 2, t: 'opened', path: 'Sub/B.lean', uri, dir },
      { seq: 3, t: 'lsp', m: { method: 'textDocument/publishDiagnostics', params: { uri, diagnostics: [] } } }] });
    await settle();
    assert.strictEqual(toFrame.length, 0, 'nothing is said to a frame that has not loaded');
    await frameLoaded();
    assert.deepStrictEqual(toFrame.map((m) => m.api), ['changedInfoviewConfig', 'initialize', 'serverRestarted']);
    const at = { uri, range: { start: { line: 4, character: 2 }, end: { line: 4, character: 2 } } };
    assert.deepStrictEqual(JSON.parse(JSON.stringify(toFrame[1].args)), [at]);
    assert.strictEqual(shown.dot, 'ready');
    assert.strictEqual(shown.frame, true);
    // What Lean said before the infoview asked for it is said again when it asks.
    toFrame.length = 0;
    fromFrame({ call: 1, method: 'subscribeServerNotifications', args: ['textDocument/publishDiagnostics'] });
    assert.deepStrictEqual(toFrame.map((m) => m.api || m.result), [1, 'gotServerNotification']);
    // A click moves the cursor. In a file not open yet, the helper is asked to open it first.
    toFrame.length = 0;
    editor.setCursor({ repo: 'o/r', sha, pr: '7', path: 'Sub/B.lean', line: 9, character: 0 });
    assert.deepStrictEqual(JSON.parse(JSON.stringify(toFrame)), [{ api: 'changedCursorLocation', args: [{ uri, range: { start: { line: 9, character: 0 }, end: { line: 9, character: 0 } } }] }]);
    toFrame.length = 0;
    editor.setCursor({ repo: 'o/r', sha, pr: '7', path: 'A.lean', line: 0, character: 5 });
    await settle();
    assert.deepStrictEqual(asked[asked.length - 1][0] === '/v2/live/open' ? asked[asked.length - 1][1].path : asked.filter(([p]) => p === '/v2/live/open').pop()[1].path, 'A.lean');
    assert.strictEqual(toFrame.length, 0, 'the cursor waits for its file');
    answerPoll({ session: 's1', state: 'ready', rev: 1, events: [{ seq: 4, t: 'opened', path: 'A.lean', uri: `${dir}A.lean`, dir }] });
    await settle();
    assert.strictEqual(toFrame[0].api, 'changedCursorLocation');
    assert.strictEqual(toFrame[0].args[0].uri, `${dir}A.lean`);
    // The infoview's requests go to Lean, and the answers to the calls that made them.
    toFrame.length = 0;
    fromFrame({ call: 2, method: 'sendClientRequest', args: [uri, '$/lean/plainGoal', { position: { line: 1, character: 1 } }] });
    await settle();
    const sentMessages = asked.filter(([p]) => p === '/v2/live/send').pop()[1].messages;
    assert.strictEqual(sentMessages[0].method, '$/lean/plainGoal');
    answerPoll({ session: 's1', state: 'ready', rev: 1, events: [{ seq: 5, t: 'lsp', m: { id: sentMessages[0].id, result: { goals: ['⊢ True'] } } }] });
    await settle();
    assert.deepStrictEqual(JSON.parse(JSON.stringify(toFrame)), [{ result: 2, value: { goals: ['⊢ True'] } }]);
    // An RPC session is opened with Lean and kept alive by the editor.
    toFrame.length = 0;
    fromFrame({ call: 3, method: 'createRpcSession', args: [uri] });
    await settle();
    const connect = asked.filter(([p]) => p === '/v2/live/send').pop()[1].messages[0];
    assert.strictEqual(connect.method, '$/lean/rpc/connect');
    answerPoll({ session: 's1', state: 'ready', rev: 1, events: [{ seq: 6, t: 'lsp', m: { id: connect.id, result: { sessionId: '42' } } }] });
    await settle();
    assert.deepStrictEqual(JSON.parse(JSON.stringify(toFrame)), [{ result: 3, value: '42' }]);
    // Lean's silent diagnostics (its "Goals accomplished!", over the whole declaration) are not
    // the infoview's to show: it would show them at every place of a finished proof.
    const accomplished = { range: { start: { line: 0, character: 0 }, end: { line: 1, character: 0 } }, fullRange: { start: { line: 0, character: 0 }, end: { line: 9, character: 7 } }, severity: 3, isSilent: true, leanTags: [2], message: 'Goals accomplished!' };
    const unsolved = { range: { start: { line: 3, character: 0 }, end: { line: 3, character: 5 } }, severity: 1, message: 'unsolved goals' };
    toFrame.length = 0;
    answerPoll({ session: 's1', state: 'ready', rev: 1, events: [{ seq: 7, t: 'lsp', m: { method: 'textDocument/publishDiagnostics', params: { uri, version: 1, diagnostics: [accomplished, unsolved] } } }] });
    await settle();
    assert.deepStrictEqual(JSON.parse(JSON.stringify(toFrame)), [{ api: 'gotServerNotification', args: ['textDocument/publishDiagnostics', { uri, version: 1, diagnostics: [unsolved] }] }]);
    fromFrame({ call: 31, method: 'subscribeServerNotifications', args: ['textDocument/publishDiagnostics'] });
    assert.deepStrictEqual(JSON.parse(JSON.stringify(toFrame.pop().args[1].diagnostics)), [unsolved], 'nor when said again');
    toFrame.length = 0;
    fromFrame({ call: 32, method: 'sendClientRequest', args: [uri, '$/lean/rpc/call', { method: 'Lean.Widget.getInteractiveDiagnostics', params: { lineRange: { start: 4, end: 5 } }, sessionId: '42' }] });
    fromFrame({ call: 33, method: 'sendClientRequest', args: [uri, '$/lean/rpc/call', { method: 'Lean.Widget.getInteractiveGoals', params: {}, sessionId: '42' }] });
    await settle();
    const [diagCall, goalCall] = asked.filter(([p]) => p === '/v2/live/send').flatMap(([, body]) => body.messages).slice(-2);
    answerPoll({ session: 's1', state: 'ready', rev: 1, events: [
      { seq: 8, t: 'lsp', m: { id: diagCall.id, result: [accomplished, unsolved] } },
      { seq: 9, t: 'lsp', m: { id: goalCall.id, result: [accomplished] } }] });
    await settle();
    assert.deepStrictEqual(JSON.parse(JSON.stringify(toFrame)), [{ result: 32, value: [unsolved] }, { result: 33, value: [accomplished] }], 'only the answers about diagnostics are filtered');
    // Going to a definition in the repository is the page's to show; elsewhere there is nothing to show.
    fromFrame({ call: 4, method: 'showDocument', args: [{ uri: `${dir}A.lean`, selection: { start: { line: 13, character: 4 }, end: { line: 13, character: 9 } } }] });
    assert.deepStrictEqual(JSON.parse(JSON.stringify(toPanel)), [{ type: 'reveal', repo: 'o/r', sha, pr: '7', path: 'A.lean', line: 14, character: 4 }]);
    fromFrame({ call: 5, method: 'showDocument', args: [{ uri: `${dir}.lake/packages/x/X.lean` }] });
    assert.strictEqual(toPanel.length, 1);
    assert(/outside this repository/.test(shown.notice));
    // What the infoview would insert is copied instead, and the reader is told.
    fromFrame({ call: 6, method: 'copied', args: [true] });
    assert(/Copied to the clipboard/.test(shown.notice));
    toFrame.length = 0;
    fromFrame({ call: 7, method: 'runTestScript', args: ['alert(1)'] });
    assert.strictEqual(toFrame[0].error.code, -32603, 'the editor does only what it knows');
    // The page moves to another commit: Lean is stopped there.
    editor.setPage({ repo: 'o/r', sha: 'b'.repeat(40), pr: '7', current: 'A.lean' });
    assert.strictEqual(asked[asked.length - 1][0], '/v2/live/close');
    assert.strictEqual(fromFrame, null, 'and the infoview goes with it');
    assert.strictEqual(shown.button.label, 'Start Lean again');
    // Without the files from NPM there is nothing to start.
    editor.setInstalled(false);
    assert(/npm install/.test(shown.detail) && !shown.button);
  })());

  // --- The files from NPM: names of modules become the files next to them, and nothing else changes.
  asyncChecks.push(import('../scripts/build-infoview.mjs').then(({ rewriteImports, MODULES }) => {
    const source = 'import{jsx as e}from"react/jsx-runtime";import*as r from"react";const s="from\\"react\\"";const d=()=>import(u);export{d};';
    // (As es-module-lexer reports them: where each name starts and ends, and -1 for a static import.)
    const found = [
      { n: 'react/jsx-runtime', s: source.indexOf('react/jsx-runtime'), e: source.indexOf('react/jsx-runtime') + 17, d: -1 },
      { n: 'react', s: source.indexOf('"react";') + 1, e: source.indexOf('"react";') + 6, d: -1 },
      { n: undefined, s: source.indexOf('(u)') + 1, e: source.indexOf('(u)') + 2, d: source.indexOf('import(u)') },
    ];
    const targets = Object.fromEntries(Object.entries(MODULES).map(([name, [, file]]) => [name, `./${file}`]));
    assert.strictEqual(rewriteImports(source, found, targets),
      'import{jsx as e}from"./react-jsx-runtime.js";import*as r from"./react.js";const s="from\\"react\\"";const d=()=>import(u);export{d};');
    assert.throws(() => rewriteImports('import"lodash";', [{ n: 'lodash', s: 7, e: 13, d: -1 }], targets), /No file for the import "lodash"/);
    // The frame's page loads only what is in the extension.
    const frame = fs.readFileSync(path.join(__dirname, '..', 'infoview', 'frame.html'), 'utf8');
    assert(!/https?:\/\//.test(frame) && !/<script(?![^>]*\ssrc=)/.test(frame), 'no script from elsewhere, and none inline');
    const pkg = JSON.parse(fs.readFileSync(path.join(__dirname, '..', 'package.json'), 'utf8'));
    assert(/^\d+\.\d+\.\d+$/.test(pkg.devDependencies['@leanprover/infoview']), 'the infoview is one known version');
    console.log("   ✓ Infoview verified.\n");
  }));
}

// 26. Hovers at the bottom of the infoview's panel while it is open, and beside the code otherwise.
console.log("26. Testing hovers in the infoview's panel...");
{
  // A small DOM: elements with classes, children and listeners. `querySelector` gives, for each
  // selector, one element of the element's own (what `innerHTML` would have made).
  const listenersOf = (target) => (type) => (target.listeners[type] || []);
  const makeElement = (tag = 'div') => {
    const classes = new Set();
    const stubs = new Map();
    const el = {
      tagName: tag.toUpperCase(), id: '', children: [], parentNode: null, listeners: {}, dataset: {},
      textContent: '', innerHTML: '', title: '', scrollTop: 0, offsetWidth: 0, offsetHeight: 0, height: 200,
      style: { setProperty(k, v) { this[k] = v; }, removeProperty(k) { delete this[k]; } },
      classList: {
        add: (...names) => names.forEach((c) => classes.add(c)),
        remove: (...names) => names.forEach((c) => classes.delete(c)),
        contains: (c) => classes.has(c),
        toggle: (c, on) => { const want = on === undefined ? !classes.has(c) : Boolean(on); if (want) classes.add(c); else classes.delete(c); return want; },
      },
      get className() { return [...classes].join(' '); },
      set className(v) { classes.clear(); String(v).split(/\s+/).filter(Boolean).forEach((c) => classes.add(c)); },
      get parentElement() { return el.parentNode; },
      appendChild(child) {
        if (child.parentNode) child.parentNode.removeChild(child);
        child.parentNode = el;
        el.children.push(child);
        return child;
      },
      removeChild(child) { el.children = el.children.filter((c) => c !== child); child.parentNode = null; return child; },
      contains(other) { for (let n = other; n; n = n.parentNode) if (n === el) return true; return false; },
      querySelector(sel) {
        if (!stubs.has(sel)) {
          const stub = makeElement();
          if (sel.startsWith('.')) stub.classList.add(sel.slice(1));
          if (sel.startsWith('#')) stub.id = sel.slice(1);
          stub.parentNode = el;
          stubs.set(sel, stub);
        }
        return stubs.get(sel);
      },
      querySelectorAll: () => [],
      closest(sel) {
        const wanted = sel.split(',').map((s) => s.trim());
        for (let n = el; n; n = n.parentNode) {
          if (wanted.some((w) => (w.startsWith('.') && n.classList.contains(w.slice(1))) || (w.startsWith('#') && n.id === w.slice(1)))) return n;
        }
        return null;
      },
      addEventListener(type, fn) { (el.listeners[type] = el.listeners[type] || []).push(fn); },
      removeEventListener(type, fn) { el.listeners[type] = (el.listeners[type] || []).filter((f) => f !== fn); },
      getBoundingClientRect: () => ({ top: 0, left: 0, right: 0, bottom: el.height, width: 0, height: el.height }),
      setPointerCapture() {},
    };
    return el;
  };

  // Timers are kept, not run: the content script's start-up scan never happens here.
  const timers = new Set();
  const stored = [];
  let kept = { open: false, width: 500, hover: 300 }; // how the panel was left, as the worker keeps it
  let lookups = [];
  const body = makeElement('body');
  const html = makeElement('html');
  const docListeners = {};
  const dctx = {
    console, Date, Math, JSON, Promise, URL, Uint8Array,
    setTimeout: (fn, ms) => { const t = { fn, ms }; timers.add(t); return t; },
    clearTimeout: (t) => timers.delete(t),
    setInterval: () => 0, clearInterval: () => {},
    location: { pathname: '/o/r/pull/7/changes' },
    innerWidth: 1400, innerHeight: 900,
    crypto: require('crypto').webcrypto,
    navigator: { clipboard: { writeText: () => Promise.resolve() } },
    CSS: { highlights: new Map() },
    Highlight: function (...ranges) { this.ranges = ranges; },
    getComputedStyle: () => ({ overflowY: 'visible', maxWidth: '460px', backgroundColor: 'rgb(13, 17, 23)' }),
    requestAnimationFrame: (fn) => fn(),
    Node: { ELEMENT_NODE: 1, TEXT_NODE: 3 }, NodeFilter: { SHOW_TEXT: 4 },
    MutationObserver: function () { this.observe = () => {}; },
    document: {
      body, documentElement: html, getElementById: () => null, querySelectorAll: () => [],
      createElement: (tag) => makeElement(tag),
      addEventListener: (type, fn) => { (docListeners[type] = docListeners[type] || []).push(fn); },
      removeEventListener: (type, fn) => { docListeners[type] = (docListeners[type] || []).filter((f) => f !== fn); },
    },
    chrome: {
      runtime: {
        lastError: null, onMessage: { addListener: () => {} }, getURL: (p) => `chrome-extension://lens/${p}`,
        sendMessage: (message, cb) => {
          if (message.action === 'GET_SETTINGS') cb && cb({ settings: { enabled: true, enableHelper: false } });
          else if (message.action === 'LOOKUP_TOKEN') lookups.push({ message, answer: cb });
          else if (message.action === 'INFOVIEW_PANEL') {
            if (message.state) { kept = JSON.parse(JSON.stringify(message.state)); stored.push(kept); }
            if (cb) cb({ state: kept });
          } else if (cb) cb(null);
        },
      },
      // (No `storage`: a content script is not given the extension's, and asks the worker.)
    },
  };
  dctx.window = dctx; dctx.self = dctx; dctx.globalThis = dctx;
  const winListeners = {};
  dctx.addEventListener = (type, fn) => { (winListeners[type] = winListeners[type] || []).push(fn); };
  vm.createContext(dctx);
  const manifest = JSON.parse(fs.readFileSync(path.join(__dirname, '..', 'manifest.json'), 'utf8'));
  for (const f of manifest.content_scripts[0].js) vm.runInContext(fs.readFileSync(path.join(__dirname, '..', f), 'utf8'), dctx, { filename: f });
  const view = dctx.VersoTooltipView;
  const panel = dctx.LeanInfoviewPanel;
  const CI = dctx.VersoContentInternals;
  const title = () => view.container.querySelector('#verso-title').textContent;
  const shaded = () => (dctx.CSS.highlights.has('lean-lens-hover') ? dctx.CSS.highlights.get('lean-lens-hover').ranges : null);
  const rect = { left: 40, right: 80, top: 100, bottom: 116 };
  const card = (name, more = {}) => Object.assign({ name, kind: 'def', typeSignature: `def ${name} : Nat`, docstring: 'A number.', source: 'loogle' }, more);

  // Beside the code while there is no panel.
  view.show(card('foo'), rect, ['foo-range']);
  assert.strictEqual(view.container.parentNode, body);
  assert.notStrictEqual(view.container.style.left, '', 'placed beside the code');
  assert.deepStrictEqual(shaded(), ['foo-range']);

  // The panel comes, as it was left: hidden, 500 wide, with hovers 300 high. Hovers stay beside the code.
  panel.pageInfo = () => ({ owner: 'o', name: 'r', repo: 'o/r', pr: '7', sha: 'a'.repeat(40), files: ['A.lean'], current: 'A.lean' });
  panel.refresh(true);
  assert.strictEqual(panel.width, 500);
  assert.strictEqual(panel.root.style['--lean-infoview-hover-height'], '300px');
  assert.strictEqual(view.dock, null);
  // Opened, it takes the hover shown into its bottom, out of its place beside the code.
  panel.setOpen(true);
  const hover = panel.root.querySelector('.lean-infoview-hover');
  assert.strictEqual(view.dock, hover);
  assert.strictEqual(view.container.parentNode, hover);
  assert(view.container.classList.contains('verso-docked'));
  assert(view.isVisible() && title() === 'foo', 'the hover open beside the code moves into the panel');
  assert(hover.classList.contains('verso-dock-filled'), 'the hint gives way');
  assert.strictEqual(view.container.style.left, '');
  assert(/Esc/.test(view.container.querySelector('#verso-close-btn').title));

  // In the panel: no run of Lean of its own; an estimate says so, Lean's own hover says nothing.
  const barText = view.container.querySelector('#verso-helper-text');
  const barBtn = view.container.querySelector('#verso-helper-btn');
  const bar = view.container.querySelector('#verso-helper-bar');
  let ran = 0;
  view.show(card('foo'), rect, ['foo-range'], { goals: null, messages: [], helper: { state: 'missing', run: () => ran++ } });
  assert.strictEqual(barText.textContent, 'Estimated: not checked by Lean');
  assert(barBtn.classList.contains('verso-hidden'), 'no Run Lean in the panel');
  assert(!bar.classList.contains('verso-hidden'));
  view.show(card('foo', { source: 'lean' }), rect, ['foo-range'], { goals: null, messages: [], helper: { state: 'ready' } });
  assert(bar.classList.contains('verso-hidden'));
  // A proof state beside a definition stays in one column: the panel is narrow.
  view.show(card('foo', { source: 'lean' }), rect, ['foo-range'], { goals: { at: true, tactic: 'simp', goals: ['⊢ True'] }, messages: [], helper: { state: 'ready' } });
  assert(!view.container.classList.contains('verso-two-col'));
  assert.strictEqual(ran, 0);

  // The pointer moving away leaves the hover. A lookup under way puts a bar over it; when it
  // finds nothing, the hover stays as it was, with its own code shaded again.
  view.show(card('foo'), rect, ['foo-range']);
  view.scheduleHide(0);
  assert.strictEqual(view.hideTimer, null, 'a docked hover is not closed by moving away');
  view.showLoading('bar', rect, ['bar-range']);
  assert(view.container.classList.contains('verso-loading'));
  assert.strictEqual(title(), 'foo', 'the hover shown stays while the next is looked up');
  assert.deepStrictEqual(shaded(), ['bar-range']);
  view.hide(false);
  assert(view.isVisible() && !view.container.classList.contains('verso-loading'));
  assert.deepStrictEqual(shaded(), ['foo-range']);
  // Keys typed in a text field are the field's (Esc leaves a comment, Option makes a symbol).
  const press = (key, target) => (winListeners.keydown || []).forEach((fn) => fn({ key, target, preventDefault: () => {} }));
  const field = makeElement('textarea');
  field.closest = (sel) => (/textarea/.test(sel) ? field : null);
  press('Alt', field);
  press('Escape', field);
  assert(view.isVisible() && !view.isPinned, 'typing in a comment leaves the hover alone');
  const elsewhere = makeElement('span');
  press('Alt', elsewhere);
  assert(view.isPinned, 'Alt elsewhere keeps the hover');
  press('Alt', elsewhere);
  // Esc (or the close button) clears it, and the hint shows again.
  press('Escape', elsewhere);
  assert(!view.isVisible() && !hover.classList.contains('verso-dock-filled'));
  assert.strictEqual(shaded(), null);
  // With nothing shown yet, a lookup shows its spinner in the panel, which goes when nothing is found.
  view.showLoading('baz', rect, ['baz-range']);
  assert(view.isVisible() && view.loadingCard && title() === 'baz');
  view.hide(false);
  assert(!view.isVisible() && !hover.classList.contains('verso-dock-filled'));

  // A lookup under way when the pointer goes into the panel is dropped: the hover being read stays.
  CI.setSettings({ enableHelper: false, enablePRScanner: false, enableBuiltins: false });
  dctx.VersoBinderContext.fileRefFromDom = () => ({ owner: 'o', repo: 'r', pr: '7', sha: 'a'.repeat(40), side: 'right', path: 'A.lean', line: 3 });
  dctx.VersoBinderContext.contextFromDom = () => 'theorem t : Foo.bar = 1 := rfl';
  const lookUp = (token) => {
    lookups = [];
    CI.hovering(token);
    CI.triggerHoverLookup({ token, subToken: token, chainUpToCursor: token, fullChain: token, linePrefix: 'theorem t : ', lineSuffix: ' = 1 := rfl',
      boundingRect: rect, shade: [`${token}-range`], textNode: {}, column: 12, columnEnd: 12 + token.length, caret: 13 });
    assert.strictEqual(lookups.length, 1, `${token} is looked up`);
    return lookups[0];
  };
  let pending = lookUp('Foo.bar');
  pending.answer({ success: true, data: card('Foo.bar') });
  assert.strictEqual(title(), 'Foo.bar', 'an answer that arrives is shown in the panel');
  pending = lookUp('Foo.baz');
  view.showLoading('Foo.baz', rect, ['Foo.baz-range']);
  const outside = makeElement('span');
  body.appendChild(outside);
  for (const fn of docListeners.mouseover) fn({ target: outside });
  assert(view.container.classList.contains('verso-loading'), 'moving about the page drops nothing');
  for (const fn of docListeners.mouseover) fn({ target: view.container.querySelector('#verso-title') });
  assert(!view.container.classList.contains('verso-loading'), 'into the panel: the bar goes');
  pending.answer({ success: true, data: card('Foo.baz') });
  assert.strictEqual(title(), 'Foo.bar', 'and the answer that comes after is not shown');
  assert.deepStrictEqual(shaded(), ['Foo.bar-range']);

  // The line between the infoview and the hovers moves; the height is kept, within bounds.
  const split = panel.root.querySelector('.lean-infoview-split');
  hover.height = 300;
  stored.length = 0;
  listenersOf(split)('pointerdown').forEach((fn) => fn({ clientY: 600, pointerId: 1, preventDefault: () => {} }));
  assert(panel.root.classList.contains('lean-infoview-splitting'), 'the frame lets the pointer through while dragging');
  listenersOf(split)('pointermove').forEach((fn) => fn({ clientY: 500 }));
  assert.strictEqual(panel.root.style['--lean-infoview-hover-height'], '400px');
  listenersOf(split)('pointerup').forEach((fn) => fn({}));
  assert(!panel.root.classList.contains('lean-infoview-splitting'));
  assert.strictEqual(stored[stored.length - 1].hover, 400);
  panel.setHoverHeight(10);
  assert.strictEqual(panel.hoverHeight, 60, 'never too low to read');
  panel.setHoverHeight(5000);
  assert.strictEqual(panel.hoverHeight, 900 - 120, 'and the infoview keeps some room');
  panel.setHoverHeight(null);
  assert.strictEqual(panel.root.style['--lean-infoview-hover-height'], undefined);

  // Hidden, the panel gives hovers back to the code; open again, it takes them; gone from the page, it gives them back.
  view.show(card('foo'), rect, ['foo-range']);
  panel.setOpen(false);
  assert.strictEqual(view.dock, null);
  assert.strictEqual(view.container.parentNode, body);
  assert(!view.container.classList.contains('verso-docked') && !view.isVisible());
  assert.strictEqual(shaded(), null);
  view.show(card('foo'), rect, ['foo-range']);
  assert.notStrictEqual(view.container.style.left, '', 'placed beside the code again');
  view.scheduleHide(50);
  assert(view.hideTimer, 'and closed when the pointer leaves');
  view.clearHideTimer();
  assert(!/Esc/.test(view.container.querySelector('#verso-close-btn').title) || /Close/.test(view.container.querySelector('#verso-close-btn').title));
  panel.setOpen(true);
  assert.strictEqual(view.dock, hover);
  panel.refresh(false);
  assert.strictEqual(view.dock, null, 'no panel on the page: hovers beside the code');
  // The extension reloaded since the page was opened: its functions throw, and the panel says
  // to reload the page instead of failing.
  dctx.chrome.runtime.getURL = () => { throw new Error('Extension context invalidated.'); };
  panel.frame = null;
  panel.setOpen(false);
  panel.setOpen(true);
  panel.setOpen(false);
  panel.setOpen(true);
  const ivBody = panel.root.querySelector('.lean-infoview-body');
  const stale = ivBody.children.filter((el) => el.classList.contains('lean-infoview-stale'));
  assert.strictEqual(stale.length, 1, 'said once');
  assert(/Reload the page/.test(stale[0].textContent));
  assert.strictEqual(panel.frame, null);
  console.log("   ✓ Hovers in the infoview's panel verified.\n");
}

// The /changes view: its `div.blob-wrapper.data.file` elements name no file, and must not hide
// the labelled regions that do (no Lean file found meant no outline and no infoview).
{
  console.log("Testing the files found on GitHub's /changes view...");
  const el = (attrs, extra = {}) => Object.assign({ getAttribute: (k) => (k in attrs ? attrs[k] : null), querySelector: () => null }, extra);
  const labels = {
    l1: { textContent: '\u200eMathlib/Algebra/Module/Lattice/Integral.lean\u200e' },
    l2: { textContent: '\u200eMathlib.lean\u200e' }
  };
  const blobs = [el({ class: 'blob-wrapper data file' }), el({ class: 'blob-wrapper data file' })];
  const regions = [el({ 'aria-labelledby': 'l1', role: 'region' }), el({ 'aria-labelledby': 'l2', role: 'region' })];
  const saved = context.document;
  context.document = {
    querySelectorAll: (sel) => (sel === '[role="region"][aria-labelledby]' ? regions : blobs),
    getElementById: (id) => labels[id] || null
  };
  try {
    assert.deepStrictEqual([...prScanner.filePaths()], ['Mathlib/Algebra/Module/Lattice/Integral.lean', 'Mathlib.lean']);
    assert.deepStrictEqual([...prScanner.fileContainers()].map((e) => regions.indexOf(e)), [0, 1]);
    // A classic container that names its file is still the one used.
    const classic = el({ 'data-tagsearch-path': 'A.lean', 'data-path': 'A.lean' });
    context.document.querySelectorAll = (sel) => (sel === '[role="region"][aria-labelledby]' ? regions : [classic, ...blobs]);
    assert.deepStrictEqual([...prScanner.fileContainers()].map((e) => e === classic), [true]);
    assert.deepStrictEqual([...prScanner.filePaths()], ['A.lean']);
  } finally {
    context.document = saved;
  }
  console.log("   ✓ /changes view files verified.\n");
}

/**
 * A private repository: GitHub's API and its raw files do not answer the worker, so it asks the
 * user's GitHub page (the content script there) for the branch's commit and the file. Run after
 * the other checks, as it stands in for the worker's requests.
 */
async function privateRepositoryChecks() {
  const realFetchText = context.fetchText;
  const asked = [];
  context.fetchText = async () => null;
  context.chrome.tabs = {
    sendMessage: (tab, message, options, cb) => {
      asked.push([tab, message.action, options.frameId, message.ref || message.sha]);
      cb({ GITHUB_REF_COMMIT: { sha: 'c'.repeat(40) }, GITHUB_FILE_LIST: { paths: ['A.lean', 'Lib/B.lean', 'sub/lakefile.toml'] } }[message.action] || { text: 'def x : Nat := 1' });
    }
  };
  try {
    // (The tab whose content script last asked the worker something.)
    workerListeners[0]({ action: 'GET_SETTINGS' }, { id: 'lean-lens-test', url: 'https://github.com/o/priv/blob/feat/x/A.lean', tab: { id: 9 } }, () => {});
    assert.strictEqual(await context.getRefCommit('o', 'priv', 'feat/x'), 'c'.repeat(40));
    assert.strictEqual(await context.getFileText({ owner: 'o', repo: 'priv', ref: 'feat/x', path: 'A.lean' }), 'def x : Nat := 1');
    assert.deepStrictEqual(asked, [[9, 'GITHUB_REF_COMMIT', 0, 'feat/x'], [9, 'READ_GITHUB_FILE', 0, 'c'.repeat(40)]]);
    // Its other files are asked of the page at once, not of the addresses that did not answer.
    const addresses = [];
    context.fetchText = async (url) => { addresses.push(url); return null; };
    assert.strictEqual(await context.getFileText({ owner: 'o', repo: 'priv', sha: 'c'.repeat(40), path: 'B.lean' }), 'def x : Nat := 1');
    assert.deepStrictEqual(addresses, []);
    // So is the list of them, when GitHub does not give it to the worker.
    const files = await context.leanFiles({ owner: 'o', repo: 'priv', sha: 'c'.repeat(40) });
    assert.deepStrictEqual([[...files.all], [...files.projects]], [['A.lean', 'Lib/B.lean'], ['sub/']]);
    assert.deepStrictEqual(addresses, [`https://github.com/o/priv/tree-list/${'c'.repeat(40)}`]);
    // With no such page either, the API is asked (of a public repository).
    context.chrome.tabs.sendMessage = (tab, message, options, cb) => cb(null);
    context.fetchText = async (url) => (url.startsWith('https://api.github.com/repos/o/pub/git/trees/') ? JSON.stringify({ tree: [{ path: 'P.lean' }, { path: 'docs' }] }) : null);
    assert.deepStrictEqual([...(await context.leanFiles({ owner: 'o', repo: 'pub', sha: 'c'.repeat(40) })).all], ['P.lean']);
    assert.strictEqual(await context.leanFiles({ owner: 'o', repo: 'pub', sha: 'main' }), null, 'a commit only');
  } finally {
    context.fetchText = realFetchText;
    delete context.chrome.tabs;
  }
  console.log("   ✓ Private repositories read through the user's GitHub page verified.\n");
}

/** What the worker looks up for a name of the library, by the `open`s at its line. */
async function openedNameChecks() {
  const real = [context.loogleExact, context.exportedClassField, context.getFileText, context.fetchText];
  context.loogleExact = async (name) => (/^(?:UpperHalfPlane|Complex)\.I$/.test(name) ? { name, type: ' : ℂ', doc: '', module: 'M' } : null);
  context.exportedClassField = async () => null;
  try {
    const meant = (...opens) => context.resolveInScope('I', scopeAt([...opens, 'x'].join('\n'), opens.length + 1), '');
    const both = await meant('open Complex', 'open UpperHalfPlane');
    assert(both.ambiguous && /`UpperHalfPlane\.I`[\s\S]*`Complex\.I`/.test(both.docstring), both.docstring);
    assert.strictEqual((await meant('open Complex', 'open UpperHalfPlane hiding I')).name, 'Complex.I');

    // In the project's own namespaces there is none to look for (nor is anyone told what they are
    // called), once all its files are read; a namespace of the library's is looked in as well.
    const sources = { 'P/A.lean': 'import P.B\nnamespace Secret\nopen Hidden Finset\ntheorem a : Fact True := x', 'P/B.lean': 'def Secret.Hidden.b : ℕ := 1\ntheorem Finset.mine : True := trivial' };
    const asked = [];
    context.loogleExact = async (name) => { asked.push(name); return name === 'Fact' ? { name, type: ' (p : Prop) : Prop', doc: '', module: 'M' } : null; };
    const look = async (repo, files, read = true) => {
      context.getFileText = async (ref) => files[ref.path] || null;
      context.fetchText = async (url) => (url.includes('/tree-list/') ? JSON.stringify({ paths: ['P/A.lean', 'P/B.lean'] }) : null);
      const [owner, name] = repo.split('/');
      const at = { owner, repo: name, sha: '9'.repeat(40) };
      if (read) for (let more; ;) { const part = await context.projectDeclarations({ ...at, ref: 'main', paths: ['P/A.lean'], more }); if (!(more = part.more)) break; }
      asked.length = 0;
      await context.lookupInFileScope('Fact', { ...at, side: 'right', path: 'P/A.lean', line: 4 }, '');
      return [...asked].sort();
    };
    assert.deepStrictEqual(await look('o/all', sources), ['Fact', 'Finset.Fact']);
    const everywhere = ['Fact', 'Finset.Fact', 'Hidden.Fact', 'Secret.Fact'];
    assert.deepStrictEqual(await look('o/unread', sources, false), everywhere, 'what is whose is not known yet');
    assert.deepStrictEqual(await look('o/part', { 'P/A.lean': sources['P/A.lean'] }), everywhere, 'nor when a file could not be read');
    assert.deepStrictEqual(await look('leanprover-community/mathlib4', sources), everywhere, 'nor in Mathlib, whose imports are not read');
  } finally {
    [context.loogleExact, context.exportedClassField, context.getFileText, context.fetchText] = real;
  }
}

Promise.all(asyncChecks).then(privateRepositoryChecks).then(openedNameChecks).then(() => {
  console.log("   ✓ Rewrite replay verified.\n");
  if (notRun.length) {
    console.log(`   ! NOT RUN (${notRun.length}), for want of a working sandbox here. LEAN_LENS_REQUIRE_SANDBOX=1 makes each a failure:`);
    for (const what of notRun) console.log(`     - ${what}`);
    console.log('');
  }
  console.log("==================================================");
  console.log("  ALL TESTS PASSED SUCCESSFULLY (100% OK)");
  console.log("==================================================");
}, (err) => {
  console.error(err);
  process.exit(1);
});

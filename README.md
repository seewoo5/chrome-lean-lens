# Lean Lens: Lean 4 hovers on GitHub

A Chrome and Firefox extension for reviewing **Lean 4** pull requests. Hover a name, a tactic or a term in a GitHub diff to see its type, docstring, and where it comes from, as you would in your editor. With a Lean backend running, [the InfoView](#the-InfoView) is displayed beside the diff, showing the goal wherever you click.

It works on GitHub's diff views (`/files` and `/changes`) and on Lean file pages (`/blob/…`) of any branch, tag or commit: hovers, the outline, **Run Lean** and the InfoView all work there too, on the commit the page shows.

## Install

1. Clone this repository.
1. If you want [the InfoView](#the-InfoView), run `npm install` in the cloned folder. It fetches [`@leanprover/InfoView`](https://www.npmjs.com/package/@leanprover/InfoView) from NPM into `InfoView/vendor/`. Other functionality works without this step.
1. Open `chrome://extensions` and switch on **Developer mode**.
1. Click **Load unpacked** and select the cloned folder.
1. Open a Lean pull request, go to **Files changed**, and hover.

After pulling updates, run `npm install` again if you use the InfoView. Then click **Reload** on the extension's card and refresh the GitHub tab.

### Firefox

The code is the same; only the manifest differs. Build the Firefox copy with Node 20+:

```bash
npm install                      # for the InfoView; skip to build without the InfoView
node scripts/build-firefox.mjs
```

1. Open `about:debugging#/runtime/this-firefox` and click **Load Temporary Add-on…**.
2. Pick `dist/firefox/manifest.json`.
3. If hovers don't appear, open `about:addons` → Lean Lens → **Permissions** and allow access to `github.com` and the other sites listed (including `127.0.0.1` and `localhost` for [real Lean](#real-lean)).

A temporary add-on stays until Firefox quits, and its settings may go with it: paste the helper's token again after loading it anew. After pulling updates, run the build again and click **Reload** in `about:debugging`. `node scripts/build-firefox.mjs --zip` also packs `dist/lean-lens-firefox-<version>.zip` for submitting to addons.mozilla.org.

## Two kinds of hovers

| | Setup | What you get |
|---|---|---|
| **Estimated** | none | The extension reads the diff or file, the project's files it imports and [Loogle](https://loogle.lean-lang.org/), and works out what Lean would show. |
| **Real Lean** | [the helper](#real-lean) | Lean itself runs on the pull request. Hovers are exactly Lean's, and tactics show their proof state. |

With the helper switched on, a tooltip says which one you are looking at.

## What a hover shows

- **Declarations** from Lean, Mathlib or the project itself: the signature as Lean prints it, the docstring, and a link to the docs or to its line in the PR or the project.
- **Local variables and hypotheses**: their type, written or inferred (from `intro`, `obtain`, `rw … at h` and the like).
- **Terms**: hover a gap, a bracket or an operator to get the term there and its type.
- **Tactics**: their documentation.
- **Declaration keywords** (`theorem`, `lemma`, `def`, …): what is in force there, as `#where` prints it: the namespaces and sections, and the `open`, `variable`, `include`, `omit`, `universe` and `set_option` commands, each with its line. On a pull request, a declaration it adds also gets [placement hints](#outline-and-placement).
- **With real Lean**: the goals after each tactic, and Lean's errors and `#check` output.

Estimated hovers follow Lean's rules for scopes, `open`, dot notation and section variables. When a type can't be worked out, no tooltip appears; when several names fit, the tooltip lists them. A project's own declarations are found in up to 400 of its files, starting from the page's and what it imports, in whichever folder it keeps its sources.

### Stepping through a proof

With real Lean, a tactic's tooltip shows what it changed, as Lean's InfoView does: in the goals **after** it, what is new is green; switch to **Before** to see what went away in red. Hypotheses are matched by name and goals by their `case`, so only the part of a type or target that changed is marked.

The ◀ ▶ buttons (or ← → once the tooltip is pinned) move to the previous or next tactic of the proof. Stepping pins the tooltip where it is, so the buttons stay under the pointer; the tactic is shaded in the diff, and the page scrolls when needed to show it beside the tooltip. Tactics come in the order they finish, as when moving through the text in the editor: a `rw`'s rules before the `rw`, the proof of a `have` before the `have`. A step that only repeats the one before it is left out.

### Outline and placement

The **Outline** button at the bottom right of a pull request's files (or a Lean file page) lists the file's declarations with their line numbers, together with the commands GitHub's symbol list leaves out: `namespace`, `section`, `end`, `open`, `variable`, `include`, `omit`, and `open … in`-style prefixes. Click a line number to go there; click a declaration to see what is in force at it.

On a pull request, the declarations it adds are marked **new**, and a ⚑ marks a hint where one might belong instead:

- it sits between two declarations that go together (`foo` and `foo'`);
- it is much more like a declaration elsewhere in the file than like its neighbours.

Similarity is read from names (their words, with duals such as `open`/`closed` and `left`/`right` counted as alike) and the constants their statements mention. It is a hint, not a rule. Both the outline and the hints come from the file's text, without Lean, so they work without the helper.

## Real Lean

The helper is a small program that has Lean run on the commit you are reading and hands the result to the extension. It works on any repository with a Lake project.

Lean can run in two places:

| | Your machine | A GitHub Codespace |
|---|---|---|
| Start with | `node helper/lean-lens-helper.mjs` | `node helper/lean-lens-helper.mjs --codespaces` |
| You need | Node 20+, `git`, [`elan`](https://github.com/leanprover/elan) | Node 20+, [`gh`](https://cli.github.com) |
| Disk used on your machine | about 3 GB per Lean version, and 10 GB for each copy of a Mathlib project in use (two at most, see [Safety](#safety)) | the results only |
| First run on a Mathlib project | minutes; less for a project that uses Mathlib, if you link a built checkout of it (Mathlib's build is taken from there) | about 6 minutes |
| Cost | none | your own Codespaces allowance |

### Set it up

1. Start the helper with one of the commands above. It prints an address and a token.
2. Open the extension's options (in Chrome, right-click its icon → **Options**; in Firefox, `about:addons` → Lean Lens → **Preferences**), switch on **Use the local helper**, and paste the address and token. They save as you type; **Test Connection** checks them.
3. On a pull request or a Lean file page, hover any name and press **Run Lean** in the tooltip. The first time on a repository, the button asks you to allow it.

The tooltip shows the progress. When the run is done, hovers on those files are Lean's own. Results are kept, so they stay instant afterwards.

After pulling updates, reload the extension and also stop the helper and start it again: a helper that was left running is still the old one. The extension uses nothing from a helper older than itself, neither its results nor its sandbox, and asks it to run or allow nothing in a form it would carry out; the tooltip and **Test Connection** say so until it is replaced. An extension that was not reloaded is in turn refused runs by a newer helper.

### On your machine

If you have a checkout of the project with its dependencies built, link it. The helper then takes from there the commits it needs, and those dependencies that are as the commit's manifest says, with their builds, instead of downloading them. It never touches the checkout itself.

```bash
node helper/lean-lens-helper.mjs --link owner/repo=/path/to/your/checkout
```

The dependencies are the point of a link: their builds are gigabytes (Mathlib's alone some 6 GB, which a fresh copy then gets in well under a minute, on macOS without using more disk), and without them a link only saves cloning the repository. They are also what the pull request's code can then read, and send out while it fetches the rest. So the helper takes only what is, as far as it can tell, public already, and leaves the rest to Lake to fetch as without a link (saying in its log which package, and why):

- **Only packages the commit's manifest names, at the commit it names, from the remote it names.** Your checkout has to have the package checked out at exactly that commit. A package left there from another branch is never looked at. (The manifest is the pull request's, so its names and commits are checked before use: a plain folder name, a full commit hash.)
- **Only packages that hold no work of yours**: nothing changed or added without being committed, no branch with commits its remote does not have, nothing stashed.
- **None of a package's git folder.** The copy gets a new one with that one commit and nothing else: no history, branches, stashes or hooks, and no settings but the remote's URL as the manifest names it, without any password, token or query in it.
- **The package's files as that commit has them**, checked out afresh, so nothing ignored or untracked comes along; **and its build** (`.lake/build`), which is what saves the time.
- **Only into a new copy**, one the helper has just made for the run, before any of the pull request's code has run in it. A copy that code has run in fetches what it is missing as without a link (code that ran there could otherwise have left a program behind, waiting for the helper to write there).

What this leaves: the helper cannot tell how a build was made, and does not check it against its sources when taking it. Lake does that when it uses one, by the sources' content, and builds anew what does not match; but a build left from something you once tried in a package and undid can still be read, and a build names the folder it was made in. And a dependency that not everyone may fetch is, for a pull request from someone who may not, as readable as a public one once it is in your checkout. If either matters to you, start the helper with `--commits-only`: it then takes the commits from your checkout and nothing else. That is remembered with each link, also when the helper is started again without it; give `--link` again without `--commits-only` to take dependencies once more. A helper that is already running goes by that too, from its next run on: each run reads the link, the checkout and whether to take its dependencies, from the settings as they are when it starts, and goes by that throughout. Every change to the settings (a link, a repository allowed) is made to them as they are on disk then, so no helper or command undoes what another wrote; a change that cannot be written changes nothing, and settings that cannot be read are reported and left as they are, never replaced. A copy that holds dependencies taken earlier (kept with `--keep-builds`) is not used by a run that takes commits only: it is removed and the run starts from a new one.

Of the checkout itself only the commit being read is taken: not your other branches, and not your own build (`.lake/build`). For mathlib4 itself, Mathlib's build is therefore downloaded as without a link. Nor its remote: the copy's is the repository's own URL on GitHub, as without a link. When a commit is missing from your checkout, the helper fetches it from your checkout's `origin` by the URL written there, credentials and all, but gives that URL to git directly and writes it nowhere in the copy.

The helper keeps little on disk. A repository's copies and their builds are removed 30 minutes after its last run and when the helper stops; only the results stay. To remove everything else it keeps:

```bash
node helper/lean-lens-helper.mjs clean
```

### In a codespace

Sign `gh` in and let it use codespaces once:

```bash
gh auth refresh -h github.com -s codespace
```

Then start the helper with `--codespaces`. From there it does the rest:

- The first **Run Lean** on a repository creates a codespace on that repository, installs Lean in it and runs there. Hovering never creates one. The helper notes which codespace that is and uses that one from then on. A codespace an earlier version of the helper used is not used again (code could run in it without a sandbox): a new one is made. The old one is left as it is, since those versions took over a codespace by the name shown for it, so it may be one of yours; `codespaces` below lists it apart, with the `gh codespace delete -c <identifier>` that deletes it.
- Results are copied to your machine, so hovers keep working after the codespace stops.
- A codespace is stopped 30 minutes after its last run and when the helper stops. GitHub deletes it after a week unused.
- If your machine sleeps or loses its network for a short while, the run carries on and is picked up again.

A free GitHub account includes 120 core-hours a month, which is 60 hours of the two-core machine the helper asks for. There is one codespace per repository because GitHub's terms allow a codespace for work on the repository it was started on.

To see, stop or delete the codespaces the helper uses. These are the ones its settings name, by the identifier GitHub gave each; a codespace is never picked by the name shown for it, so your others are left alone, and so is one that another running helper made for a run without a sandbox. One an earlier version of the helper used is listed apart and never stopped or deleted by these commands. A codespace made with other settings (another `--cache` folder, another machine) is not among them: `gh codespace list` shows it, and GitHub deletes it a week after it was last used.

```bash
node helper/lean-lens-helper.mjs codespaces
node helper/lean-lens-helper.mjs codespaces --stop
node helper/lean-lens-helper.mjs codespaces --delete
```

### The InfoView

With the Lean helper switched on, an **InfoView** tab at the right edge of a pull request's page or a Lean file's page is shown. It contains Lean's InfoView: the tactic state, expected type, messages, and widgets at the position you last clicked.

The panel can be widened or narrowed by dragging its left edge, and hidden with **⟩**. Lean keeps running while it is hidden. **Ctrl+Shift+Enter** (**⌘⇧↩** on a Mac) shows or hides it as well, except while typing in a text field such as a review comment.

While the panel is open, hovers show at its bottom, under the InfoView, instead of in a tooltip beside the code: the type and docstring of what the pointer last rested on, estimated (and marked so) or Lean's own, as the tooltip would show them. Such a hover stays when the pointer moves on, so it can be read and scrolled; the next hover replaces it, **Esc** clears it, and the pin (or **Alt**) keeps it while the pointer rests elsewhere. Drag the line above it to share the panel's height differently. With the panel hidden, hovers are tooltips again.

The InfoView panel behaves differently than in the editor in the following cases:

- **Go to definition** (Ctrl-click a name) scrolls to the right line when the definition is in the pull request's files, or opens it on GitHub when it is elsewhere in the repository. Definitions in Lean core or an upstream package are not opened.
- **Suggestions** (`Try this: …`) cannot be inserted, as the page is not editable. Clicking one puts it in the clipboard.
- **Restart File** reads the file again and rebuilds the imports.

The Lean server stops when you press **Stop**, when the page is closed or moves to another commit, and after 30 minutes without use (`--tidy-after`). **Start Lean** brings it back.

### Safety

Running Lean on a pull request runs that pull request's code: Lean executes code while it elaborates a file, and `lake` runs the project's `lakefile`. So:

- **Lean never starts on its own.** It runs when you press **Run Lean** or **Start Lean**, and only on repositories you have allowed.
- **The helper answers only the extension.** It listens on `127.0.0.1` and requires its token.
- **The code runs in a sandbox**, on macOS (`sandbox-exec`) and on Linux ([bubblewrap](https://github.com/containers/bubblewrap), which a codespace has). It has no network except while fetching the project's dependencies, and gets none of your environment. It can read the system's own files, the project's version of Lean and the repository's copy, and can change only that copy: your files it can neither read nor change, wherever you keep them (on macOS that includes `/opt`, `/usr/local`, `/Applications` and other disks, so programs installed with Homebrew are not there for it either). On macOS it also cannot open applications, read the clipboard or your terminals, or see or stop your other programs. Where there is no working sandbox (on Linux, when bubblewrap is missing or may not run; on macOS, when the check of the sandbox fails), Lean does not run.
- **While fetching dependencies on macOS**, the code's only way out is a proxy of the helper's, which makes https connections (port 443) to machines out on the internet and to nothing else: not to programs on your machine, and not to your local network. The proxy listens on a socket file in a folder of the helper's own, and that file is all the code may connect to: no port of your machine, the proxy's included. On Linux the fetching step has the network as your machine has it.
- **The network ends with the fetching step.** The step is over when its command exits, or after an hour if it has not by then (`--fetch-timeout`). Its connections are closed at that moment, and a program it left running has no way out afterwards: on Linux the sandbox ends with the command and every process in it, on macOS the proxy answers only the step it was opened for, and when the helper stops its socket is removed, which leaves such a program nothing to connect to.
- **With developer tools older than Xcode 26 on macOS** (a `git` before 2.47), or a macOS older than 13 (a `curl` before 7.84), those cannot fetch through a socket file, and dependencies are not fetched: the run stops with an error naming the tool and its version, and the helper says so when it starts. Update the developer tools (`xcode-select --install`, or Software Update) or macOS. Or start the helper with `--proxy-port-fallback`: the proxy then listens on a port of your machine for them. That works the same, with one difference: a program that a project's code left running, and that the helper could not find to stop, may still connect to that port for as long as it lives. While the helper runs the proxy is what is there, and refuses it. Once the helper has stopped, another program that came to listen on that same port would be within its reach.
- **While dependencies are fetched, the code can send out whatever it can read**: on macOS to machines on the internet over https, on Linux wherever your machine can reach. Of what is yours, that is the repository's copy. With `--link`, that copy holds from your checkout the commit being read and those dependencies, with their builds, that are as the commit's manifest says and hold no work of yours, each with a new git folder (see [On your machine](#on-your-machine) for what is checked and what that leaves; `--commits-only` takes the commit alone).
- **One pull request's code cannot touch what you see elsewhere.** Code that has run in a copy of the repository can leave files there that shape later runs. So a pull request's own commits run in a copy that only they use, and their results are shown on that pull request alone, even for a commit that another pull request or a branch has too. Every other commit (the base a pull request is compared with, a commit outside any pull request) runs in a copy that only that commit uses; its results are shown wherever that commit is. Lean's server for the InfoView runs in the copy a run would use (on a pull request's page, that pull request's), and stops if a run moves that copy to another commit or it is removed to make room. The helper keeps two copies of a repository (`--copies`), the two used last, so going between the sides of a pull request fetches nothing again; a third starts fresh and replaces the older one, as do others when the disk is too full for Mathlib's build. With a [linked checkout](#on-your-machine), a fresh copy takes its dependencies' builds from there instead of downloading them. Results made by earlier versions of the helper, which shared one copy, are no longer shown: press **Run Lean** again.
- **In a codespace** the sandbox also keeps the code away from the codespace's GitHub token. Without a working sandbox nothing runs there either.

The sandbox guards against the obvious; it is not a guarantee. `--no-sandbox` turns it off, which a project with private dependencies needs, and on macOS one whose dependencies are not fetched over https, one whose build runs a program that is part of neither macOS nor Lean, or a machine that reaches the internet only through a proxy of its own. Lean then runs with your permissions. In a codespace, where the code could then change the codespace itself and use its GitHub token, each such run gets a new codespace, deleted when the run is over: slower, since Lean is set up afresh each time. The helper notes the identifier GitHub gives that codespace (in `codespaces/` in its cache folder) before starting anything in it, and deletes that one only, never one found by its name or repository. The InfoView needs Lean to stay running, so with `--no-sandbox` it is not offered in a codespace (only for repositories run on your machine with `--here`). If the helper stops before it can, the next start deletes what was noted and no running helper is using; failing all that, GitHub deletes it an hour after it stops.

Worth knowing about what you allow:

- **Allowing a repository allows every pull request to it**, from forks too. What runs is the code of the pull request's author, not of the repository's owners.
- **The click on Run Lean is checked in the GitHub tab.** A GitHub page that was itself taken over could allow a repository and start a run without one.
- **A project chooses its Lean.** Its `lean-toolchain` may name a release from any GitHub repository; the helper installs that with elan, and the project's code runs with it.
- **A Lean file can bring widgets**: JavaScript that the InfoView loads from Lean and runs in the browser. In Chrome they run in a frame of their own, which has no network and reaches neither the extension nor the page on GitHub. In Firefox, which has no such frames, they are not run, and a widget shows an error in its place.

### Good to know

- A tactic shows the goals **after** it, and what it changed. The goals before the first tactic of a proof nested in another (`have h : T := by simp`) are not in Lean's recorded data, so that one shows its goals without a diff.
- A tactic that contains another proof, such as `exact foo (by simp)`, shows no state of its own.
- Files that need much compiled from source are slow in a codespace's two cores. `--codespace-machine standardLinux32gb` asks for four, at twice the cost.
- A codespace is built from the repository's own dev container when it has one. If that setup fails, GitHub starts the codespace in recovery mode, where Lean can't run, and the helper says so. mathlib4 is such a case today: its setup runs out of disk. Run those repositories on your machine with `--here owner/repo`.
- GitHub stops a codespace that nobody has connected to for 30 minutes. The helper keeps a running job alive, but a machine asleep for longer loses the run.
- The InfoView keeps four files open in Lean's server. Clicking in a fifth closes the one opened least recently; clicking in that one again opens it anew.
- With `--codespaces`, The Lean server runs in the repository's codespace, and the helper here forwards the InfoView's messages.
- Tested with Lean 4.35 on macOS and in GitHub's default codespace image, and with Lean 4.36 on macOS.

### Helper options

| Option | What it does |
|---|---|
| `--codespaces` | Run Lean in GitHub Codespaces instead of on this machine |
| `--link owner/repo=PATH` | Take commits, and dependencies that pass the checks, from your own checkout of a repository |
| `--commits-only` | With `--link`: take the commits only, none of the dependencies (remembered for each link until it is given again without this) |
| `--allow owner/repo` | Allow a repository ahead of time |
| `--here owner/repo` | With `--codespaces`: run this repository on your machine all the same |
| `--keep-builds` | Keep builds between runs: faster next time, more disk |
| `--keep-codespaces` | Leave codespaces running when idle and when the helper stops (not with `--no-sandbox`, where each run's codespace is deleted) |
| `--tidy-after MINUTES` | How long an unused build or codespace stays (default 30) |
| `--fetch-timeout MINUTES` | How long fetching a project's dependencies may take before it is stopped (default 60) |
| `--copies N` | How many copies of a repository are kept at a time, each with its build (default 2) |
| `--port N` | Listen on another port (default 5326) |
| `--no-sandbox` | Run a project's code without the sandbox, with your permissions (without this, no sandbox means no run) |
| `--proxy-port-fallback` | On macOS with a `git` before 2.47 or a `curl` before 7.84: fetch dependencies through a port of your machine rather than not at all (see [Safety](#safety)) |

`node helper/lean-lens-helper.mjs --help` lists the rest. The helper can also elaborate files without the extension:

```bash
node helper/lean-lens-helper.mjs run --repo owner/repo --sha <full commit hash> Path/To/File.lean
```

## Extension options

In Chrome, right-click the toolbar icon → **Options**. In Firefox, open `about:addons` → Lean Lens → **Preferences**. Changes save as you make them.

- **Hover delay** and **theme**
- **Sources** for estimated hovers: the declarations of the PR or file and of the project's files it imports, Loogle, built-in tactic docs
- **File outline**: the Outline button and its placement hints
- **Real Lean**: the helper's address and token, with a **Test Connection** button, and whether to show the **Infoview** tab. The address and token are kept apart from the other settings, in storage of the extension's own that scripts in web pages cannot read or change. A browser that gives the extension no such storage that lasts keeps them until it closes, or only until it stops the extension's background (which browsers do after a short while without use); the options page says which, and they are pasted again after that.

## Development

```bash
node test/run_tests.js
```

Some checks try the real sandbox on files made for the purpose. They can only be made where the sandbox works (on macOS, and not from inside another sandbox); elsewhere they are left out, and the end of the run lists them under `NOT RUN`. On the machine that is to vouch for the sandbox, require them, so that a sandbox that does not start, or that the helper's own check does not find, fails the run:

```bash
LEAN_LENS_REQUIRE_SANDBOX=1 node test/run_tests.js
```

The tests need no Lean installation. Many expected outputs are Lean's own hovers on the same code, and `test/demo_pr.html` imitates a GitHub diff for trying tooltips offline.

```
manifest.json     Manifest V3 configuration (Chrome)
package.json      The one dependency, @leanprover/InfoView, which `npm install` puts in InfoView/vendor/
scripts/          build-firefox.mjs: the Firefox copy in dist/firefox/, with its own manifest
                  build-InfoView.mjs: the InfoView's files from node_modules/, ready for the extension
background/       Service worker (an event page in Firefox): Loogle, caching, the helper's client
content/          Hover handling, the term engine, the PR scanner, the tooltip, goal diffs, the outline,
                  the InfoView's panel and its cursor
InfoView/         The pages in the panel: host (the InfoView's editor, which talks to the helper)
                  and frame (the InfoView itself)
options/, popup/  Settings page and toolbar popup
helper/           The helper: runs Lean (locally or in a codespace) and converts its output;
                  live.mjs keeps Lean's server running for the InfoView
test/             Tests, fixtures and the demo page
```

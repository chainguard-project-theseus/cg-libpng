# ABI and behaviour changes vs libpng 1.6.59

Every deliberate, observable difference between cg-libpng and libpng
1.6.59 has an entry in this directory. Add an entry in the PR
that introduces the difference, and set its Status to `removed` when the
difference goes away. A difference without an entry is a bug.

The format is fixed so that a maintainer can turn an entry into a downstream
patch, or into a decision that no patch is needed, without other context.

## Entry format

```markdown
### <ID>: <one-line summary>

- **Status:** active | planned | removed (<date>)
- **Since:** cg-libpng <version>
- **Area:** <subsystem the change affects>
- **Surface:** the exact functions, macros, options or error codes involved
- **libpng 1.6.59:** what upstream does
- **cg-libpng:** what we do instead
- **Why:** one or two sentences, with a design reference
- **Affected consumers:** packages or users that hit this, and how;
  "none known" if there are none
- **Detection:** how a consumer or test can tell (a probe, a grep pattern
  for consumer sources, a test name)
- **Patch recipe:** what a package patch must change: file, function, and
  the replacement logic. Write "none needed" if consumers cope unchanged,
  and say why.
```

Each entry is a file of its own, `docs/abi/ABI-<nnn>.md`, whose first
line is the entry's heading. A pull request that adds a difference adds
one file, so two pull requests that each add an entry touch different
files.

## IDs

IDs are `ABI-<nnn>`, three digits, assigned in order and never reused.

- **Picking an ID.** The next ID is one more than the highest
  `docs/abi/ABI-<nnn>.md` on `main`, and ABI-001 before the first;
  `sh scripts/abi-ledger.sh --next` prints it. A removed entry keeps its
  file, so its ID stays taken.
- **No gaps.** The files run from ABI-001 to the highest with no number
  missing. A missing number can only be a deleted file, and a deleted
  file's ID could be handed out again, so the check fails it. An
  abandoned pull request leaves no gap: its ID never reaches `main`, so
  the next pull request takes the same number. A deleted highest file
  leaves no gap either, and `--next` would hand its ID out again; one
  tree cannot show that deletion, only a comparison with `main` can.
- **Two pull requests with the same ID.** Both add the same file name,
  so the second to rebase onto `main` stops on an add/add conflict in
  `docs/abi/ABI-<nnn>.md`. Keep `main`'s file as it is, move your entry
  to the new next ID (rename the file and change its heading), and change
  every citation of the old ID that your pull request adds: reasons in
  `tests/upstream/deviations.txt`, code comments, tests and docs.
- **The check.** `sh scripts/abi-ledger.sh --check` (the `abi-ledger`
  lint check) fails when a file under `docs/abi/` other than this one is
  not named `ABI-<nnn>.md`, when a file's heading names another ID, when
  its status is not `active`, `planned` or `removed`, or when a number
  below the highest has no file.

## Entries

`sh scripts/abi-ledger.sh` lists every entry with its status and
summary. This file keeps no list of its own, so adding an entry never
changes it. Before the first entry the list is empty, and `--next`
prints ABI-001.

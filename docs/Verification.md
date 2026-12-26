# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Theorem index](Theorems.md) ·
[Proof guide](Proof.md) · [Build log](verification/build.log) ·
[Axiom log](verification/axioms.log) ·
[Comparator log](verification/comparator.log) ·
[Verso render log](verification/render.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the clean Linux verification executed on 2026-12-26 UTC
(`11:08:07` to `11:34:09` UTC) for all 90 comparison targets in
[`comparator.json`](../comparator.json), together with standalone packaging
fingerprints and `PalomarSubmission` static contract checks.

## Observed timings and resource usage

The clean verification ran in a freshly extracted directory from an empty
project `.lake/build` directory (reusing only the pinned Mathlib dependency
cache) on an `x86_64` Linux host inside a cgroup v2 scope capped at 16 vCPU
and 32 GiB RAM (`cpu.max=1600000 100000`, `memory.max=34359738368`). Each
individual Lean file compiled single-threaded (`weakLeanArgs = ["-j1"]`), with
5 Lake workers for the build stage and single-worker checks thereafter.

| Stage | Elapsed time | Resource usage | Outcome |
| --- | ---: | --- | --- |
| Clean build (`Solution`, `Challenge`, 1,373 `CoulombBEC/` modules) | 1,228.69 s | Max RSS 3.06 GiB (`3,210,016` KiB); cgroup peak 10.17 GiB (`10,925,146,112` B) | Exit 0; 21,001 Lake jobs; 1,373 project modules built; 0 warnings in proofs (90 expected `sorry` warnings only at `Challenge.lean` target slots) |
| Axiom audit (`lake env lean -j1 Axioms.lean`) | 2.04 s | Max RSS 3.72 GiB (`3,903,104` KiB) | Exit 0; all 90 targets depend only on `[propext, Classical.choice, Quot.sound]` |
| Separate-environment declaration/body check (`types.py`) | 7.16 s | Max RSS 6.88 GiB (`7,210,688` KiB) | Exit 0; all 263 declarations (90 theorems, 166 definitions, 7 `Box` structure declarations) match identically (SHA-256 `18666b02...`) |
| Dual-kernel Lake Comparator (`scripts/compare.sh`) | 219.47 s | Max RSS 1.11 GiB (`1,163,476` KiB); cgroup peak 3.57 GiB (`3,832,913,920` B) | Exit 0; `con-ron --jobs=2 --verified` accepted 69,554 declarations; Lean default kernel accepted (`Your solution is okay!`) |
| Combined measured verification stages | 1,457.36 s | 24.29 minutes total | All stages passed |
| Isolated Verso rendering of `Challenge.lean` (`render90`) | 25.30 s | Cgroup peak 17.83 GiB (`19,145,515,008` B) | Exit 0; 3,373,991 B HTML; all 90 target names rendered, 0 missing |

**Note on the two cgroup scopes in the recorded run:** During the original run
recorded in [`docs/verification/build.log`](verification/build.log), the clean
build, axiom audit, declaration comparison, and static project inspection all
finished before `scripts/constants.py` hit a Python module-name collision
because the original script directory contained a file named `types.py`
shadowing Python's standard library `types` module. After invoking
`constants.py` with `python3 -I -B -S`, re-verifying all input digests and
saved outputs, the rational constant check and Bubblewrap-isolated dual-kernel
Lake Comparator ran in a second cgroup scope recorded in
[`docs/verification/comparator.log`](verification/comparator.log). Hence no
single cgroup memory peak covers both scopes simultaneously. In this standalone
repository, `scripts/types.py` has been renamed to
[`scripts/check_types.py`](../scripts/check_types.py) and
[`scripts/verify.sh`](../scripts/verify.sh) invokes `constants.py` with
`-I -B -S` to eliminate the collision permanently.

## Non-comment Lean code integrity across standalone packaging

During packaging into this standalone repository, **no non-comment Lean code
was modified** in any of the 1,376 `.lean` files:

- `Challenge.lean` (990 lines, 55,274 bytes, SHA-256
  `0a299ccf980838a4141e11d51247bb3c799de1d533d1752344e84e6f6e5e2362`),
  `Solution.lean`, `Axioms.lean`, and 1,362 of the 1,373 modules under
  `CoulombBEC/` are **byte-for-byte identical** to the 2026-12-26 Linux clean
  verification tree.
- In the 11 detour and tile modules (`CoulombBEC/PeriodicDetours.lean` and
  `CoulombBEC/Tile{Averages,Cost,Displacement,Draws,Expansion,Multiplier,RateSum,Rates,Reveal,Scales}.lean`),
  only the module docstring attribution lines were updated from an internal
  working-tree path to the public Apache-2.0 repository URL
  `https://github.com/takkyu2/cubic-bose-hubbard-bec-lean` (`BH/ChoicesOfPaths.lean`,
  commit `7a1e0cbc6633c42036516b65c4211b0ca1f0aad2`, identical blob
  `39189a8a4f819821d2c433f6269b2048c65e4f12`).
- Stripping all Lean comments across all 1,376 `.lean` files yields the exact
  same code digest `df3bc02977a33f8bd1b6ae95ffe80c71192649906969073b9dd59e65f160ef9e`
  before and after packaging (0 non-comment byte differences).

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Verification host | Linux `x86_64` (247 GiB host RAM; 16 vCPU / 32 GiB cgroup v2 scope; Bubblewrap isolation) |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned Git packages) |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `con-ron` binary (Linux, `v4.37.0-rc2`) | SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `Challenge.lean` SHA-256 | `0a299ccf980838a4141e11d51247bb3c799de1d533d1752344e84e6f6e5e2362` (990 lines, 55,274 bytes) |
| VM-verified raw `Lean SHA256` (1,376 files) | `dd1008517faeeeeb70022530cc11cedf1088742b259aeb8ef39236dce3052aab` |
| Packaged raw `Lean SHA256` (1,376 files) | `de13879cb8eab376d9bd36cfdb21f38785fc36f0ec6a48f8e3f4b7dc4fb26452` |
| Comment-stripped Lean code SHA-256 (unchanged) | `df3bc02977a33f8bd1b6ae95ffe80c71192649906969073b9dd59e65f160ef9e` |
| `Inputs SHA256` (1,390 verification inputs) | `03051789a9c7d461af94b6c4d473d8e16752e27d6b554fa5d972433278a72bf1` |
| Lean source inventory | 1,376 `module` files (1,374 in `Solution` closure, 0 unused; 104,149 total lines; max 990 lines) |
| `docs/constants.out` cross-check | Exact 24-digit rational enclosures for $\pi$, $J$, $c_{\mathrm{dep}}$, atomic scale, and $c_{\mathrm{at}}$ |

## Reproducing the verification

Start from a clean Linux checkout with Git, Bash, `elan`, Bubblewrap (`bwrap`),
and Python 3.10+ installed, set `CON_RON` to the pinned `con-ron` executable,
and run from the repository root:

```sh
python3 -B scripts/check.py --manifest
python3 -I -B -S scripts/constants.py --terms 130 --digits 24 | cmp - docs/constants.out
lake exe cache get
VERIFY_JOBS=5 ./scripts/verify.sh
./scripts/compare.sh
```

The first two commands run completely offline without invoking Lean or creating
a `.lake/` directory.

## PalomarSubmission static checks

Using a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/063828e4d5a13cb3a5f7a5f853b3c320e2d980dc)
at commit `063828e4d5a13cb3a5f7a5f853b3c320e2d980dc`, we ran its metadata
validator (`scripts/submission_contract.py`), source inspector
(`scripts/source_requirements.py`), and comparator, license, and manifest
checks (`scripts/verify_submission.py`) locally against this standalone
repository. All static checks passed with zero errors, as recorded in
[`docs/verification/registry.log`](verification/registry.log). Hosted GitHub
Actions execution, live ORCID lookup, Palomar Registry submission, and
independent peer review are outside the scope of this local verification
record.

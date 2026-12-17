# Reproduction, evidence and scope

## Inputs and command

This is a supplement, not a copy of the earlier all-q package.
It requires the three **unmodified** Lean sources Grid.lean,
Bounds.lean, Bins.lean from the preceding [passive q package](../lv5-passive-q-20261213/README.md).
The three exact digests are in FOUNDATION.sha256. The original
SHA256SUMS file in that package has digest

    9ec1bc09c8cc6b0891b7b6615d6c534d19561aab433b1596cf1c173ac9c3f393

The default source location is a sibling folder named
`lv5-passive-q-20261213`. To check a differently named layout, pass
the absolute folder explicitly. The two packages are not modified.
With installed Lean 4.36.0 (commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and leanchecker:

```bash
sha256sum -c SHA256SUMS
PASSIVE_Q_DIR=/absolute/path/to/preceding-package \
LEAN_BIN_DIR=/path/to/lean-4.36.0-linux/bin bash verify.sh --fresh
```

Use Linux with Bash, standard GNU tools including sha256sum, cmp, awk,
grep, mktemp, nice, prlimit and taskset, and Python 3.10+ standard
library. No network, Mathlib, Lake, external dataset or cached local
proof objects are required. When the two paths are already available
by default, run `bash verify.sh --fresh` in this directory. The script
copies just the three foundation files and eight supplement modules into
a temporary directory and compiles from source with

    lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o Module.olean Module.lean

It uses a single allowed CPU at low priority with separate process
address-space limits of 2,999,984,128 bytes for Lean/checker and 128 MiB
for Python. It checks imports, scans for proof shortcuts, validates
complete theorem-to-print coverage, compares every new module's output
with the supplied AXIOMS files, and invokes `leanchecker -v Module` on
each of the eleven rebuilt modules. Default `--fresh` also invokes
`leanchecker --fresh -v Tail`; `--quick` omits only this last replay.
The foundation contributes 44 already checked theorem declarations.
The supplement has 64 theorem declarations in eight files, counting
helper lemmas and the adapted last-hit proof. They are **not** 64
independent novel results. Compilation at trust level zero and the
fresh replay passed. Of the 64 axiom reports, 54 use propext,
Classical.choice and Quot.sound; 10 use propext and Quot.sound.
No extra logical axiom is introduced.

## Kernel coverage

* **Split (6), Canonical (3):** the generalized last-hit barrier (adapted
  from the preceding Grid proof, now allowing distinct midpoint labels),
  arbitrary spaced chains, reflected ordering, doubled spacing and the
  all-even pair mergers. All indices are integers; no assumption of
  interval labels, equal reports, or endpoint divisibility is required.
* **Realize (9), Rigidity (6), Tail (9):** reduction from rational
  accuracy at every sufficiently late history to a finite split;
  endpoint pinning, complete updates and `coherent_tail`, with one
  sequence of permutations valid on the entire tail. Includes two
  controls: `strict_needed` for 3k=N and a fully specified optimal
  nonstationary first move with `early_optimal`, `early_eventually`,
  `early_not_stationary`, `no_rename_at_start`. Lean histories use the
  most recent letter at the head. The threshold in the generic statement
  is 2(q−1)r<1, where r is in posterior units.
* **Witnesses (10), Pareto (11), Joint (10):** all eight incidences of
  two successive arrivals at q=4, lower and upper bounds on the separate
  discrepancies, the sharp mixed constraint and construction, the
  equivalence of the weak and strong joint budget regions, impossibility
  of a common optimizer in the interior and unit conversion. The
  statements use rational coordinates, forecasts and radii. The
  functions `LocalBound` and `GlobalBound` quantify over **ordered**
  pairs, so one directional inequality also enforces the reverse.

## Written steps

The P4/P4+ realization is as in the parent source description. The exact
region for real reports follows by one common downward rational rounding
of posterior-unit reports. Rounding to mesh size δ increases accuracy
error and each difference bound by at most δ. Keep the labels, update
rules and temporal restrictions. If any required inequality is violated
strictly, take δ and upward rational budget slack small enough to
preserve that violation (and the strict e<1/24 condition when relevant).
Contradiction. For the all-even rigidity theorem take the same rounding
with slack strictly below the threshold. The conclusion concerns labels,
which rounding did not change. The upper constructions work directly
over the reals. No continuity of the decoder is assumed.

The proof in EXTENSION.md of the joint discrepancy law for even q>4
is written, not checked in Lean. The activation of dyadic boundaries and
the numerical limit in its lower bound are not attributed to the kernel.
The initial preregistration fixed the two separate predictions. The
mixed-budget region and first-step example were developed afterwards.
PREREG.sha256 is a local content lock, not independent proof of priority.

## Independent finite controls

* `exact.py` exhausts integer meshes N≤32 with 3k<N: 120 choices ruled
  out by parent capacity, 35 admissible. It fixes names using separated
  anchors in each layer and enumerates parent labelings without assuming
  monotonicity. At each mesh it filters all 256 free choices of four
  remaining L,H entries at the anchors before checking assignments.
  Parent/child diameters are tested by extrema of actual assigned sets,
  which need not be intervals. For 10,382 parent labelings including
  9,320 nonmonotone ones there were 62,292 post-filter table checks and
  exactly one normalized survivor per labeling. The non-dyadic N=3,k=1
  boundary instead admits six normalized maps. These are local finite
  experiments, not a claim that each labeling extends to a full machine.
* The same script checks a two-label negative control and every one of
  21,845 words of length at most seven for the ordinary and unusual
  first-step machines. It also tests 264 tradeoff settings (including
  repeated parameter values at coincident endpoints) with exact rational
  arithmetic. See [exact.json](exact.json).
* `extension.py` checks 31 even capacities 4..64, 31,682 endpoint suffixes,
  191 distinct dyadic edges summed across capacities, 1,048 tied
  boundary pairs counted by grid and capacity and 246 frontier settings.
  See [extension.json](extension.json). Both Python outputs are reproduced
  byte for byte. Neither diagnostic is itself verified Python code.

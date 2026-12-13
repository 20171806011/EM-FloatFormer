# Verification record and division of claims

## Reproduction

The scripts use no source checkout, previous release, network, Lake or
Mathlib. Use Linux with Bash, awk, grep, sha256sum, cmp, mktemp, nice,
prlimit, taskset and Python 3.10+ standard library. Start with an
**already installed** official Lean 4.36.0 release, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, including leanchecker:

```bash
sha256sum -c SHA256SUMS
LEAN_BIN_DIR=/path/to/lean-4.36.0-linux/bin bash verify.sh --fresh
```

If this Lean is already installed and selected on PATH, the environment
override is optional. `--quick` still rebuilds and checks all four modules;
it skips only the final fresh transitive replay. The default is `--fresh`.
Local imports form a single chain starting at Init. The verifier writes
its generated proof objects and temporary receipts outside the package,
sets one available CPU for Lean and leanchecker, runs at low priority,
and limits virtual address space to 2,999,984,128 bytes per Lean/checker
process and 128 MiB for the Python audit. This is not an RSS guarantee.

For each module the run uses
`lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o ...`, compares the
complete printed axiom report byte for byte, and runs `leanchecker -v`.
The final command is `leanchecker --fresh -v Exception`.
All four rebuilds, all four module checks and the final replay passed
(exit zero). Trust level 0 does not mean that classical axioms were
removed. Across 67 named theorem reports, four depend on no axioms,
three on propext alone, seven on propext and Quot.sound, and 53 on
propext, Classical.choice and Quot.sound. See the four AXIOMS files.

## Precisely what is formalized

* **Grid.lean (9):** a generic finite packing and last-hit argument;
  `middle_left`, `middle_right`, `no_layer`, and the unconstrained
  `baseline`. No interval-label assumption.
* **Bounds.lean (8):** dyadic histories, rational-accuracy separation,
  selection of a strict integer mesh, `offline_lb`, `before_after` and
  `even_lb`. The finite reduction needs equality of two reports, not
  equality of the corresponding child labels.
* **Bins.lean (27):** the explicit stationary machine, its endpoint
  invariant, odd-capacity uniqueness, the full-history offline cell
  recoder and the one-unused-label strategy. Theorems `witness`,
  `odd_sharp` and `even_sharp` give matching bounds.
* **Exception.lean (23):** a direct two-label finite lower bound,
  `clock_exception`, `pinned_exception`, and the explicit causal
  implementation `alt_implementation`. Also `late_mismatch` under its
  stated integer-mesh inequalities, `conversion` from posterior to
  probability accuracy and `physical_tie` (affine injectivity).

Lean represents histories with the newest symbol at the head. In prose
BL means first B then L. The posterior recursion is defined for every
finite word, not just tested samples. `Forecast q` permits any labeling
with values below q and a decoder on (time, label). `Causal` imposes
one-step consistency for equal labels at a given time; `Stationary`
imposes time-independent updates and readout. This formulation is
operational: use the common next label on each reachable argument and
an arbitrary label on unreachable ones. No causal condition is imposed
on an offline recoder. Errors and reports in the main proof are rational
in **posterior** units; divide the radius by four for next-A probability.

## Written steps, not claimed as additional kernel output

The matrix multiplication and conjugation in README §6 connect the
two concrete hidden processes to the recurrence. They are elementary
computations here, not extra dependencies on any earlier formalization.
The extension to real-valued forecasts needs no regularity assumption:
if a real policy strictly beat a displayed lower bound, round every
posterior-unit report down on one common rational grid of spacing
smaller than the slack. Keep labels and transitions fixed. All equalities
of reports, including global ties, and any time independence are
preserved. A rational radius between the resulting upper error bound
and the alleged strict threshold contradicts the rational theorem.
All achieving policies already have rational reports and attainable
probability outputs in [0,1].

The eventual choice of integer grids and the quantitative interval-length
bound and limit in README §5 are written consequences. `late_mismatch`
does **not** by itself assert the limiting gap. The limit was developed
after the initial conjecture and is marked accordingly. The preregistration
digest is a local content lock, not an externally timestamped priority claim.

## Independent finite diagnostics

`python3 -I -B exact.py` reproduced `exact.json`. It checked 349,504
(q, history) pairs for q=1 through 64 and depths zero through six,
including every arriving symbol. The 19,168 differences between the free
stationary rule and the offline upper-cell convention all occur at
internal boundaries of even q. Every even capacity tested has the BL/AH
tie failure for the free rule. For even q from 4 to 64 the script checked
243 eligible dyadic meshes through 2^12, 7,740 child marks and 13,893
potential gap widths. A negative control at q=2, N=16, k=15 realizes
both parity transitions and verifies why the large-even packing claim
cannot be extrapolated. The Python checks neither exhaust controllers
nor replay any earlier transition-table search; they are diagnostics,
not Lean-verified code. No active intervention or two-probe result is
claimed.

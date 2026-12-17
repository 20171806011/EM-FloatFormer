# When should the second read be a calibration read?

[中文摘要](SUMMARY.zh.md)

**Finite analytic result. No device measurements.** On an unresolved
binary question, a data call either drops out or shows a possibly inverted
bit. A reference call reads a known zero through the same sensor. Each
call costs one acquisition. The sensor can redraw the fault or reuse it;
a single reading of either command has exactly the same distribution in
both modes. The dependence mode is never revealed.

The optimal protocol does **not** first identify the mode. Take data
first. A dropout is a reason to retry data; a display is a reason to
consider calibration. The two probabilities are optimized jointly. One
controller, with private coins independent of the history, query and
noise, attains both mode-specific targets, pointwise for both truth
values. Even a randomized controller that starts with the reference
cannot improve the stated frontier.

## A strict three-way split

Let the dropout rate be 1/4, the conditional inversion rate 1/8, the
hard limit two acquisitions, and the expected limit 3/2 **separately
for every history, announced task and hidden mode**. The one-data error
is 7/32. Under unknown fully fresh versus fully shared faults:

| What the first receipt may change | Minimum worst error | Mean paid reads | Retry on loss | Calibrate on display |
|---|---:|---:|---:|---:|
| Command and stopping | 355/1952 | 3/2 | 50/61 | 24/61 |
| Only stopping, command reserved | 223/1184 | 209/148 | 25/37 | 12/37 |
| Neither, prepaid batch | 241/1184 | 3/2 | 25/74 | 6/37 |

The last two columns are conditional **useful** frequencies. In a batch
the second command, if drawn, is paid even when its result is discarded.
Parallel does not mean one paid read. Energy here means only an equal
unit charge per acquired symbol, not latency, compute, memory retention,
or measured joules.

**Memory consequence.** Store one deterministic old label before the
question is known. Demand error at most 3/16 on any one late-selected
bit of three, with inversion rates 1/9, 1/8 and 1/6 and all other settings
above. The three timing models require exactly **1, 2 and 3 old bits**.
For every positive integer m, allowing one question about any of m triples
gives **m, 2m and 3m** bits, even for nonlinear joint encoders. The
general answer is the number of distinct answer profiles on the tasks
whose two-read frontier misses the tolerance. It is not a sum over
individually designed codes.

**Imperfect sharing.** At full budget the competing law need only reuse
the first draw with probability λ; it otherwise redraws. Calibration
strictly improves the minimax value at λ > 9/25 under feedback but only
at λ > 21/37 under fixed commands. At λ = 1/2 the errors are respectively
139/800 and 47/256. Both tests have the same two permitted acquisitions.
In contrast, even two dedicated reference calls have minimax mode
identification error 593/1520 at that λ. Prediction can benefit without
reliable identification.

## Evidence and replay

- [Proof, model and limits](PROOF.md). Every optimization is within a
  specified model; no universality or publication-priority claim.
- [Exact CPU replay](exact.py), [frozen output](exact.json). The script
  independently scores every deterministic two-acquisition tree at 16
  laws and constructs matching primal/dual certificates. No third-party
  packages. Use Python 3.10+ with assertions enabled.
- Lean 4.36.0, Std only:
  [SharedNoise.lean](SharedNoise.lean) — support and controller geometry;
  [TreeAudit.lean](TreeAudit.lean) — transcript semantics, all-tree
  converse, direct attainment and old encoding;
  [Partial.lean](Partial.lean) — imperfect-sharing criterion, threshold
  and full-cost value. [Checker](verify.py), [replay log](lean.log).
  The checker validates the Linux x86-64 Lean executables by SHA-256,
  compiles in a clean directory at trust zero, checks each theorem's
  axiom report, then replays each module with ordinary and fresh kernels.

From this directory (no network needed):

```sh
sha256sum -c SHA256SUMS
python3 -B exact.py | cmp - exact.json
# Put official Linux x86-64 Lean 4.36.0 bin first on PATH, not a shim.
python3 -B verify.py > /tmp/shared-noise-recheck.log &&
  cmp /tmp/shared-noise-recheck.log lean.log
```

The finite exact replay covers 186,656 feedback-tree instances (including
the two no-read guesses per law), 1,890 paired primal/dual evaluations,
514 extra mode-specific policies, all 4,140 partitions of the eight
histories under each timing, and 48 mode-discrimination certificates.
These are not independently sampled experimental trials. Ordinary and
fresh Lean checks concern the modules, not the numerical replay.

The kernel is over rational laws and finite rational mixtures. Written
extensions include real-valued probabilities, arbitrary pair-restricted
Boolean menus, the cardinality corollary, the finite-budget envelope
algorithm for imperfect sharing, and the separate identification game.
The formal scope is mapped in the proof.

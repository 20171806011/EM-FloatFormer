# Q14: Different waveform losses buy different bits

**Cue-free does not mean task-sufficient.** On a calibrated two-tone model, the
minimum possible one-bit masked-reconstruction MSE is 3, uniquely keeping the
first tone's sign. The minimum possible one-bit cross-view MSE is also 3,
uniquely keeping the second tone's sign. The latter makes a late, second-tone
sign query perfectly answerable (versus 50% for the former). But **both are at
50% on a fixed coherent-combination query that another single bit answers
perfectly**. Every nonnegative nonzero mixture of the two training objectives
also fails that query.

This is distinct from the repository's
[Q14/U5 shortcut analysis](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer/README.md):
there a correlated recording-level cue can crowd out a physical representation;
here **all retained alternatives are physical and there is no such cue**.
There is no contradiction with a result assuming enough bottleneck capacity or
a training objective that directly constrains the relevant action.

## Protocol and signal model

Let U,V be equiprobable independent signs. A calibrated visible complex
baseband block is X[n]=U+V i^n for n=0,1,2,3 (orthogonal baseband modes at
0 and Fs/4; in a physical setup 0 means the chosen RF reference). An encoder
receives exactly this block before any query and retains at most one bit.
It receives no session, file, time, row or task identifier and no masked
or cross-view target; no later access to the input or to any test outcome.
It has the same visible input, capacity and codec class in all arms.

- **Masked waveform:** withhold a second same-view block with known tone
  amplitudes 3 and 1. Its coefficients are (3U+E1,V+E2).
- **Cross-view prediction:** withhold a calibrated alternate receiver's block
  with gains 1 and 3. Its coefficients are (U+E3,3V+E4).
- Each Ei independently takes values -1,+1 with equal probability, independent
  of the source and of the other view. In both arms predict the whole withheld
  complex block from the bit with squared error averaged over four samples.
  Heads are unconstrained and have equal information.
- **Late held tasks**, fixed before comparison: the sign of either tone on
  a noiseless diagnostic read, or the high/low energy of an independently
  specified equal-gain coherent combiner at a known phase reference. Its high
  label is |U+V|^2=4 rather than 0, i.e. UV=+1. Both outcomes are equiprobable.
  The held diagnostic produces score labels, not observations supplied to the
  decoder. Each task head may be optimal given the frozen code, to isolate
  information loss from head fitting, training instability or model size.
  Multiple task heads read the same cache without re-encoding.

We compare exact population optima evaluated under the same law on new
draws (no distribution shift needed); the audit enumerates this law exactly,
not real sessions or fitted held-out host scores. The gains are intentionally
opposed and must not be interpreted as a property of all radios.
The visible input resolves both signs exactly, so failure is due to the
one-bit objective, not raw sensor identifiability.

## Sharp one-bit calculation

Four distinct visible waveforms give 16 labeled deterministic binary maps.
Code labels are immaterial. A two-cell partition is a singleton plus triple
or one of the three balanced partitions U,V,UV; the remaining maps are constant.
For a sign S, define c_S=E[(E[S|C])^2]. A singleton plus triple has
c_S=1/4+(3/4)(1/3)^2=1/3 for **each** sign U,V,UV: all signs have two of each
value, so the triple mean is minus one third of the singleton's value.
For a balanced partition capturing one sign, its own c_S=1 and the other
two c_S=0. A constant has all three zero. Optimal sign accuracy is the sum
over cells of the larger class mass, so the singleton gets 3/4 for each.

The four samples satisfy the squared norm identity mean_n |a+b i^n|² =
|a|²+|b|², and the optimal squared-error head is the conditional mean.
Thus the two losses are respectively 12−9c_U−c_V and 12−c_U−9c_V:
noise contributes 2 in each, and the clean second moment is 10.

| Cache type (both labelings) | Masked MSE | Cross-view MSE | Held U | Held V | Held coherence |
|---|---:|---:|---:|---:|---:|
| Constant | 12 | 12 | 1/2 | 1/2 | 1/2 |
| U | **3** | 11 | **1** | 1/2 | 1/2 |
| V | 11 | **3** | 1/2 | **1** | 1/2 |
| UV | 12 | 12 | 1/2 | 1/2 | **1** |
| Any singleton vs triple | 26/3 | 26/3 | 3/4 | 3/4 | 3/4 |

For a mixture weighted lambda on masked loss and 1−lambda on cross-view
loss, minimize 12−a c_U−b c_V with a=1+8lambda and b=9−8lambda. The maximum
improvement is max(a,b); if a>b only U wins and if b>a only V wins;
if equal precisely the U and V partitions tie. Indeed a singleton captures
(a+b)/3<max(a,b), and parity and constant recover neither weighted sign.
Hence this mixed objective, **even when the prediction head can produce
arbitrary waveforms**, does not force the relation signal into the bit.
The result holds also with independent symmetric, square-integrable
mean-zero target noise of any variance: it adds a code-independent constant
to the relevant loss.

Independent encoder randomization cannot evade the coherence claim. Sample
a random deterministic map R independently of U,V and apply it (any
stochastic binary kernel on four points has such a representation).
Even with R public, its best MSE is a mean of deterministic map optima.
If R is hidden, Bayes MSE cannot decrease. For a stochastic map to reach
the optimum, every deterministic map with positive mixing weight must
itself be optimal; all such maps leave UV an independent fair sign given
C and R. The sole-task held V comparison still has 1/2 for all
masked-optimal encoders and a cross-view-optimal deterministic 1. For the
cross-only objective, an optimal hidden seed cannot obscure V in C:
its optimal MSE requires c_V=1. No extra state or source-correlated seed
is allowed.

The one-bit budget itself admits cautious compromises: a singleton gets
3/4 on all three, optimal worst-task performance (sum of the three scores
is at most 9/4 even with independent shared randomization, by the table).
A two-bit full state attains all three tasks with 1 and both MSEs with 2
(irreducible target noise); the gap is not a claim that any waveform
objective fails at arbitrary capacity.

## What to change in the benchmark

1. Freeze the same bottleneck budget across pretraining objectives. Strip
   session/file/position metadata and report independent session splits in
   later **real** trials, but do not count metadata removal as a proof of
   useful physical memory.
2. Evaluate supported **physical functions as well as modes**, e.g.
   individual phase signs plus a calibrated coherent cross term. Include an
   oracle codec for each frozen task and a common-budget compromise control;
   allow optimal or independently calibrated readouts before attributing a
   shortfall to the frozen representation.
3. Keep reconstruction and cross-view MSE separate from held single-mode
   and relation scores at each bit budget. Test whether an objective that
   explicitly preserves a relation or action changes the tradeoff. In this
   model weighting the two waveform losses more carefully can select which
   tone to keep, but cannot select the coherent relation.

## Replay / verification scope

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version   # verified with Lean 4.19.0, release
lean --trust=0 -DwarningAsError=true SSLConflict.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The independent Python checker constructs actual four-sample integer I/Q
blocks for all 64 equiprobable combinations of signs and four noises,
derives held labels from instrument quantities, fits waveform conditional
means and exact majority heads using fractions, audits all 16 binary
maps, 101 mixture weights, and the four-label control. No model calls,
new recordings, fitted real-session results or energy measurements.

Nine Lean declarations actually pass the kernel: full capture-and-score
table, both strict optima and held-task separation, the mixed-score table
and argmax for all nonnegative integer weights not both zero (hence all
rational ratios), tone-energy identity on integer coefficients, the
physical held-label equivalence, and deterministic worst-task optimum.
The probabilistic conditional-expectation reduction, arbitrary real weights,
general square-integrable noise and stochastic-encoder arguments are
written proofs, not formalized end to end.

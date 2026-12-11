# Round 3: choosing a noisy sensor after the question saves memory

## Four-protocol theorem

For the frozen rotating stream, deterministic free writes, a public clock,
even T ≥ 2, 0 < σ ≤ 1/8 and 0 < ε ≤ σ/2, the
minimum peak number of reachable labels obeys:

| Contract | Minimum state count, up to absolute constant factors | Coding bits, up to O(1) |
|---|---:|---:|
| No read | (T/ε)² | 2 log₂(T/ε) |
| Complementary read | T²σ/ε² | 2 log₂(T/ε) + log₂σ |
| Sensor chosen by the final label before the question | T²σ/ε² | 2 log₂(T/ε) + log₂σ |
| Sensor chosen by label and question | (Tσ/ε)² | 2 log₂(T/ε) + 2 log₂σ |

An externally prescribed single fixed sensor has the same rate as
preselection but not necessarily the same exact optimum. The rate for
preselection is a converse against arbitrary label-dependent choices,
not a reduction that fixes one global sensor. The pre- to postselection
saving is log₂(1/σ)+O(1) bits and becomes (1/2) log₂(1/ε)+O(1) at
σ=√ε with T free to grow. This is an asymptotic comparison with
uniform constants in the displayed domain, not a yield for every
finite instance. At σ≤ε, postselection can use a single state by
reading the queried coordinate; the main rates must not be
extrapolated across that boundary.

## How the three proofs fit

- **A — [Geometric and mixed-sensor lower bounds](https://github.com/20171806011/EM-FloatFormer/tree/0c148987a9ffb74ea512e7fec54cbab9a22393d1/research/causal-rotation-round3-lower).** In terminal coordinates a shared future input word
  translates the current uncertainty fiber. At each cut fix the
  all-zero completion, and refine a cache label by the clusters of states
  connected through coordinate differences ≤2σ in both axes. Under the
  error guarantee each edge actually has both differences ≤2ε.
  If 4ε≤2σ, the relation is transitive, yielding classes of diameter ≤2ε.
  Their translation under a common input carries every member of the
  class to the same refined successor. Thus this is a realizable
  no-read controller, not a terminal packing alone. There are at most
  K² clusters per postselect cell, with K=ceil(1/(2σ)), since the coordinate
  ranges at any cut have length at most one. Under preselection, a
  cell's sensor after the fixed completion makes any two representatives
  within 2σ along that particular axis indistinguishable for both
  queries. Representatives must separate along that axis, so only K
  classes fit. For complementary read, closeness in either axis first
  gives closeness of the other, so it too gives at most K. This argument
  does not assume a common read across labels. The no-read lower bound
  uses two-step inscribed squares after a fixed-word reduction; it does
  not assign two independent inputs to a single original step.
- **B — [Joint quantized updates and autonomous costs](https://github.com/20171806011/EM-FloatFormer/tree/cff4c0583fac74c269394577f7cfbc94df961a36/research/causal-rotation-round3-update).** Quantize each input's two terminal-frame coordinate
  increments at step size h=ε/T and update the registers immediately.
  Cumulative coordinate error is ≤ε/2. A residue whose physical period
  is strictly greater than 2(σ+ε/2) can be unwrapped against the late
  report even at a closed noise endpoint. Postselection stores two such
  residues; preselection stores one full coordinate and one residue.
  Complementary reading instead stores the full integer sum and a
  short residue, from which either coordinate residue is available;
  unwrap the measured coordinate and subtract it from the sum. No
  block-first input is held unquantized across a layer.
- **C — [Exact receipt, support and grid certificate](https://github.com/20171806011/EM-FloatFormer/tree/b4454ee4197bd8a9852fa47f645abcd750d29d7f/research/causal-rotation-round3-risk).** For each legitimate receipt retain the full attainable
  queried-coordinate range, not a surrogate pairwise action menu.
  Its midpoint is minimax. For any single probe, the worst radius is
  half the largest queried-coordinate gap of pairs whose closed receipt
  intervals overlap. Min-max order follows the declared sensor timing.
  Exact labelled feasibility retains the same successor for all histories
  sharing a label and incoming input; arbitrary separate cell covers are
  not a controller. Finite standard grids give certified error brackets
  at fixed positive noise using input contraction, with no need to cross
  the closed-noise boundary by changing σ. The same module separates conditional RMS from prior-average risk: for uniform bounded noise and deterministic loading, support error at radius 3σ/4 and tolerance 2ε is a lower-width comparator, and support at σ is an upper one. Exact feasibility and
  optimization complexity are different: these finite structural tests
  are not promised to run in polynomial time.

## Removing the public clock

The no-read order is unchanged. Store a rounded physical state and apply the same one-step rotation at every input; rounding error grows at most linearly because the rotation preserves the Euclidean norm. All four public lower bounds also apply to a stationary machine's union width, by relaxing its identical-row restriction. Encoding the phase modulo T can simulate every public scheme at an overhead of at most T in states (about log₂ T bits). Alternatively the full-state scheme gives an overhead O(1/σ²) for postselection. A sufficiently accurate shorter near period of the rotation can improve the phase construction; see B for the test and for exact arithmetic examples.

The extra cost is **not always avoidable** even in the full continuous real-input model. On an infinite even subsequence with σ=T⁻¹ᐟ² and ε=σ/T, autonomous postselection needs at least Ω(√T) times the optimal public width, hence at least (1/2) log₂ T−O(1) extra bits. The written proof couples two prefix dates that reuse the same physical label. The same later word must give the same new label in both rotated coordinate frames. Frame pairs with an intermediate angular separation constrain their shared reachable cells much more tightly than either frame alone. Counting those date-label conflicts yields the lower bound. The full proof is written with local Lean lemmas, not certified end to end. The lower factor √T and upper factor T on this subsequence are not matched. A separate exact binary example has public width 2 versus stationary width 3; B supplies also a two-band extension and a one-toggle implementation. It does not imply 2 vs 3 for all real inputs.

## Independent tests and scope

[Model and preregistration](https://github.com/20171806011/EM-FloatFormer/tree/5a923029b30d83d3a51fd50a5d2e465681949631/research/causal-rotation-round3)
precede the
[benchmark replay](https://github.com/20171806011/EM-FloatFormer/tree/e0687b21645f0bbd65628535890ced304fe34fe7/research/causal-rotation-round3).
The three-band model has exact widths 9/7/5/4 at σ=1/4, with fixed-sensor
width 6, and sharp closed-band thresholds 7/32 and 15/32. All six
pre-registered values on the changed rational rotation and mixed sensor
match. That holdout has no pre/post gap: a beneficial delay is possible,
not mandatory. The holdout enumerator does not assume the analytically
predicted class structure, and it is neither a noisy dynamics
experiment nor a test of the continuous asymptotics.

The general-direction tests rule out relying only on a terminal reachable set or a multiset of directions. A records an equal-terminal-set example with a factor Θ(T) due only to order, and a near-parallel family where the determinant also changes the pre-versus-complement comparison. In the approach to ε=σ from below, A gives explicit gap-dependent lower bounds without matching the crossover rate. These limits do not affect the matched theorem in the displayed regime.

The lower bound's finite potential follows the interval-potential line
of [Wang](https://arxiv.org/abs/2406.12149); nonparallel inscribed blocks
and a compatible-cell refinement are the additions here.
[Sequential vector quantization](https://www.cmi.caltech.edu/events/borkar_optimal_seq.pdf)
provides a finite-memory coding/control comparison, not these uniform
worst-case peak-width rates. [Action-dependent side information](https://arxiv.org/abs/0904.2311)
and [in-block memory with causal actions](https://arxiv.org/abs/1301.0926)
formalize controlled receipts in rate-distortion settings. Here
one charged finite memory is maintained online and the adversarial
question arrives only after loading. The fixed-probe pairing criterion
uses the classical [confusability principle](https://ieeexplore.ieee.org/document/1055607/).
[Topological feedback entropy](https://www.sciencedirect.com/science/article/pii/S1474667017313575)
concerns stabilizing feedback rates, not the finite-horizon terminal
task. These comparisons establish scope, not global priority.
Each package records Lean version, actual axiom outputs, exact replay,
and separate written steps.

**One remaining question.** Can the same labelled refinement or
a replacement invariant certify matching peak-width bounds in
general coupled streams with nonlinear or history-dependent
observations, where translating a compatible cluster need not
preserve the information relation?

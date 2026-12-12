# Round 4 — the cost of an autonomous clock in the same noisy rotation

## Main sequence and status

The model remains the continuous real-input rotation of Round 3 with
fixed R=(3,−4;4,3)/5. Let θ=arg(3+4i), let q be a strict record for
distance of qθ/π to an integer, and set T=2q, σ=T^−1/2 and ε=T^−3/2.
All entries below use **the same** sequence, postselection, closed
adversarial noise, uniform coordinate error, deterministic loading,
and unrestricted writes. The autonomous state charge includes the
union of reachable physical labels across all dates. No free stage
index, optional clock tick or append-at-termination operation is
available.

| Model | Prior proved bounds | This round |
|---|---|---|
| Public clock | Θ(T⁴) | Θ(T⁴), unchanged |
| Autonomous clock | Ω(T⁹ᐟ²) to O(T⁵) | Ω(T⁵/(log T)⁴) to O(T⁵) for arbitrary autonomous controllers |
| Extra memory bits | ½ log₂T to log₂T, up to additive constants | log₂T − 4 log₂log T − O(1) to log₂T + O(1) |

The new status applies to all sufficiently large strict record
denominators, not to a different parameter regime or to an exact
power law without a slowly varying factor. Tuning a smaller rotation
period on another subsequence cannot fill the gap. No hardware or
energy measurements were made.

## Proof packages

- **A. [General lower bound](https://github.com/20171806011/EM-FloatFormer/tree/f93058929528a759cc1eace70021a02bd40e4f97/research/causal-rotation-round4-lower).** A width-starved controller must share labels across many dates. Adjustable-length common paths then prevent cancellations among newly created ambiguities, until a single label exceeds its spatial capacity. Fifteen new local Lean declarations (plus the unchanged 49-declaration dependency) and exact CPU replay were independently checked.
- **B. [Constructions and an exact subclass separation](https://github.com/20171806011/EM-FloatFormer/tree/a2ce623070ac5b0777268abb78773645774849c9/research/causal-rotation-round4-upper).** A centered rotating hexagonal register gives an achievable no-read cap of (2√3/π³ + o(1))T⁵. Date-additive commutative terminal statistics provably need Θ(T⁵) states on the main record sequence. This is not a lower bound for unrestricted updates. Twelve Lean declarations and exact CPU replay were independently checked.
- **C. [Finite realization and counterexamples](https://github.com/20171806011/EM-FloatFormer/tree/1ef7b19fa9c1158bf5efaf8f242aafb6b91d7821/research/causal-rotation-round4-realization).** Two signed plants with the same projective rotations have public width 3 each, but autonomous widths 3 and 4 (still two installed bits in both cases). Two specified public traces in the same plant differ in a single transition and have identical full single-fold graphs, but need 3 and 4 physical labels. Two exhaustive solvers and 40 Lean statements were independently checked; this does not settle the continuous exponent.

The common proof principle is conditional sharing of transitions:
after two prefixes reach one physical label, every same future input
word must send them to the same physical successor. Legality of
a late noisy read must hold in **all** coordinate frames created by
that sharing. An angular proximity edge by itself is not an
unconditional state conflict. The stronger lower bound depends on
reusing the resulting burden through actual common suffix words,
not on forbidding an edge or packing final states with a free clock.

## Independent checks and corrections

- [Round 3 errata](https://github.com/20171806011/EM-FloatFormer/tree/99dc35eee6ceac52be51c53bfe4ff190274daac4/research/causal-rotation-round3-errata):
  the old finite necessity statements used single-answer tolerance
  instead of pairwise diameter. The corrected bound is 8/52.
  Whole two-question probe tables replace those false necessary
  conditions. In the continuous-band example, physically admissible
  boundary points give a lower bound even if an encoder splits
  each band. Both original state-count tables survive; the original
  preregistration and commits are unchanged.
- [Round 4 preregistration](https://github.com/20171806011/EM-FloatFormer/commit/54e2b53b37527dc525ca8c99aa3e7f2dfc479555)
  precedes its [independent oracle](https://github.com/20171806011/EM-FloatFormer/commit/2a0139e4eae4f24f6b530ec58372ff30e14c9bfc).
  Six predictions were correct: 2 versus 3 states for the nearby
  rational rotation, 7/7 without a read, and 1/1 for a periodic
  control. The new holdout was deliberately chosen via finite
  threshold stability; its exact receipt/table enumeration is
  independent of the chosen proof, but it does not test the
  continuous width exponent. The holdout rotation was not used in
  the asymptotic proof. No failed prediction needed revision.

## Technical context

[Wang's deterministic approximate counting](https://arxiv.org/abs/2406.12149)
uses layer-indexed read-once programs and a potential. The shared-row
constraint and union-width count are additional here.
[Sequential vector quantization](https://epubs.siam.org/doi/10.1137/S0363012999365261)
concerns stochastic-source decision schemes, not worst-case
finite terminal storage with an unobserved date.
[Control under communication constraints](https://mitter.lids.mit.edu/publications/106_control_under_comm_IEEEAC.pdf)
separates information/estimation from physical actuation in a different
causal interface; it is not a memory-state lower bound for this
question. [Action-dependent side information](https://arxiv.org/abs/0904.2311)
helps situate terminal probe choice, but does not tie actual update
rows across dates. Geometry uses elementary record-denominator
separation and two-dimensional uncertainty sets, with the explicit
arithmetic derivation in A/B. See the individual archives for exact
scope, reproducibility, independent replay, axioms, and what remains
written rather than end-to-end Lean. These links are precedents and
comparisons, not a priority claim.

**Most important unresolved point.** The unrestricted lower and upper bounds agree in their polynomial exponent, not yet up to constants. The geometric classification beyond this rotation also remains open.

# Round 4 — the cost of an autonomous clock in the same noisy rotation

[中文版结论与复现索引](RESULT_ZH.md)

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
| Autonomous clock | Ω(T⁹ᐟ²) to O(T⁵) | Θ(T⁵) for arbitrary deterministic autonomous controllers in the frozen model |
| Extra memory bits | ½ log₂T to log₂T, up to additive constants | log₂T + O(1) |

The matching order holds uniformly for all sufficiently large strict record denominators. The joint proof shows W_aut > 2⁻⁸²⁰ T⁵, a non-optimized asymptotic constant. No logarithmic slack remains. No hardware or energy measurements were made.

## Matching proof and independent packages

- **[B2: date bootstrap](https://github.com/20171806011/EM-FloatFormer/tree/192591b1a5896fb069dfd8263995b546fa48cd86/research/causal-rotation-round4-bootstrap).** A hypothetical width at most 2⁻⁸²⁰T⁵ forces one label to occur at ceil√T distinct dates by 7T/64. Apply the frame bound to each of two equal-length concatenations separately, then transfer both plane sums to one additive-combinatorial estimate on a grid. Seventeen local Lean declarations and exact CPU checks were independently replayed.
- **[A2: constant-block amplification](https://github.com/20171806011/EM-FloatFormer/tree/9ceef3a47ac7e6b8bf2b4c59f0a77f133d2406e5/research/causal-rotation-round4-amplification).** Once a label has this early multiplicity, thin-annulus incidence forces a many-way fixed-length branch. Varying a shared spacer then shows that one of its lengths retains a multiplicative fraction of combinations. In six rounds it violates the per-label multi-frame cap under W ≤ 2⁻⁸⁷T⁵. The A2 hypothesis and B2 conclusion overlap at width 2⁻⁸²⁰T⁵. Fifteen local declarations, including the contradiction from the explicit finite packet laws, and the seven-declaration C geometry dependency passed independent replay. The bridges to arbitrary real histories remain written.
- **[Record-gap formal supplement](https://github.com/20171806011/EM-FloatFormer/tree/a1629bad8543d8394e5b279805086f44d5ae937c/research/causal-rotation-round4-records).** Five Lean declarations connect record separation to the strict chord threshold.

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

**Most important unresolved point.** The leading constant is not known. The matching order applies to this deterministic, closed-noise two-dimensional rotation model; it is not a theorem for general dynamics, randomized encoders, or arbitrary resource budgets.

**Transfer for fixed planar rotations.** For any fixed irrational θ/π, the adjacent direction determinant is s = |sin θ| > 0. Each pair contains a centered square of side s/(2T) by the inverse row norm bound 1/s, so A's block-mass proof keeps the form c(s)n⁵T. To see this, use the same finite slack argument with its gap threshold a = 32ε/n, but reduce the reference-grid size K = floor(c′(s)n²/(Tε)) by a fixed factor to satisfy Ka ≤ np/2, where p is the new square side. Eventually a ≤ p/2 and K grows uniformly in all blocks used. The frame strips, strict record separation, sumset and annulus steps do not otherwise involve s. Decreasing the hypothesized width constant by a fixed factor restores every required heavy-child mass estimate in B2 and A2. The public lower bound also follows by applying the rescaled mass on a constant-fraction block, then dividing the per-cut refined count by O(σ⁻²) packets per label; both upper constructions retain their orders. Thus the same Θ exponents hold on that angle's own record sequence with angle-dependent constants. A fixed finite period with noncollinear adjacent directions instead needs only a bounded phase field in the rounded-residue construction, and the same public mass lower bound applies without requiring record separation. The finite 1/1 control independently exercises the absence of a clock surcharge there.

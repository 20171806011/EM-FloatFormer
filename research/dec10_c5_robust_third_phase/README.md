# How far from 90° may the C5 third phase need to move?

**Decision change.** With unequal calibration budgets, a right-angle donor can be inconclusive even when another legal donor rules out a reader that can only output the old phase or its antipode. In a worked example, a 90° donor tolerates a combined 35° budget and a 115° donor tolerates 60° (both bounds **strict**). With a shared, completely unknown phase-zero offset, a single donor cannot certify this null at all; an evenly spaced panel can, with a sharp finite-probe threshold.

This extends the noiseless third-phase diagnostic in [the preceding C5 causal criteria](https://github.com/20171806011/EM-FloatFormer/tree/0433fdd18fc3e64a9cc122f88d7ea85c924811cb/research/dec10_c5_causal_criteria). It is a deterministic test-design theorem, not a new checkpoint or RF measurement.

## 1. What is actually ruled out?

Let the frozen legacy recipient be fixed. Under the null, each reported angle must lie within its prescribed output tolerance of one of two fixed physical references: the retained recipient angle and its antipode (or, in a control, two independently calibrated nominal prototypes). Before inference, bound the angular error of each reference and of the newly generated donor. Angles live on a circle, with shortest-arc distance d. A legitimate pass requires the prediction within its preregistered angular tolerance of the donor's physical truth **and** inconsistent with every admissible output of the null. The test requires valid phase outputs; no coerced numeric answer for an abstention.

First suppose the endpoint and donor errors can vary independently over their full closed symmetric angular intervals. Let a₀ and a₁ be endpoint calibration error plus allowed null-output drift, one budget for each reference. Let b be donor calibration error plus the donor-agreement tolerance. These sums capture a worst case, not a statistical error bar. At nominal angles α₀, α₁ and γ the two null bands are centered at α₀ and α₁ with radii a₀ and a₁; the donor's possible acceptance band is centered at γ with radius b. Radii at or above a half turn cover the entire circle. The pass band is disjoint from the null exactly when

```text
d(γ, αᵢ) > aᵢ + b,  for i = 0, 1.
```

**At equality they touch.** If either inequality fails, one can choose allowable errors and one reported angle satisfying both hypotheses. This witnesses lack of a *guarantee*; an individually observed output may still land outside the null and be informative. Disjointness alone does not prove the model passes the donor test, let alone recovers transferable continuous phase. For a specific report y, when the tolerance τ_d is less than a half turn, potential agreement with the donor uses the enlarged radius τ_d+ε_d, whereas an accuracy claim valid for **every** donor calibration requires d(y,γ)+ε_d≤τ_d (the eroded band; empty if ε_d>τ_d). The larger radius is intentionally conservative for distinguishing prediction classes, not a license to certify donor accuracy.

## 2. Exact optimal donor for unequal endpoint budgets

Write C for the circumference (360° or 2π), δ=d(α₀,α₁)≤C/2, and S=C−δ, the longer arc between the references. The best allowable donor error budget before strict exclusion fails is

```text
b_max = min(C/2 − a₀, C/2 − a₁, (S − a₀ − a₁)/2).
```

There is a robust pass design for a nonnegative donor budget **iff b<b_max**, including strict failure at the boundary. If b_max≤0, no choice of one donor gives a guaranteed certificate with these envelopes.

* If |a₀−a₁|≤δ, measure a distance (S+a₀−a₁)/2 **from α₀ along the longer arc**. Both distances are then shortest-arc distances; their post-budget clearances match.
* If a₀>a₁+δ, the second clearance can never be worse by the triangle inequality, so use the antipode of α₀. Reverse the roles if a₁>a₀+δ.
* If only some nominal phases are legal, evaluate the **actual available** phases by `min_i(d(γ,α_i)−a_i)−b(γ)` and maximize. Positive means a separating design, zero is inconclusive. The continuous optimum is only an upper bound for a restricted analyzer or phase table. A planned phase must also satisfy the ordinary measurement/holdout protocol.

**Proof.** On an arc of length L between the centers, let t denote travel from α₀. Set x=a₀+b and y=a₁+b. Clearing both bands and their wrap-arounds is

```text
max(x, y − (C − L)) < t < min(C − x, L − y).
```

It is feasible iff 2x<C, 2y<C and x+y<L. The fourth candidate inequality x+y<2C−L follows from L≤C. Hence the longer arc wins; maximizing b or optimizing directly yields the formula, with the equality witness given by overlapping closed bands. In the balanced-clearance case t=(S+a₀−a₁)/2 attains it; in the dominant-radius case the antipode does. This is stronger than the two separate triangle upper bounds because it supplies the optimum, a construction, and the observational-collision lower bound.

**Operational example.** References 0° and 180°, budgets 55° and 5°. The 90° design leaves clearances 35° and 85°, so a donor with b=50° cannot certify exclusion there. At 115° both clearances are 60°, leaving **10° guaranteed separation**. With the same equipment, choosing a different phase changes the legal verdict.

### Shared oscillator/reference errors are not two independent budgets

Instead allow a common reference error and retain the full allowable **relative** calibration interval `η_donor−η_i ∈ [l_i,u_i]` in lifted angle coordinates. Let τ_i and τ_d be the output and scoring tolerances. Pair i can still collide iff

```text
γ ∈ αᵢ − [lᵢ, uᵢ] + [−(τᵢ + τ_d), τᵢ + τ_d]  (mod C).
```

This arc has center α_i−(l_i+u_i)/2 and radius (u_i−l_i)/2+τ_i+τ_d. A common additive calibration offset cancels exactly in this comparison if in the same frame; summing both common-mode error bars can falsely turn a decisive comparison into an inconclusive one. With compact joint uncertainty, existence of a collision with *one* of the two null branches only requires its one pairwise projection. If that projection has holes or depends on the chosen phase, use the corresponding union of intervals or recompute candidate-specific arcs, rather than assuming an interval is exact. A probabilistic calibration region only gives the promised coverage for the stated joint event; never turn separate per-trial error bars into guaranteed joint exclusion without accounting for their failure probabilities.

## 3. Shared-unknown calibration can make a panel decisive even when no row is

Different calibration issue: the donor settings share one unknown zero-point offset u **relative to the fixed legacy prototypes**. This is not common mode across both lanes and does not cancel within a single comparison. Assume the old/antipodal prototypes are genuinely π apart and every trial has the same combined tolerance r for all remaining residuals. The null may freely choose either old/antipodal output on each row; it must use one shared u. Collapse antipodes to a quotient circle of circumference P=π (180°). Each nominal donor q_j then permits the biases with `d_P(q_j+u,0)≤r`. All rows can be explained by the null **iff the intersection of these allowable bias arcs is nonempty**. A blinded panel that yields valid donor-agreement on every row and has empty null intersection rules out the toggle under the declared budgets. With an unobserved common zero, the panel does not certify an absolute angle for each row; joint agreement modulo that zero and independently calibrated angular accuracy are different claims.

For m distinct nominal phases and unrestricted u on the quotient, let G be the largest gap between consecutive phases, including wrap-around. The shortest arc containing all m settings has length P−G: removing a largest gap attains this, and the complement of any covering arc fits inside some empty gap. A shared bias fits all rows iff this covering arc can be centered in the tolerance band, i.e. **P−G≤2r**. Since G≥P/m for every m-point design and equally spaced phases attain equality, the minimax verdict is exact:

```text
Robust design exists if and only if r < (P/2)(1 − 1/m).
```

At equality an adversarial but admissible shared zero setting still makes every row pass. For one unrestricted setting no nonnegative r suffices; two have strict limit 45°, three 60°, four 67.5°. With a combined budget of 55°, **three settings save the test** (e.g. 30°, 90°, 150° on the 180° quotient). If the phase table has p equally spaced legal ticks, the smallest possible largest integer gap is ceil(p/m), for 1≤m≤p. Thus `2r+ceil(p/m)<p` is exact in tick units; put gaps at floor(p/m) or ceil(p/m). For an arbitrary restricted table or unequal r_j, use the actual circular intersection; with a bounded prior set for u, intersect with that set too. General non-antipodal endpoints or endpoint-specific tolerances require testing unions on the original circle; the quotient formula does not cover them.

A small bounded example: u∈[−30°,30°], r=15°, donors +30° and −30°. The first allows u∈[−30°,−15°], the second u∈[15°,30°]; each is individually ambiguous, yet joint donor agreement falsifies the two-angle null. If the offset may drift independently between these rows, both are jointly explainable again. The experimental lever is therefore not just donor spacing: interleave settings inside a block with independently defensible shared calibration, freeze the legacy recipient, and keep the order randomized/hidden. Between blocks use separate bias variables. When no shared drift bound is defensible, return “inconclusive” for this argument.

## Reproduce and coverage

```sh
python3 verify.py
lean --trust=0 -DwarningAsError=true RobustPhase.lean
sha256sum -c SHA256SUMS
```

[CPU certificate](cpu-result.json) checks the single-setting optimum and its attaining phase on **29,920** heterogeneous half-tick cases, and exact null feasibility on **49,150** tolerance choices across **4,094** distinct phase sets. Its exhaustive bias search includes the common-bias threshold ties and the bounded two-row example. No checkpoint, model outputs, actual receiver error bars or GPU were used.

[Lean 4.19.0](RobustPhase.lean) checked 14 named statements with no `sorryAx` ([axiom transcript](lean-axioms.txt)). Kernel scope: exact lifted-interval collision and longer-arc criteria, cancellation of a shared offset, gap-budget existence and converse in integer ticks, center-cover equivalence, and worked examples. The identification of circular phase geometry with lifted intervals/gap lists, analytic optimum formula and its interpretation for physical calibration are provided as written arguments. Do not use this result to claim universal phase semantics, or to bypass the independent nuisance-donor controls from the preceding note.

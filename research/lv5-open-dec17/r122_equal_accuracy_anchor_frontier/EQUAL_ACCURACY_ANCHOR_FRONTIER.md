# R122 — Equal optimal accuracy need not give equal ability to qualify that accuracy

## Matched resource model

Fix N≥2. Each independent root's encoder sees a fair sign A and a uniform private index U in [N]. It seals **one binary bit Z** using a fixed installed encoder, which may be private-randomized but cannot send an extra tag describing its random choice. Then a uniform independent late challenge V∈[N] is exposed. The production decoder guesses a true sign T from (Z,V) only. It cannot look back at A,U. On qualification roots the evaluator can decide whether to pay for T after seeing (Z,V) and earlier completed labels; the root has not revealed T or any other target-specific cue before that charge. There are hard caps n independent roots and k trusted reads. Shared registers may hold indexes and counters (O(log N+log n) bits for the constructive rules); all three cases have the same interface, and no tracker silently reads future trials. A frozen production code and its certified accuracy are being evaluated; changing to a different encoder in qualification is a different declared experiment. Root-specific internal random variables reset independently.

The comparison null makes T a fresh fair independent sign. We consider three structured alternatives:
1. **Visible rare witness:** T=A if V=1; otherwise fair independent.
2. **Diffuse:** conditional on A, T has signed bias A/N for every V.
3. **Hidden match:** T=A if U=V; otherwise fair independent.

Unlabelled source, archived and late-challenge logs have exactly the same law under all alternatives and null (for a given same installed encoder). In all three the best one-root hit rate is **1/2+1/(2N)**: even full access to the entire input cannot beat this Bayes accuracy, and the one-bit archive of A attains it. In hidden match that recorder cannot tell which deployment cases were the true exact witnesses.

## The root-and-truth frontier for fixed confidence

Let Lα=ln(1/α), α≤1/4. To distinguish the specified alternative and null with both errors ≤α, the following respective n and k are necessary and sufficient up to absolute constant factors:
```
 Visible:        n ≥ Θ(N Lα),                  k ≥ Θ(Lα).
 Diffuse:        n ≥ k ≥ Θ(N² Lα).
 Hidden match:   n ≥ Θ(N² Lα),                 k ≥ Θ(Lα)   (if optimizing only the audit).
```
Interpret “necessary and sufficient up to constants” as a lower with small absolute constant and a feasible design with sufficiently large absolute constant, not an exact confidence-risk curve. Hidden match can achieve the displayed qualification budget using an encoder with *lower* production accuracy. Imposing its optimal production accuracy restores the diffuse truth threshold. The next section quantifies this difference for any fixed stochastic code.

**Visible and diffuse proofs.** Anchor a visible root only when V=1. This occurs with probability 1/N. Store A. Its paid sign either matches deterministically (alternative) or is fair (null), giving the upper by waiting for O(Lα) such anchors with high probability under the hard root cap. Not enough eligible roots is “qualification incomplete,” not a failed route. In both families the conditional KL to null of a trusted binary endpoint with bias m is at most m² (in nats, via χ²; also ≤ln 2). No information is transmitted by an unanchored root. In the visible case even granting full raw signals leaves at most an expected n/N informative roots, yielding both lower bounds. In the diffuse case under any fixed archive the conditional bias magnitude never exceeds 1/N, so even selective acquisitions cost at least order N² Lα. Storing A and testing fresh true scores achieves it. Across-root adaptation cannot bypass the KL chain rule: at the observed pre-truth history only the newly anchored T can differ between the laws.

## Exact acting and selective-audit tradeoff in hidden match

Let Δ_v = P(Z=1|A=+1,U=v) − P(Z=1|A=−1,U=v), s=Σ_v|Δ_v|∈[0,N], and let p_z=P(Z=z). For p_z>0 the posterior target bias after (z,v) has magnitude
```
               |μ(z,v)| = |Δ_v|/(2 N p_z).
```
Signs for the two z values are opposite; the formula holds for any stochastic encoder with genuinely private independent coins. Because p_z≥s/(2N) for each label, and Δ_v²≤min(s,1)|Δ_v|, we obtain
```
 E|μ| = s/N²,   max |μ| ≤ min(1,1/s),   E μ² ≤ min(s,1)/N².
```
To verify the first equality sum over the two binary labels at each challenge v: their total absolute-bias mass is |Δ_v|/N, and the challenge is uniform. For the last inequality,
```
 E μ² = (Σ_vΔ_v²)/(4N³) · (1/p_0+1/p_1).
```
Interpret s=0 as no information at any price for that installed code. Consequently optimal known-structured action accuracy conditioned on this fixed code is exactly 1/2+s/(2N²). Validation KL under arbitrary selective anchors is bounded by both n·min(s,1)/N² and k·min(1,1/s)^2. Data processing yields **necessary** budgets
```
 n ≥ c [N² / min(s,1)] Lα,       k ≥ c max(1,s²) Lα.
```
The same lower applies to any policy buying labels based on previous results and known current (Z,V). It does not count future labels as known at root selection time.

**Matching code for every s>0.** Choose p(Z=1|A=+,U=u) equal to one on floor(s) fixed rows, to the fractional remainder on one extra row, and zero elsewhere; always output zero on A=−. Then p_1=s/(2N). For s≥1, anchor only when Z=1 and V is in the full rows. This occurs with probability s floor(s)/(2N²), and the conditional positive bias is exactly 1/s. For s<1, the one fractional row has eligible probability s/(2N²) and bias exactly one. Independent eligible truth scores are either fair under null or have the stated bias under hidden match. Preselect a sufficient target anchor count and use concentration for counts and a midpoint threshold for distinction. Under hard caps Chernoff bounds the chance of insufficient eligibility, including that failure in α. This matches both lower bounds up to absolute constants without a lookahead sample selection oracle, and the production decoder is still optimal for that code.

**Consequence at the optimal acting point.** Achieving the full 1/2+1/(2N) with a fixed one-bit hidden-match code forces s=N. Each |Δ_v|=1, so the encoder can at most choose which sign is stored in each row; its label probabilities are both 1/2 and its bias magnitude is **exactly 1/N on every observed (Z,V)**. No selective acquisition can find exact rare cases behind that optimal acting archive. By contrast a sparse code s=1 gives a perfectly decisive event and buys only order Lα truth anchors, but produces hit rate only 1/2+1/(2N²). A separate advertised switching schedule could install a sparse code on some qualification roots and the optimal code at production; that changes the statistical interface. Its ability to certify transfer depends on the asserted invariant whole-root model, and the switch/which-code flag must be separately exposed and accounted. It is not a counterexample to the same installed-code impossibility. If codes are randomly selected but zero-gap acting optimality is required for each deployed root, grant the code tag for an upper bound: exact equality still forces s=N on every positive-probability code.

## Interpretation and limits

R121 separated the same squared evidence from differing acting accuracy. This example separates equal best acting accuracy from certification cost, and cleanly distinguishes visible rare usefulness, diffuse evidence, and rare *latent* usefulness made diffuse by the optimal archive itself. It is not enough to measure the aggregate decision score and buy truth on apparently special cases unless they are special **conditional on the retained information**. Preserve independent true endpoints for evaluating selective acquisition; do not re-use cheap scores as truth or infer prevalence/support of hidden witnesses from pooled output agreement. The comparison uses an exact finite stochastic family, one frozen bit and no raw rewind. There is no external, hardware, real I/Q, native or training result here.

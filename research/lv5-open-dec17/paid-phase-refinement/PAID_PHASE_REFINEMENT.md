# Paid interval observations can replace stored phase bits, but only geometrically

Let T_1,…,T_K be independent uniform phases in turns on [0,1). One common B-bit archive M is committed from all phases before the late task (j,k), k∈{1,…,H}. The task is selected independently of the source phases. It requests prediction of X=exp(2πikT_j) under squared complex error. Utility is the explained squared norm of the conditional mean (baseline zero, perfect value one). Require utility at least c for every task, where 0<c≤4/π² is fixed; 4/π² is the standalone one-bit benchmark from R82. The readout may query **only the requested block**, with no additional timing, phase metadata, or earlier raw access.

A paid binary observation compares T_j with a chosen threshold in the fixed linear coordinate [0,1). Hard cap A calls per task; equality at a threshold occurs on a null set. In the adaptive interface thresholds may depend on M, j, k, and earlier comparison outcomes. In the fixed-list interface the entire list may depend on M, j, k, but not on comparison outcomes. Thus realizing one task or knowing the archive can legitimately change the instrument program in both cases. These are exact, noiseless, ordered comparisons, not arbitrary predicates. Independent common/private coins can be conditioned on or revealed as appropriate for an upper bound on their power; the archive bound is B bits per independent seed and seeds correlated with the phase are not free.

Put L=2^A for the adaptive interface and L=A+1 for the fixed-list interface. Without any seed arithmetic, the core bounds below depend only on the fact that the comparison transcript is piecewise constant on at most L intervals for each fixed archive, task, and coins. Thus for binary yes/no membership in any single circular arc rather than ordered comparison, the same lower holds with L=2(2^A−1)+1 or 2A+1, by counting the total endpoints (even if a leaf is disconnected).

## Exact construction: store only the unresolved subcell

Use L fixed equal coarse sectors. Adaptive search learns the sector by A bisections; fixed comparisons against its A boundaries give its sector with L=A+1. Split every coarse sector into n=ceil(2H/L) equal subcells. For each block store only the subcell number **within** its coarse sector, requiring
```
B ≤ K ceil(log₂ n).
```
At late time the paid comparisons give the coarse sector and hence the full uniform fine cell. The conditional phase expectation in a fine cell has squared magnitude sinc²(πk/(Ln)), sinc(x)=sin(x)/x. As Ln≥2H, this achieves at least 4/π² for every mode, with no stored bit at all when L≥2H. The upper uses no independently supplied calibration or shared random seed. Each task pays that block's comparisons only, not comparisons for all K blocks.

## Why mode-dependent adaptive comparisons do not beat the residual bit order

The difficult point is that different late modes may ask completely different comparison trees, so one cannot assume one common coarse answer and subtract its entropy. The ordered geometry yields an analytical common surrogate.

Fix an archive label m (and any independent common seed), and a block j. The posterior of T_j is atomless, because the prior is continuous and every positive-probability finite archive event is dominated by it. Form its J=ceil(8L/c) equal-posterior-mass quantile cells, all intervals. These cells are **not** an allowed free observation in the original protocol; they are a common comparison tool in the proof. For every specific mode and fixed late coins, the actual threshold decision tree partitions the phase line into at most L intervals, including empty leaves if needed. Only L−1 of the surrogate cells can straddle a decision boundary. On all other cells the quantile index and m suffice to simulate that task's complete comparison path and reconstruction. Clip all complex predictions to the unit disk, which does not increase squared error. Mis-simulation can then increase squared loss by at most 4 per case, for total loss at most 4L/J≤c/2. This also holds after averaging fresh private coins; the best conditional readout given the surrogate can only improve on the simulated readout. Therefore the single hypothetical quantile read jointly achieves ≥c/2 utility for every harmonic of this block.

Now let D_j be the **fixed prior-uniform** sector index on P=ceil(2πH/√(c/2)) equal bins. Harmonic k is pointwise within πH/P≤√(c/2)/2 of the center phasor of D_j. Conditional expectation contracts this approximation, so the squared posterior proxy mean is at least c/8 per harmonic in expectation given the archive and surrogate quantile. Finite Parseval over the P bins implies average posterior collision probability, and hence average modal probability, at least α=cH/(8P), a positive constant depending only on c. For each original archive state m, choose one posterior-modal fine bin for each of its J surrogate cells. The union S_m of these at most J bins captures under the **original** posterior at least the modal mass averaged over its hypothetical quantile index. This is the crucial charging step: the union already exists knowing m; its prior-uniform probability is at most J/P, and it cannot borrow J independent hidden bits from the proof construction.

If J<P, data processing on the binary event D_j∈S_m yields
```
I(D_j;M) ≥ α ln(P/J) − ln 2
```
in nats (or the analogous conditional information with independent shared seed). It follows by averaging the posterior mass times ln(P/J) and subtracting at most one bit of binary entropy. The fixed-grid D_j are independent across blocks; summing their information is bounded by H(M)≤B ln 2. Thus
```
B ln 2 ≥ K · max(0, α ln(P/J) − ln 2).
```
This lower bound depends only on the permitted number of intervals, even when each harmonic and archive label chooses its own adaptive comparisons. Together with the construction it enforces Ω_c(K[log₂ H−log₂ L−O_c(1)]_+) bits in the large-residual range. The additive constants are not an assertion that arbitrarily small positive residual always costs K bits.

## Exact zero-memory threshold, and small residual safeguards

For a uniform phase, a partition into interval lengths ℓ_i gives exact utility Σ_i ℓ_i sinc²(πkℓ_i). Hence define
```
C0(H,L) = min_{1≤k≤H} max_{ℓ_i≥0, Σ_iℓ_i=1, ≤L intervals}
                      Σ_i ℓ_i sinc²(πkℓ_i).
```
A no-archive protocol can attain c iff c≤C0(H,L), in the stated threshold interfaces. Each task can choose its own maximizing interval partition, and any given L-partition is achievable by a list or a depth-ceil(log₂ L) binary search in the corresponding interface. Random mixing with noticed coins cannot improve the maximum. This is an exact finite-dimensional criterion, not a closed formula for the optimizing partition.

If c exceeds C0, consider its hardest mode with that gap. Compare the actual joint law of (T_j,M) to the product of the same archive marginal and uniform phase (conditional on seed when present). The same bounded readout policy on the product law has risk at least 1−C0 by definition, whereas actual risk is ≤1−c. The loss lies in [0,4], so total variation is at least (c−C0)/4, and Pinsker gives I(T_j;M)≥(c−C0)²/8 nats. Every block pays this information; independence again sums. Also ℓ sinc²(πkℓ)≤1/(πk) by sin²x≤min(x²,1), whence C0≤L/(πH). At the full standalone benchmark c=4/π², throughout L≤H there is an absolute gap; combining the two lower bounds and the construction gives
```
B = Θ(K[1+log₂(H/L)])   for L≤H,     B=0 for L≥2H.
```
For smaller fixed c the same order holds at least for L≤(πc/2)H; the C0 criterion and gap bound cover intermediate regimes without claiming a sharp positive-budget answer as the gap vanishes.

This gives a strict resource comparison at equal paid calls: with A=ceil(log₂(2H)), adaptive bisection needs **no archive** and retains every standalone benchmark, whereas even a task- and archive-conditioned fixed list of A thresholds needs Θ_c(K log H) bits for large H. The conclusion depends on legal comparison geometry. If one allowed arbitrary oscillatory binary predicates, the selected-task query sign Re exp(2πikT_j) would achieve its whole standalone one-bit benchmark with zero archive and a single paid observation; the interval lower does not apply. If measured blocks are not independent, the summation needs a correlation correction, not a free assumption. Actual noisy comparisons, threshold-set restrictions or stored side tapes also require separate analysis.

Run `python audit.py` for exact rational posterior quantiles on a disconnected support, all 455 small threshold partitions, exact modal-bin union mass, and finite residual-grid utilities. There was no physical sampling, I/Q inspection, host/model execution, or outside action.

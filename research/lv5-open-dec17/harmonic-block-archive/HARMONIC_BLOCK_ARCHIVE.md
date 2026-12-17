# Product-scale memory for separated blocks of late harmonics

Let T be uniform on the unit circle in turns. A single archive M, of at most 2^B labels and written before the task, is used to answer a late harmonic index k. Utility is J_k=E|E[exp(2πikT)|M]|², the normalized improvement for squared complex prediction. The late task is selected independently of the phase and not leaked to the encoder. For one known k the one-bit optimum is 4/π² (R82), so ask for J_k≥c=τ·4/π² for every k in the menu, for fixed 0<τ≤1. These are unconditional per-task utilities, not weak physical SNR or a claim about observing an unknown phase from raw noise. If an independent seed R is shared with the reader, use conditional means with (M,R); the proof charges the per-seed archive alphabet, not any correlated side information about T.

## Result for arbitrary separated integer block starts

For integer d_1<⋯<d_K take menu
```
S = union_j d_j {1,2,…,H}.
```
There is C_τ such that if d_(j+1)/d_j≥C_τ H for all j, the minimum number of bits is Θ_τ(K log₂(H+1)). No divisibility of successive d's is needed. It also admits an explicit total-correlation criterion for arbitrary starts or unequal block lengths, below. This is a theorem for multiplicative blocks and this sufficient gap, not a sharp characterization of all integer menus.

The upper bound is deterministic: store the 2H-sector cell of {d_j T} for each block j. For every 1≤l≤H that component alone supplies J_(l d_j)=sinc²(πl/(2H))≥4/π² (R82); conditioning on the whole archive cannot reduce it. The bit cost is at most K ceil(log₂(2H)); no independent common seed is used.

## Each block forces local sector information

Choose P=ceil(2πH/√c) and let C_j=floor(P {d_j T}). These labels are marginally uniform on P sectors for each integer d_j. Replace each harmonic l d_j in a block by its sector-center proxy exp(2πil(C_j+1/2)/P). Pointwise complex distance from the original is at most πH/P≤√c/2. Conditional expectation contracts this error in L², so each proxy has explained squared norm at least c/4 under the same archive. This holds also conditioned/averaged with an independent common seed.

For a posterior p_m on C_j, finite Parseval on the P sectors identifies the sum of its squared Fourier coefficients as P Σ_x p_m(x)². The P chosen ensures the H tested frequencies are distinct residues. Averaging gives
```
E_m Σ_x p_m(x)² ≥ cH/(4P).
```
Its maximum atom m_max is at least its collision probability. Binary data processing for that posterior's largest atom against uniform gives KL(p_m || unif_P)≥m_max ln P−ln 2. A second, small-alphabet bound follows from any one proxy: its baseline mean is zero, so Pinsker and |proxy|=1 give KL≥(1/2)|posterior proxy mean|². Consequently in nats
```
I(C_j;M) ≥ max(c/8, (cH/(4P)) ln P − ln 2).
```
In particular there is γ_τ>0, independent of H and K, for which I(C_j;M)≥γ_τ ln P. For an explicit choice set α=c/[4(2π/√c+1)] and β=c/8. For ln P≥2ln 2/α the collision term is ≥(α/2)ln P; below it β≥(αβ/(2ln 2))ln P. Use the smaller coefficient. The same statements hold for I(C_j;M|R) with R independent.

## The total-correlation tax, and why separated blocks mostly add

The archive information satisfies
```
B ln 2 ≥ I(C_1,…,C_K; M)
        ≥ Σ_j I(C_j;M) − TC(C_1,…,C_K),
TC = Σ_j H(C_j) − H(C_1,…,C_K).
```
This uses subadditivity of conditional entropy; with an independent shared seed condition the information terms on R and keep the same source TC. In the exactly nested digit example d_(j+1)=P d_j, the sectors are independent digits and TC=0. But exact independence is not required.

For general positive integer d's, the earlier sector maps refine the input circle into at most 1+PΣ_(i<j)d_i intervals. On each such interval of input length ℓ, the fractional phase {d_jT} is uniform on its complete turns plus a remainder of relative length at most 1/(d_j ℓ). Consequently the average total variation distance of C_j conditioned on the earlier labels from uniform is at most
```
ε_j ≤ min(1−1/P, (1+P Σ_(i<j)d_i)/d_j),       ε_1=0.
```
To see the conditioning step, first condition on the actual interval; weight its TV bound by ℓ, then use convexity when forgetting which interval produced the same earlier label vector. The number of intervals, not the product of past alphabet sizes, controls the deficit. A maximal coupling of a finite distribution with the uniform law gives entropy loss at most h(ε)+ε ln(P−1) (h is binary entropy in nats); Jensen applies to the conditional TV. Since this expression is increasing up to 1−1/P,
```
TC ≤ Σ_j [h(ε_j)+ε_j ln(P−1)].
```
With ratios ≥R0≥2 the previous d's sum to at most 2d_(j−1), so ε_j≤3P/R0. Choose ε_* depending only on τ so that ε_*≤γ_τ/4 and h(ε_*)≤(γ_τ/4)ln 2. For R0≥3P/ε_* the tax is at most (γ_τ/2)K ln P. Therefore B ln 2≥(γ_τ/2)K ln P as claimed. No independent base digit construction or assumption is needed for nondivisible starts.

These steps give a computable surrogate even without the separation condition: form the finite sector boundary refinement, compute its joint label distribution by interval lengths, and subtract its exact total correlation from Σγ_τ ln P. For unequal H_j use P_j chosen by the same formula with H_j. The marginal argument is blockwise, and the previous-boundary term becomes (1+Σ_(i<j)P_i d_i)/d_j with alphabet P_j in its entropy loss; in particular a factor τ-dependent beyond that boundary-count scale per later start yields Θ_τ(Σ log₂(H_j+1)) bits. Repeated or overlapping blocks need not add useful demands: their local digits may be strongly correlated, precisely where the tax is important. This is a lower certificate, not a claim that total correlation alone solves the exact optimum for arbitrary menus.

## Why menu cardinality and largest divisible chain do not suffice

Pick a prime q>H large enough for the proved separation, and d_j=q^(j−1). Each menu element has a unique form l q^(j−1), 1≤l≤H. Since l is coprime to q, divisibility of two elements is equivalent to componentwise j≤j' and l|l'. In any strictly increasing divisibility chain, j can increase at most K−1 times and l can strictly increase by a factor at least two at most floor(log₂ H) times. Each strict step needs at least one increase. The largest chain length is therefore exactly K+floor(log₂ H): attain it by taking the powers of two in the first block, then keeping the last multiplier fixed while raising the block index. The menu size is KH. A heuristic based only on the **maximum** of log₂|S| and largest divisibility-chain size predicts O(K+log H); the proved requirement is Ω_τ(K log(H+1)). With K=ceil(log₂ H) these orders differ unboundedly. Divisible chains and dense menus are valid constraints (R82), but using only the worse of the two misses accumulation across weakly dependent blocks.

Run `python audit.py` for exact rational boundary-refinement distributions and TV bounds (including independent divisible and nondivisible examples), numeric entropy-envelope checks, and longest-chain enumeration. The Fourier argument is elementary finite Parseval, entropy coupling and interval length, not an imported lacunary theorem. The arithmetic conditions are a declared model of menu organization, not a physical acquisition or native model claim. No physical I/Q, host, device, training, or outbound action occurred.

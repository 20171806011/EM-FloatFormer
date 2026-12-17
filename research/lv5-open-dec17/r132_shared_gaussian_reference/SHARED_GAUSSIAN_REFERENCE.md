# R132｜共同漂移：单点误差能摊薄，相干参考却不能
## Contract and matched control
For each independent root draw X~N(0,a I_d), additive N~N(0,σ² I_d),
and a scalar physical-model nuisance Z~N(0,b), independent (a,b>0).
A one-pass early input is Y=X+Z·1+N. After the common m-root seal, a named
late task chooses an address q for the batch or requests the **signed coherent
unit-mean** T=1ᵀX/sqrt(d); the choice cannot depend on the unobserved realized
batch, but it need not be known at all when encoding. Buy s paid matched
calibration tickets Z+W_l per root with independent W_l~N(0,γ²), γ²>0.
They are useful to any requested bank because they measure the same scalar
nuisance, not because their raw payload is accessible for free. Pay d early
observations and s pilot tickets per root. Exact task quality is stated as
expected squared error per independent root, not simultaneous small error for
every realized root, zero-error, phase recovery or a bound on sign mistakes.

Independent negative control: replace shared Z by iid Z_j per bank and buy the
s tickets of the queried q only, with identical per-bank joint marginal law
of (X_j,Y_j,Z_j+W_1,…,Z_j+W_s). Any diagnosis using only one bank loses this
distinction. This does not match cross-bank pilot kernels or claim physical
clock reset. Data across roots and probe noise across tickets are independent
in both models. In the shared model, different task decoders would receive
the same allowed side information for a given root and ticket tape. This
common-side premise is essential; the proof does not allow arbitrary combinations
of different observations at the price of one.

## Arbitrary joint archive converse and exact construction
Let b_s=(b^−1+s/γ²)^−1, v=a+σ², P=11ᵀ/d, Q=I−P. The sufficient
anchor summary is μ=E[Z|tickets]. Then CondCov(Y|μ)=vQ+(v+d b_s)P.
The conditional mean L=E[X|Y,μ]=a·CondCov(Y|μ)^−1(Y−μ1) is Gaussian
independent of μ with covariance λ⊥ Q+λ∥ P, where
    λ⊥=a²/v,    λ∥=a²/(v+d b_s).
The residual X−L is independent of all inputs and pilots; every decoder's
squared error decomposes into this residual and estimation loss on L.
A conceptual genie supplying μ to the encoder can only help. For each root,
decompose along 1/sqrt(d) and any orthonormal contrast basis; conditioned
on μ (and independent public random coins if supplied), the L coordinates
are independent Gaussian, with variances λ∥ and λ⊥. Gaussian conditional
maximum entropy bounds the required rate for squared errors e_i by
Σ_i (1/2) log₂(λ_i/e_i) when all e_i≤λ_i. To see this with an arbitrary
joint archive, use m·R≥I(L_all; M|μ_all) and decompose entropy into every
mode/root then Jensen; replacing answers by posterior means can always
make e_i≤λ_i. Converse may combine per-task posterior means because they
all condition on the same M and same μ, so the optimal named unit-mean answer
is exactly the unit-mean of the individual posterior means, without imposing a
suboptimal shared inference rule. Maximizing entropy only bounds the ideal
side-aided encoder, not assuming it is freely available.

Achievability does not actually need μ at the encoder. Use orthogonal
preprocessing on each early Y. The d−1 contrast modes have no offset or
late side information; encode them with ordinary Gaussian quadratic codes.
The common mode has side μ but can be coded with scalar Gaussian Wyner–Ziv
at the conditional no-loss rate. Reconstruct sign-preserving posterior
means and map back. Choose deterministic independent mode codecs and equal
contrast distortion. Their errors are independent by independent mode inputs
and separate code maps; conditional decoder posterior means are centered in
expectation, so cross terms vanish. Equal contrast variance makes the point
diagonal constant under Q; approximate symmetric achievability within any
slack requires no shared random permutation. Use a fixed finite block at
positive slack and finite ADC/output precision by the finite-grid approximation
in R131. A real contrast transform may need all d early bank values for the
current root, plus buffering and rounding: retain d·l q_y sampled bits for
l roots as a conservative buffer, then append bounded-length mode sublabels and
discard raw samples. No free rewind. A point decoder may need **all** stored
mode sublabels for that block (up to its full archive), one common decoder-only
pilot summary, and O(d·l) output-coordinate work after mode reconstruction.
A named mean decoder needs only the common sublabel and pilots. This is not a
frontier with a simultaneous strict per-point sublabel-read cap; installed
finite WZ tables, arithmetic precision, headers and working registers are not
declared negligible resources.

## Point risk, calibration plateau and its asymptotic cost
At archive rate R bits/root let θ satisfy
    R = ((d−1)/2) [log₂(λ⊥/θ)]_+ + (1/2)[log₂(λ∥/θ)]_+ .
For R>0 this is reverse water filling; at R=0 set θ=λ⊥. Exact worst point
MSE equals
    a − ((d−1)(λ⊥−θ)_+ +(λ∥−θ)_+)/d .
One simple lower is average ≤ worst; achievability makes every point achieve
the average, as above. This is not a finite-block error tail claim.

With d>1, if λ∥≤θ₀=λ⊥·2^(−2R/(d−1)), all bits go to contrasts and
increasing calibration precision while λ∥ stays below θ₀ has **exactly
zero value for the optimal point risk**. Once λ∥ goes above θ₀, the common mode
gets bits and point risk strictly decreases as λ∥ increases (one may reuse
the prior allocation; a positive common allocation makes the improvement
strict). At the boundary the common allocation is zero, but any true
increase brings positive optimum allocation by the strict marginal comparison.

Even with no pilots, point risk differs from the zero-offset ideal by at most
λ⊥/d at every R. Ideal is a−λ⊥(1−2^(−2R/d)), a lower bound since no mode
has larger estimate variance. Coding only the d−1 contrasts gives
a−(d−1)λ⊥(1−2^(−2R/(d−1)))/d, at most λ⊥/d worse by monotonicity of
the per-mode rate gain. In the independent control with s=0, risk exceeds
ideal by exactly
    [λ⊥−a²/(v+b)](1−2^(−2R/d)).
For fixed positive R/d and b this gap stays positive as d grows, whereas
the shared point gap tends to zero although the one-bank calibration
marginal is the same. Access to cross-bank early measurements and legality
of the contrast transform are the structural differences.

## Add the coherent task: exact two-risk frontier
For a joint per-address target Dpoint and named unit-mean target Dmean,
define D0=a−[(d−1)λ⊥+λ∥]/d and Dm0=a−λ∥. Let e⊥,e∥ denote remaining
estimation errors after the posterior residuals. Exact minimum total rate:
    min (d−1)/2 log₂(λ⊥/e⊥) + 1/2 log₂(λ∥/e∥)
    subject to
      (d−1)e⊥+e∥ ≤ d(Dpoint−D0),   e∥ ≤ Dmean−Dm0,
      0 < e⊥≤λ⊥,   0 < e∥≤λ∥.
If floor constraints leave no positive feasible pair, no finite rate suffices.
Equal contrast errors are optimal by Jensen for any given contrast sum;
the optimizer is water filling with a cap min(λ∥,Dmean−Dm0) in the
common mode and cap λ⊥ elsewhere. If the sum binds choose θ with e_i=min(θ,cap_i);
if slack, saturate both caps. This follows by optimizing the sum of logarithms
under a sum constraint, derivative 1/e_i, and reusing the mode codecs.
It is an exact joint task rather than merely an extra prior; a signed mean
cannot borrow what was purposely discarded to optimize the other metric.

For fixed Dmean<a with τ=a²/(a−Dmean)−v>0, finite-rate feasibility
already requires d·b_s<τ, i.e. s>γ²(d/τ−1/b). If τ≤0 no finite number of
pilots allows that risk at finite rate. Thus coherent risk needs Ω(d) pilot
calls per root to obtain a fixed nontrivial absolute error (and Θ(d)
suffices with margin and a finite common-mode code). Point loss alone can
amortize the same missing mode with zero pilot calls. The unit norm is important:
estimating the unnormalized arithmetic mean (1/d)∑ X_i would have variance a/d
and can trivially look accurate without any information. A true sign-only
loss, waveform phase/timing, law mismatch, and privacy of raw acquisition
would require distinct proofs.

Prior ingredients: [Wyner–Ziv 1976](https://doi.org/10.1109/TIT.1976.1055508),
[Wyner's continuous extension 1978](https://doi.org/10.1016/S0019-9958(78)90034-7),
[Dobrushin–Tsybakov remote coding](https://doi.org/10.1109/TIT.1962.1057738).
The packet predicts different calibration needs under one-slot matched laws; it
does not claim a new general Gaussian vector coding theorem or actual I/Q.

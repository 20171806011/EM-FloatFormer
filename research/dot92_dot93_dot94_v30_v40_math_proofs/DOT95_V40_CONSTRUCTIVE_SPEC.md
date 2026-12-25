# #95: Qwen3.5-4B-EM v4.0 — Constructive Mathematical Results and Exactness Boundaries

## Executive verdict and scope

All four independent specialist workers were successfully launched using requested configuration gpt-6.2-astra / ultra. This confirms the launch configuration, not independently exposed actual runtime telemetry. They completed proofs and small generic mathematical fixtures; the root separately checked key constants. No GPU, hardware, real data, Qwen inference, training, git access, repository change, or deployment. Reported v3.0 scores are input claims, not newly verified results. Results here concern generic numerical linear algebra, measurement uncertainty, identifiability and conformal statistics; no operational emitter-separation implementation, instrument de-mirroring workflow, protocol-specific feature mapping, or field-performance claim is supplied.

| Construction | Constructive mathematical result | Scope/limitation |
|---|---|---|
| C1 | Exact affine block solve, unconditional conditioning upper bound, binary32 rounding analysis | Fixed dimensions/chunk, keys/gates available before solve; bitwise FP32 agreement not implied |
| C2 | Scale-invariant abstract spectral ratio, moment perturbation bounds, conditional instrument identifiability | Finite-window LTI invariance false; no universal hardware-independent labels |
| C3 | Sharp two-column deterministic inverse-problem bound, explicit population ambiguity witnesses | Unknown mixtures not equivalent to known designs; no universal actionable separator or SIR guarantee |
| C4 | Exact independent-parent rank coverage, hierarchy and cross-validation qualifications, slot geometry | Known-population coverage ≠ arbitrary OOD rejection; 32 slots not proved optimal |

## C1. Block algebra for contractive rank-one recurrences

### C1.1 Exact chunk update

Start with h/τ=x>0, a=exp(−x), q=a exp(iωh), b_j=exp(−(1+η_j)x), p_j=1−exp(−η_j x), g_j=η_j(1−b_j)/(1+η_j). State S_j∈C^(dv×dk); ||k_j||=1, v_j∈C^dv and 0≤η_j≤ηbar. Then b_j−a=−ap_j and
S_j=q S_(j−1)+d_j k_j†, d_j=g_j v_j−q p_j S_(j−1)k_j.
Unrolling from S0 yields S_j=q^j S0+Σ_(i≤j)q^(j−i)d_i k_i†. Substitute j−1 into d_j and collect columns:
K=[k1,…,kB] (dk×B), V=[v1,…,vB] (dv×B), D=[d1,…,dB] (dv×B);
C_j=g_j v_j−p_j q^j S0 k_j,
U_ij=δij+1_(i<j) p_j q^(j−i) k_i†k_j.
Then DU=C exactly, U unit upper triangular; terminal state
S_B=q^B S0+D diag(q^(B−1),…,1) K†.
No negative powers or dense matrix inverse. The proof above is a finite algebraic identity for arbitrary time-varying keys and gates that are already available for the chunk. If keys/gates depend on unknown same-layer state, precomputing U is invalid. Process dependent layers in order.

Abstract matrix algorithm: calculate upper-triangular lag-weighted Gram K†K; form C from S0K and V; solve ordinary-transposed U^T D^T=C^T by lower-triangular solve (transpose, not conjugate transpose); contract terminal matrix expression. Prefix states follow from the same exact unroll. Persistent terminal memory O(dv dk); per-chunk workspace O(dv dk+B(dv+dk)+B²) and arithmetic O(B dv dk+B²(dk+dv)); retaining all prefixes has additional output cost. For fixed B=64/256 and fixed state dimensions, linear total work in N and constant workspace in N, not simultaneous independent execution of chunks or measured speedup. Abstract output shape S_B=[dv,dk], independent batches/poles may add leading dimensions.

### C1.2 Strong condition bound

Define p*=1−exp(−ηbar x), θ=p*Σ_(s=1)^(B−1)a^s. The absolute row and column sums of U−I are ≤θ. The same bound holds for U^(-1)−I: indeed fix C with only column i nonzero v of norm one. Define T_j=q T_(j−1)+d_j k_j†, T0=0 and d_j=C_j−q p_j T_(j−1)k_j. This is exactly DU=C. At insertion T_i=vk_i†, each future step has T_j=q T_(j−1)(I−p_j k_j k_j†), whose contraction factor in Frobenius norm ≤a, irrespective of key orientations. Hence ||d_j||≤p_j a^(j−i) for i<j, and d_j=v(U^(-1))_ij. Inverse is unit upper triangular. Therefore
κ₂(U)≤||U||₂||U^(-1)||₂≤(1+θ)²,
θ=p* a(1−a^(B−1))/(1−a).
No assumption θ<1 is needed, unlike a crude Neumann-series bound. Exact condition depends on Gram: orthogonal keys U=I. An upper bound exceeding a tolerance is not proof of poor condition.

### C1.3 Numerical exactness is not mathematical exactness

Stable scalar expressions 1−a=−expm1(−x), 1−b=−expm1(−(1+η)x), p=−expm1(−ηx), b−a=−ap. η=0 gives p=g=0 without division by η. Inputs must be finite; nonzero keys normalized or explicitly predefined on zero input. Geometric sum can be evaluated using expm1; chunk-local wider-precision powers are an optional numerical choice, not a guarantee of identical association/roundoff.

The preceding binary32 number below 1 is 1−2^(-24). Round-to-nearest ties-to-even with correctly rounded exp gives fl32(exp(−x))=1 iff x≤−log(1−2^(-25)), x≥0. This is approximately 2^(-25), NOT 2^(-24); τ/h threshold ~3.36e7. The requested 10²–10⁵ is within representable scalar decay, but not an unconditional safe end-to-end range. Normalizing rounded cosine/sine does not make their represented magnitude identically one. A deficit computed by expm1 may still be too small to change a rounded state. Need actual kernel bound, magnitudes, phase errors, dimensions and tolerated accumulated error.

Exact norm: ||S_j||≤a||S_(j−1)||+g_j||v_j|| since right rank-one factor is contractive. g_j≤ηbar(1−a), from 1−a^(1+η)≤(1+η)(1−a). Thus R=max(||S0||,ηbar sup||v||). If implemented one-step forward perturbation ≤e_A||S||+e_B, q_bound=a+e_A<1 and finite intermediate headroom imply Rhat≤max(||S0||,(gmax V+e_B)/(1−a−e_A)). This bound requires a certified operation error, not only a well-represented q.

### C1.4 Invariance and information limit

For homogeneous state family scaling by c exp(iφ), complex Gram u u†/||u||² and energy ratios across a fixed state bank are invariant when denominator nonzero. All-zero input/energy must be explicitly undefined, not a fixed absolute epsilon. Fixed finite summaries may include predetermined aggregates and fixed memory; they cannot recover arbitrary history or certify physical cadence in absent clock or absent multiple observations. Finite s-bit state cannot answer all arbitrary delayed bit queries on s+1-bit history by pigeonhole. This mathematical result is not a design of a field protocol discriminator.

### C1.5 Actual fixture

Worker ran hosted JS synthetic matrix test, dv=dk=8, B=32,N=512, S0=0,x=.008, phase increment .137, η_n=.2+.6(n mod13)/12. Inputs from uint32 LCG seed95, s=(1664525s+1013904223) mod 2^32, u=2s/2^32−1; eight complex keys normalized in double, then eight complex values per sample. Dot products and output sums in natural order; q powers by repeated chunk-local products. FP32 emulation fround on every real arithmetic operation, coefficients generated in double/cast, no fused multiply-add.

| Test | Result |
|---|---:|
| double block vs sequential, all16 endpoints max complex-entry error |2.70972e−17|
| binary32 emulated block vs sequential |1.86497e−8|
| sequential FP32 vs double final |4.32267e−8|
| block FP32 vs double final |3.40464e−8|
| positive one-step norm-bound excess double / FP32 |8.67e−19 / 0|
| conditioning bound |1.3793358437|

Actual recurrence equivalence up to arithmetic, not bitwise precision guarantee or million-sample model/physical test.

## C2. Measurement-scale invariance and uncertainty certificates

### C2.1 Conditional ratio theorem

For abstract weighted complex coefficient vectors U,V formed from predetermined finite observations, weights nonnegative summing to one, A=Σ λ U_l bar V_l and P_U=Σλ|U_l|², P_V analogously. |A|/sqrt(P_U P_V)≤1 by Cauchy–Schwarz. If data multiply by c exp(iφ), all powers and A multiply by c², so relative denominator floors that themselves scale by c² preserve global gain invariance. Zero denominators remain undefined. A fixed absolute floor breaks it. In a family of coefficient bins, a global median power floor scales under global gain but not arbitrary frequency-selective multiplication. An observed threshold mask need not equal true analog support: finite observation can have distinct signal/noise explanations. An independent interval for relevant power and noise can support a conditional threshold inequality, not an exact unknown passband guarantee. Symmetric conjugation of abstract coefficient indices gives even/odd combinations but not injectivity or guaranteed label discrimination. No universal finite vector distinguishes worlds with identical law.

### C2.2 Bias/variance and LTI counterexample

For deterministic analysis vectors u_lj, centered input covariance C, E A_jk=Σ_l λ_l u_lj† C u_lk. Bias is difference from chosen population estimand. For U_l,V_l the complex variance is
Σ_lm λ_l λ_m [ E(U_l bar U_m) E(bar V_l V_m)
+E(U_l V_m) E(bar V_l bar U_m)
+cum(U_l,bar V_l,bar U_m,V_m) ].
This follows expanding fourth moments and canceling mean product. Independent proper Gaussian equally weighted segment pairs of consistent powers yield P_U P_V/L. Fully correlated replicate pairs give no factor L. Therefore no exact tradeoff solely from segment length/count; window kernel, process covariance, fourth cumulant and between-record correlations matter. Numerator unbiasedness does not ensure nonlinear ratio unbiased.

At population level multiplicative nonzero H transforms S_jk→H_j bar H_k S_jk, P_j→|H_j|²P_j; noiseless unfloored normalized magnitude invariant. For nonzero cycle independent stationary noise contributes no population numerator, but use of total power gives multiplicative attenuation Π_(i=j,k)(1+1/SNR_i)^(-1/2). If both SNR_i≥Γ>0, reduction ≤|G_0|/(1+Γ); this is a population bound, not finite-record reliability. In finite vectors, if new coefficients H_j U+E_j and ||E_j||≤e_j|H_j| ||U|| (e_j<1) and equivalently for V, change of unfloored magnitude ≤min(1,2e_j+2e_k), from normalized-vector displacement ≤2||perturbation||/||original|| and inner-product triangle inequality. Window/filter noncommutation, boundary error and noise must enter E. Nonzero filter response alone does not bound such errors.

Actual synthetic counterexample: 13 periodic 32-point abstract blocks under a fixed seven-tap complex circular linear filter. Unfloored rectangular complete-block coefficient ratio .9292816907185196→.9292816907185204; multiplying original samples by 1.3+2i gives .9292816907185198. Applying periodic Hann after filtering to the transformed and reference blocks instead gives .6490409022301029→.33936646370491363. Nonzero response and no additive noise, yet finite-window exact invariance fails. This tests an abstract diagonalization and its failure, not a calibrated receiver. Reference Gardner: https://doi.org/10.1016/0165-1684(86)90092-7 .

### C2.3 Intrinsic versus instrumental impropriety

For z=v+t bar v, |t|<1, and centered proper v, P=E|v|²>0,
E|z|²=(1+|t|²)P, E z²=2tP.
The proper source calibration law gives relative pseudo-power 2t/(1+|t|²), injective on disk |t|<1; its radial expression strictly increases. Known additive noise power is required to isolate original signal power; unknown noise creates extra ambiguities. A frequency mirror correlation may indicate impropriety but not its origin. Real-envelope symmetry can be centered at zero rather than displaced. Perfectly real, nonzero noiseless data have circularity magnitude1, incompatible with the proper-source |t|≤.15 model, whose bound is .3/1.0225≈.2934; this excludes a model, not proof of another cause.

For every observed z and every candidate |t'|<1 real-linear mapping v'→v'+t'bar v' is invertible (real determinant 1−|t'|²). Thus infinitely many compatible source/instrument worlds induce identical samples. Without independent restrictions, correction cannot be certified. Return source/instrument ambiguity rather than treating all impropriety as distortion. No operational correction or feature-class mapping is established.

### C2.4 Deterministic finite-record uncertainty

Observed unique-level spacings do not certify ADC step: observations 0 and 2 are compatible with step2 or 2/m, positive integer m. Floating-point reencoding restores no lost information. Saturation permits arbitrarily different original amplitudes absent range/tail assumption. Known round-to-nearest step Δ per real component and no overload imply ε=Δ/√2 complex error. If Q=max observed |sample|, define b_p=T_p[(Q+ε)^p−Q^p], T_p=Σ_(j=1)^p Stirling2(p,j)(j−1)!. This bounds perturbation of plug-in cumulant of that same empirical record. Proof: expand cumulant into partitions; products of block moments correspond to independent replicas of empirical draws, telescope p factors, sum absolute coefficients. T2=2,T4=26,T6=1082. No assumption of independent quantization errors needed. Does not bound sampling error relative to population.

For normalized abstract statistic A/P^(p/2) with measured Ahat,Phat, errors bounded by b_p,b2 respectively, m=Phat−b2>0, triangle inequality and derivative bound of t^(-p/2) imply
B_p=b_p/m^(p/2)+|Ahat|(p/2)b2/m^(p/2+1).
An absolute tolerance can use this deterministic bound as a certificate; if assumptions fail, m≤0, clipping unbounded, or B_p exceeds tolerance, it is not certified. This is a quantization-only statement; it says nothing about hardware calibration, population uncertainty, noise or label correctness. No practical gate for protocol inference is claimed.

Actual worker check: empirical uniform eight phases on radius .5; ideal Δ=1/128 and no overload, Q=.5, Phat=.2485961914, B4=1.39710, B6=86.66251; actual normalized magnitude changes 3.189e−5 and 1.913e−4. Identical input fround, conservative input-roundoff bound sqrt2·2^(-24) for components |Re|,|Im|≤1: B4=1.88818e−5, B6=.00110256, actual changes <2e−16. At tolerance .1 first case uncertified, latter quantization-only bound certified. Illustrates conservatism, not proof low-bit estimates are inherently inaccurate.

## C3. Inverse-problem identifiability and conditional feature contracts

### C3.1 Sharp known two-column result

Abstract observation y=Dc+e, known D=[d1,d2] unit columns, ||e||≤δ, μ=|d1†d2|. Gram eigenvalues 1±μ. Unique noiseless coefficients for all c iff μ<1. Least-squares error ≤δ/sqrt(1−μ), condition κ₂(D)=sqrt((1+μ)/(1−μ)). Minimax sharp for unbounded c: at y=0 choose c±=±δ v_min/σ_min and e±=−Dc±; both admissible, separation2δ/σ_min. Thus no estimator can guarantee smaller worst-case radius. At μ=1 null direction gives nonuniqueness even at zero noise. Zero-norm columns cannot be assigned normalized μ=0 by denominator flooring.

QR/SVD for an abstract known design avoids squaring its condition number with normal equations. Full-rank fit smooth in its neighborhood, not uniformly stable through rank loss. If D=Dhat+E, ||E||≤ζ, ||c||≤R, effective uncertainty in fitting Dhat≤δ+ζR, true σ_min≥σ_min(Dhat)−ζ by variational characterization. Fitted mask similarities are not σ_min certificates for unknown physical mixing. Residual zero does not imply correct coefficients or unique model.

### C3.2 Exact refutations

**Nonnegative factorization ambiguity.** Let W=[[1,1],[1,2]], H=[[2,1],[1,1]], A=[[1,1/4],[0,1]]. Both (W,H), (WA,A^(-1)H) are strictly positive, product [[3,2],[4,3]], not mere permutations/rescalings. Both residuals zero. For complex sums, |z1+z2|² has cross term 2Re(z1 bar z2), so additive power factorization is not exact realized complex decomposition (z1=1,z2=−1).

**Different signatures can coexist with ambiguity.** For two independent proper Gaussian vectors with respective covariance D1+pI, D2+(1−p)I, D1,D2 fixed positive diagonal matrices with distinct varying patterns, sum covariance D1+D2+I is independent of p∈(0,1). Even distinct signature frequencies cannot determine shared contribution p. Two different p values can have exactly equal laws not related by permutation. Conversely known linearly independent templates can be distinguishable noiselessly with no distinct cycles. A cycle-frequency separation condition alone neither necessary nor sufficient for recovery.

**Equal-law ambiguity witness.** U∼CN(0,pI), V∼CN(0,(1−p)I) independent; Y=U+V∼CN(0,I) for every p and also admits one-source law. Even given p, U−pY uncorrelated with Y and jointly Gaussian, conditional covariance p(1−p)I. Exact realized components cannot generally be recovered. Full-rank Gaussian alternatives have positive densities, so no nontrivial finite-sample event can prove exact Gaussian law equality. Low-order population moment collision from #94 also invalidates Gaussianity certification by those moments alone.

### C3.3 Mathematical reporting contract

Let A(y) contain every admissible model consistent with observation envelope, including one-component and nuisance alternatives, and T(m) the declared target. A conditional feature-pair point report with tolerance t is warranted only if A nonempty, all survivors require two components, and all target tuples modulo permutation lie within a radius-t ball around reported tuple. A small diameter does not generally imply a radius-half-diameter enclosing ball in higher dimensions. A population collision certificate must name model, observable and target and exhibit two compatible worlds with differing target and equal law/statistics. Finite-sample evidence gaps, poor conditioning or multiple compatible models are unresolved, not proof of law equality. No model survivors means model mismatch, not a second source. Known two-column inverse cost O(N) with fixed design does not include unknown design search or certifying arbitrary model sets. No general O(N log N) waveform-separation guarantee, no field SIR estimate, and no asserted >10dB gain. Fixed output schema can represent resolved/unresolved/mismatch and separate feature vs realization claims, with normalized diagnostics only where defined. At zero observation residual ratio undefined; absolute tolerance must scale for gain invariance.

Actual worker synthetic binary64 check d1=(1,0),d2=(.6,.8),c=(1,−.75), noiseless y=(.55,−.6000000000000001), recovered (1,−.7500000000000001). σ_min=.6324555320336759, κ=2. Perturbation norm .001 along least left singular direction gives coefficient error .001581138830084323 vs theoretical .001581138830084190, yet fitted residual1.11e−16. Both NMF products equal exactly. Two distinct-pattern covariance partitions tested 64 indices max difference8.89e−16; simple conditional variance .16/.24 for p=.2/.4 despite identical observation law. These are purely mathematical toy checks.

## C4. Independent-parent conformal statistics and attention geometry

### C4.1 Exact split Mondrian rank and hierarchical claims

Every independent parent counts once. Shared acquisition session, original observation or augmentation must not cross design/training, calibration, test. Freeze scoring, parent aggregation and selection/empty rule before calibration. Exchangeability concerns complete parents including sizes, not arbitrary windows. Let f=F(c) be family of leaf c. At applicable group g with m calibration scores using true labels:
p_g(X,u)=(1+#{S_i≥S(X,u)})/(m+1), include u iff p_g>α.
Conditional on independent design, true group and m, exchangeability makes descending test rank uniform among m+1 in absence of ties; weak comparison conservative. Failure ≤floor((m+1)α)/(m+1)≤α, over calibration and new parent. No promise for every realized calibration sample. See Vovk https://proceedings.mlr.press/v25/vovk12.html .

Accepted family set F*. If true known family obeys assumptions, P(F* empty)≤P(true family rejected)≤α1. Empty means no accepted family, not proof of novelty. Multiple accepted groups cannot be silently narrowed to one while retaining coverage. Leaf exclusion requires m≥ceil(1/α2)−1; at .05 first possibility m19, 2–10 valid but uninformative for exclusion, m0 p=1. Keep unresolved candidates, no calibrated top-k precision without separate theorem. Joint path coverage overall ≥1−α1−α2 by union bound testing true leaf before pruning. .05 each gives bound .90; .025 each gives .95 with m≥39 per unit for exclusion; three shares .05/3 require m≥59. Family-average coverage does not imply each rare-leaf conditional coverage: all 1%-prevalence leaf may be rejected while family covers99%. Pooling yields pooled population guarantee. Six–eight groups with19 each requires114–152 calibration parents (not total files), with39 requires234–312 before any held-out training/test. Hence actual counts matter. Balancing by leaf may change family composition and violate exchangeability.

Sorted calibration score vector length m per group; preparation O(Σ m log(m+1)); rank lookup O(log(m+1)) per candidate excluding score calculation; exact integer numerator 1+m−number strictly below query. Generic set-valued statistical output and provenance can remain authoritative outside a neural text model.

Ticket counts known retention5/18=27.78%, rejected13/18=72.22%; unknown rejection15/19=78.95%, accepted4/19=21.05%. They describe possible correlated units, not 37 independent parents, and are compatible with an over-rejecting rule; not evidence specific training or distribution caused the issue. No promise changing calibration maintains unknown rejection. For any acceptance event B, novel law Q=P implies Q(B)=P(B); |Q(B)−P(B)|≤TV(P,Q). Thus arbitrary unknown false acceptance cannot be controlled together with high known retention. Needs separately specified exchangeable negative population. Not an OOD guarantee from ID rank alone.

### C4.2 Small data: exact and approximate guarantees distinguished

Hold final test untouched, cross-validate choices within design only, calibrate after freeze. Pooled out-of-fold scores evaluated against final-refit test score are not automatically exchangeable. Simple predetermined multi-split intersection of individually valid prediction sets at α/K has overall ≥1−α by union bound; inefficient for tiny groups. Use actual algorithm and assumptions if employing CV+ or jackknife+. For classification Romano/Sesia/Candès Algorithm2 Theorem2 with exchangeable examples, randomized comparison/scoring, symmetric training, equal folds K divides n, states marginal
coverage≥1−2α−min{2(1−1/K)/(n/K+1),(1−K/n)/(K+1)}.
For K=n correction zero, not universal exact1−α or leaf-conditional result. Fold comparisons use same fold-specific model for calibration example and candidate test label. n100,K5 correction .07619047619. Source https://arxiv.org/pdf/2006.02544#page=5 ; regression analogue Barber et al. https://arxiv.org/pdf/1905.02928#page=9 . Do not transfer guarantees to adaptive label-dependent grouping unchanged.

### C4.3 Attention geometry, capacity, and margin arithmetic

For M visible physical slots, L visible text slots, a target post-scaling logit exceeds each competitor by at least D; target softmax mass≥[1+(M+L−1)e^(−D)]^(-1), equality all competitors same. Therefore D_min=log[(M+L−1)(1−ε)/ε]. At ε=.05, L=256:

| M | D_min | Δ from29 |
|20|8.56121008|−.03220314|
|29|8.59341322|0|
|32|8.60392119|+.01050798|
|36|8.61776225|+.02434903|
|40|8.63141434|+.03800112|
|48|8.65817178|+.06475857|

Absolute required gap ~8.60, even if marginal increase small. These are mathematical logits, no actual model measurement. Head width specified as256, hidden width2560 in ticket. Nominal head shape [M,256], payload [batch,M,2560], no guarantee of effective rank. For unit anchors accessible subspace rank r, Gram trace M, rank≤r ⇒ trace G²≥M²/r ⇒ max absolute squared inner product≥(M−r)/(r(M−1)) when M>r. Thus no ambient obstruction for these M<256, but for r=16,M=32 minimum absolute correlation at least.17960530. Not bound on positive competing score.

In a generic prescribed subspace, if Q orthonormal basis of protected legacy span, projected trial columns Y=(I−QQ†)Z may admit orthonormal additions when rank≥number needed. Thin QR gives orthogonality to legacy span and between additions; legacy keys unchanged, not necessarily mutually orthogonal. Frozen query alignment, value/output maps, post-position geometry and cross-head representability must hold separately. Hence no universal M=32 optimum or guaranteed frozen-model injection. Fixed summary budget is a testable hypothesis, unbounded physical tokens would grow KV. Missing slots must not affect text-only path (original entry point before cache, mask, positional, RNG, tensor layout changes; byte equality requires actual deterministic same-configuration regression).

Actual worker JS verified all six margins by substitution mass .9500000000000001. Exhaustive one-parent rank checks for m=2,5,10,19,39,59,100 at .05 yielded 0/3,0/6,0/11,1/20,2/40,3/60,5/101 exclusions. Repeating 32 windows per calibration parent at m5 creates pseudo-p=1/161 at most extreme rank, false exclusions1/6 versus true0/6. No real-capture or model empirical improvement was measured.

## Root independent verification and integration

Root separately ran JS:
- x=.008, ηbar=.8, B32: θ=.17445129472284543, (1+θ)²=1.3793358436761678, agreeing with C1;
- Math.fround(exp(−2^(-25)))=1 and exp(−2^(-24))=0.9999999403953552, correcting quoted breakpoint;
- C4 six margins recomputed [8.561210076833012,8.593413217327646,8.60392119492606,8.617762246337932,8.63141433550626,8.65817178467581];
- CV+ correction .0761904761904762; Welch absolute .1796053020267749; raw fractions 5/18=.2777777777777778 and15/19=.7894736842105263.

Compatibility: C1 exact state transition is conditional on fixed available chunk inputs; C2 abstract invariants do not undo arbitrary nuisance effects and may be uncertified; C3 target ambiguity cannot be repaired by an extra slot; C4 calibrates on independent parents with the applicable population only and cannot confer universal correctness on uncertain inputs. Guard against treating mathematical zero, undefined input, invalid measurement, unresolved parameter and missing data as the same status. A conditional abstract solver may be tested using synthetic matrices, explicit population-collision fixtures, deterministic quantizer assumptions, exact parent rank examples and softmax geometry. No scientific gate, causal performance improvement or real-world deployment claimed. There is no unconditional v4.0 realization theorem, field SIR benchmark, universal passband mask or proven slot-budget optimum in this run.

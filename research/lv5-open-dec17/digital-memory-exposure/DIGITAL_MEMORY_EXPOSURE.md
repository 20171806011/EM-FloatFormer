# Exactly which part of a weak early complex sample is worth keeping?

A two-stage synthetic experiment uses one early endpoint U and one late endpoint V:
```
U = √a exp(iΦ) + W0,
V = √b exp(i(Φ+θ)) + W1.
```
The common scalar Φ is uniform and unobserved. W0,W1 are independent standard circular complex noises (each real component N(0,1)), independent of Φ. Parameters θ_0,θ_1 are the two relative phase hypotheses; a,b≥0 are squared-amplitude exposures in noise units. The early encoder sees U, but before V exists it must commit a digital state M with at most K=2^B values. The readout receives only M and V. No late raw replay, phase tag or physical calibration is assumed. Every stage has one paid complex observation; neither analog storage nor temporary acquisition work is part of the B persistent bits. Put s=a+b, ω=θ_1−θ_0, η=|sin(ω/2)|. The results below are for weak total exposure s approaching zero, with constants uniform in the encoder, split and angle gap.

## The exact leading memory-exposure coefficient

Let g be the zero-signal complex Gaussian law, including the given encoding kernel, and define
```
J(Q) = E_g | E_g[U | M] |².
```
Then
```
KL(P_θ0^(M,V) || P_θ1^(M,V))
  = (ab/2) η² J(Q) + O(s ab η²).
```
The condition on M here is under the **zero-signal** baseline, not a posterior with invented phase truth. The KL of full uncompressed observations corresponds to J=2. The same calculation for negative log affinity has leading coefficient one quarter of the KL coefficient, with the same order of remainder. These additive expansions remain uniform even for data-dependent weak-design choices of a fixed B-bit quantizer; they do not give relative accuracy if J is vanishingly small.

For the proof, relative to the zero-signal product carrier the full-pair likelihood is
```
exp(−s/2) I0(|√a U + √b exp(−iθ) V|),
```
where I0 is the uniform circular average of exp(r cosφ). The leading difference of two such likelihoods is the quadratic
```
q = (√(ab)/2) Re[(exp(−iθ0)−exp(−iθ1)) conjugate(U) V].
```
For fixed p≤4 the L^p norm of the remainder is O(s√(ab)η), uniformly: write F(x)=I0(√x), use F'(x)=1/4+O(x exp(x/4)); the squared inner-product arguments differ by at most 4√(ab)η|UV| and each is ≤2(a|U|²+b|V|²). Standard Gaussian exponential moments supply the uniform bounds for s small. Each likelihood minus one also has L^p norm O(s), and each likelihood is bounded below by exp(−s/2).

The compressed likelihood is its conditional expectation onto (M,V) under g, with the same floors and L^p bounds. The projected q is obtained by replacing U with E_g[U|M], as V is independent of U and the encoder under g. Its squared L² norm is abη²J, because a real projection of the complex Gaussian V has variance equal to the squared projection coefficient. Finally KL has a Taylor integral with coefficient 1/2+O(likelihood deviation) on the squared likelihood difference; the affinity deficit analog has coefficient 1/8+O(likelihood deviation), as in the reset experiment. Cauchy–Schwarz and the L^p remainder give the stated O(sabη²) bound. This argument works for stochastic encoding too, provided its randomization is independent of latent phase and measurements except through the declared encoding function.

Thus the exact optimal leading coefficient with B bits is the supremum over conditional-mean cell objectives J(Q), not the raw seal entropy alone. An independent common seed available at both ends does not increase the optimum, since one conditions on it and averages J of the resulting encoders. No shared seed is needed for the stated optima. If a common beacon is correlated with Φ or supplied by another observation, it is not such a seed and must be separately charged. Private encoder coins cannot improve the leading optimum either: reveal them for an upper bound and condition; a deterministic encoder already achieves the stated supremum or approaches it.

## Zero, one, and many bits

**B=0.** With a constant seal, the late endpoint's law is scalar-phase uniform, so the two distributions are exactly identical at every exposure. This is stronger than the vanishing leading coefficient.

**B=1.** The exact optimum is J=2/π, and any balanced sign of one real projection of U attains it. For a binary cell F of mass p under g, put μ=E_g[U·1_F]; since the global mean is zero, J=|μ|²/[p(1−p)]. Rotate along μ. Among events of a given mass, its projected integral is maximized by a Gaussian upper halfspace, by transferring membership from lower to higher projected values. A cut at t then has μ-projection φ_N(t), the standard normal density. Its objective is φ_N(t)²/[Φ_N(t)Φ_N(−t)]. The inverse ratio has the integral
```
Φ_N(t)Φ_N(−t)/φ_N(t)²
 = ∫∫_{u,v≥0} exp(−(u²+v²)/2) cosh(t(v−u)) du dv ≥ π/2.
```
Equality at t=0 proves the optimum (constant or zero-mass cells give zero). Hence retaining one bit gets exactly 1/π of the best full-complex leading KL, not one half. The statement is about this lag test in weak exposure, not an arbitrary classification score.

**High resolution.** The reward J and Gaussian vector quantization distortion D_Q satisfy J=2−E_g|U−E_g[U|M]|². Thus 2−J_B is the minimum squared distortion of a K-label two-real-dimensional Gaussian quantizer. It is Θ(1/K)=Θ(2^−B). For the lower bound in bits, the Gaussian entropy maximum at fixed covariance/trace gives I(U;M)≥log₂(2/D_Q) while I(U;M)≤B. For an elementary upper bound, include the origin and draw K−1 candidate reproduction points from a wider centered two-dimensional Gaussian of variance greater than one per real coordinate. Conditional on a source x, a ball of squared radius 0≤t≤1 has probability at least c(x)t under this code distribution, with c(x) bounded below by a positive constant times exp(−(||x||+1)²/(2σ_code²)). The expected nearest-codeword error is at most 1/[(K−1)c(x)]+||x||² exp(−(K−1)c(x)), by integrating the no-hit probability and using the origin fallback. Averaging over U gives O(1/K) because (1+||x||²)/c(x) is integrable under the unit source Gaussian. Fix a realized deterministic codebook no worse than this average; catalogue size and nearest-codeword computation are not counted as B mutable bits. Sending a nearest point and optionally replacing codepoints by centroids is sufficient. The leading exposure coefficient thus approaches full retention exponentially in B, with this d=2 high-resolution order, not an exact high-rate constant.

## A zero first harmonic need not mean zero utility of the seal

Consider the antipodally symmetric one-bit partition M=sign Re(U²). On both cells E_g[U|M]=0, so J=0. Yet
```
E_g[U²|M=±] = ±4/π,     J2=E_g|E_g[U²|M]|²=16/π².
```
In polar coordinates the baseline mean squared radius is two and the allowed sector average of exp(2i arg U) is ±2/π. This produces genuine second-harmonic evidence: for a>0, the posterior second circular moment of Φ given U=z is exp(2i arg z) I2(√a|z|)/I0(√a|z|), positive in the sector's real orientation after averaging. I2 has strictly positive series for positive argument. Also E[V²|Φ]=b exp(2i(Φ+θ)); hence the conditional late second moment rotates with 2θ. These laws distinguish phases modulo π even though the first conditional means vanish. They cannot distinguish a π shift, since changing U to −U in the integral leaves M unchanged and shifts the common phase by π.

More precisely, for any centrally symmetric encoder with zero-signal conditional second-harmonic objective J2 as above,
```
KL(P_θ0^(M,V) || P_θ1^(M,V))
 = (ab)² sin²(ω) J2 / 128 + O(s (ab)² sin²(ω)).
```
To see the coefficient, average the likelihood over U and −U at fixed M. The argument x=|√a U+√b exp(−iθ)V|² is P±L_θ, with P=a|U|²+b|V|² and L_θ=2√(ab)Re(exp(−iθ) conjugate(U)V). In the even expansion of [F(P+L)+F(P−L)]/2 as a function of L², the leading derivative is 1/64 since F''(0)=1/32. The derivative differs by O(P exp(P/2)) on |L|≤P, by the averaged derivative formula and the power series. Therefore the leading likelihood difference before conditioning is (ab/32) Re[(exp(−2iθ0)−exp(−2iθ1)) conjugate(U²) V²]. The norm of its remainder factors ab|sinω| and one further power of s by the same Gaussian moment bounds. Project onto M, then use E|V²|²=8 and rotational symmetry to get squared L² norm (ab)² sin²ω J2/64. The KL Taylor factor 1/2 proves the assertion. This is a precise distinction between no storage, linear-phase retaining bits, and bits that preserve only a higher-order phase function; it is not a generic higher-order recovery claim for arbitrary sources.

Run `python audit.py` for a deterministic numerical check of binary threshold objective values, the angular conditional moments, and direct one-bit likelihood quadratures at three weak-signal points (including a small lag gap and unequal exposures). The Gaussian calculation is synthetic and does not certify a physical sensor, an I/Q sample, or a native model. No real data, training, device or outside action was used.

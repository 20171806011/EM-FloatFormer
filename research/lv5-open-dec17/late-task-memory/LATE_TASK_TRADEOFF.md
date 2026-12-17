# One archived bit cannot optimize two later harmonic tasks

## A hidden late task and separate weak-evidence objectives

An early complex endpoint U=√a exp(iΦ)+W_0 is observed once and compressed to a digital bit before the task or second endpoint is available. Φ is uniform; each real component of W_0 and fresh late W_1 has standard normal noise, independently. The late mode is recorded and supplied to the decoder independently of the early observation, nuisance, and encoding; it is not leaked to the early writer. In mode 1, the late endpoint has mean √b exp(i(Φ+θ)). In mode 2, it has that mean times an additional independent fair sign. The corresponding two hypotheses are known to the late decoder, and are distinct modulo 2π in mode 1, modulo π in mode 2. No early replay, true phase label, or outside measurement is free. The worst-setting utility below compares each conditional mode; it does not allow the task selector to condition on the actual early payload.

At zero signal, write Z=X+iY with X,Y independent standard normals. For a bit M define
```
J1 = E |E[Z | M]|²,        J2 = E |E[Z² | M]|².
```
These are separate **normalized** evidence coefficients, not equal physical SNR or energy. R80's likelihood projection gives mode-1 compressed KL leading coefficient (ab/2) sin²(ω/2) J1 at phase gap ω. In mode 2 the physical fair sign directly averages the conditional likelihood over θ and θ+π before projection; thus the odd term cancels for any encoder, not just antipodal quantizers. Its leading coefficient is (ab)² sin²(ω) J2/128. These expansions have additive O((a+b)ab sin²(ω/2)) and O((a+b)(ab)² sin²(ω)) remainders respectively in that Gaussian model. The harmonic orders are not interchangeable.

## An exact two-bit threshold for achieving both standalone one-bit targets

For a deterministic cell E={M=1} with p=P(E) and μ_j=E[Z^j 1_E], J_j=|μ_j|²/[p(1−p)], with constants assigned zero. For a private randomized encoder replace 1_E by its membership probability; the same formulas hold. Standardize the bit by g=(M−p)/√(p(1−p)). In the real L² space, X,Y,(X²−Y²)/2,XY are four orthonormal functions. The squared projections of g onto the first pair sum to J1, and onto the second pair sum to J2/4. Thus for every bit
```
J1 + J2/4 ≤ 1.
```
The inequality still applies conditional on any independent shared seed and to the averaged rewards. A hidden seed correlated with the source phase would be a new observation, not included.

The standalone first maximum is J1*=2/π, attained exactly by balanced real halfspaces up to rotations and exchange of bit labels. This is the Gaussian halfspace rearrangement of R80; any fixed-probability binary cell maximizes the mean in its own projection direction by selecting the Gaussian upper tail, and the unique probability optimum is p=1/2. The standalone second maximum J2* is at least 16/π² (balanced quadratic sector) and no larger than 4 by the same Bessel bound. In particular J1*+J2*/4≥2/π+4/π²>1: **one common bit cannot meet both standalone one-bit targets**. Two bits suffice: store the two deterministic maximizing bits, and condition on both; refining the stored state cannot decrease either conditional mean's squared norm. Thus exactly two charged persistent bits are needed to meet both benchmarks in the common-task case, although one bit suffices in either mode if its identity is known before sealing. The bit count does not include the separately recorded late mode.

## The standalone quadratic optimum and strict incompatibility

Align the direction of μ_2 so the scalar projection is T=Re(exp(−2iα) Z²). For fixed p, its integral is maximized only by the upper p-tail of T, by tail rearrangement. Always T≡X²−Y² in law, equivalently 2UV for independent standard real normals U,V. Therefore the exact scalar expression is
```
J2* = max_t [E(T·1{T>t})]² / [P(T>t) P(T≤t)].
```
The maximum is attained at a finite threshold: the ratio is continuous where 0<p<1, and tends to zero at extreme p by Cauchy–Schwarz and the vanishing second-moment tail. Every maximizing cell is an antipodally symmetric quadratic threshold, so its J1 is zero. The t=0 balanced sector is **not** optimal. Let a(t)=P(0<T≤t) and b(t)=E[T·1{0<T≤t}]≤t a(t). Its numerator before squaring falls from m0=E[T_+]>0 to m0−b(t), while the denominator becomes 1/4−a(t)². For small positive t, a(t)/t→∞: condition on U in [t,1] and integrate the probability of 0<V≤t/(2U) to obtain a lower bound c t ln(1/t). Thus t<2m0 a(t) holds for small t, which makes (m0−b)^2/(1/4−a²)>4m0². In the other direction any exactly J1-optimal balanced halfspace has J2=0. These characterize the sharp incompatibility at both endpoints without inventing an analytic closed form for the optimizing quadratic cut.

There is also quantitative stability: for small deficit δ from either standalone optimum, the other J is at most C δ(1+ln(1/δ))², for an absolute constant. Here is the calculation. Near either optimum p stays bounded away from 0 and 1: the standardized mean vanishes uniformly on cells of vanishing mass by square integrability of the corresponding scalar projection (including fractional cells). Orient the projection along μ_j; the fixed-mass optimal tail H={T>t} has mean m_H≥|μ_j|, and deficit m_H−|μ_j|≤Cδ by comparing their squared means and using the nonvanishing denominator. This deficit is exactly E[|T−t|·|1_H−1_E|], or its fractional-cell counterpart. Write d=E|1_H−1_E|. For linear T its uniform interval density bound gives d≤C√δ by splitting near t and using Markov away from t. Near linear optimality also forces |t|≤C√δ: the reciprocal scalar Gaussian threshold objective is
```
∫∫_{u,v≥0} exp(−(u²+v²)/2) cosh(t(v−u)) du dv,
```
which exceeds its minimum by at least c t² via cosh(x)≥1+x²/2. Thus the actual cell is within O(√δ) in mass of a balanced halfspace. The latter has μ_2=0. For a changed mass d, E[|Z|²·1_changed]≤2d(1+ln(1/d)) by the exponential radial-square tail (also for fractional changes). Squaring yields the J2 stability bound.

For quadratic T, conditioning on U in T=2UV gives uniform interval mass ≤C ε(1+ln(1/ε)) for an interval of radius ε: integrate the conditional density bound min(1,Cε/|U|), splitting at |U|=ε and 1. Thus d≤C√(δ(1+ln(1/δ))). This time H is already antipodally symmetric and has zero μ_1. The same radial-square bound plus Cauchy–Schwarz gives E[|Z|·1_changed]≤C d√(1+ln(1/d)). Squaring yields the asserted J1 bound. These are upper guarantees near the optima, not claimed optimal stability exponents.

## A useful shared bit and an exact exposed-frontier computation

The balanced deterministic family M=1{X(Y+t)≥0}, t≥0, gives
```
J1(t) = (2/π)[2Φ(t)−1]²,
J2(t) = (16/π²) exp(−t²).
```
Independence gives E[X1_M]=φ(0)(2Φ(t)−1) and E[Y1_M]=0. Its quadratic real moment vanishes by symmetry of X² conditional on X's sign, while its quadratic imaginary moment is 4φ(0)φ(t). For worst-setting fractional utility min(J1/J1*,J2/J2*), choosing t=1/√2 guarantees at least 4exp(−1/2)/π²>0.245: J2*≤4, and the first fraction is ≥121/(144π) by exp(−u²/2)≥1−u²/2 in the normal integral. No shared seed is used. Bessel gives a universal upper ≤1/(2/π+4/π²)<0.960. These certify nontrivial usefulness and a positive universal loss, not the exact maximin one-bit optimum.

For exact exposed weighted optima, fix p∈(0,1) and nonnegative weights λ1,λ2. The square root of the weighted numerator λ1|μ_1|²+λ2|μ_2|² is its Euclidean dual maximum over |u1|²+|u2|²=1 of the integral of
```
P_u(Z)=Re[√λ1 conjugate(u1) Z + √λ2 conjugate(u2) Z²]
```
on E. For each u and p the maximizing cell is an upper p-tail of P_u, by the same rearrangement. Taking the maximum over p and u of the squared upper-tail moment divided by p(1−p) is an exact finite-dimensional variational prescription for the weighted optimum, and hence for the support function of the convexified achievable Pareto set. It is not an assertion that arbitrary mixtures are available free: representing a mixture operationally requires a separately accounted selector known to the reader (or a declared experiment schedule with the corresponding mode assumptions). The two-bit threshold and balanced shared-bit guarantees above are deterministic.

Run `python audit.py` for closed-form mixed-cell moment checks and numerical scalar threshold quadrature (e.g. t=0.8 beats the balanced quadratic cut). The finite quadrature does not prove a closed optimum t or a physical sensor result. No actual I/Q, host, device, model training, or outbound send occurred.

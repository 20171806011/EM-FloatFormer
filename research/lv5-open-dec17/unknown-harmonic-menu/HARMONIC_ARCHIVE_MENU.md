# How much should a circular source remember for an unknown late harmonic?

Let T be a uniform phase in turns on [0,1). The encoder sees T once and commits an archive M with at most N=2^B possible labels. The later task chooses a positive integer k from a known menu S, without revealing k before sealing and independently of T. Its target is X_k=exp(2πikT). With squared complex error, the optimal readout from M is its conditional mean. The exact improvement over no archive is the normalized utility
```
J_k = E |E[X_k | M]|²,                 0≤J_k≤1.
```
This is not automatically an SNR or detection-error scale. It can also be realized as an exact late-label prediction experiment rather than a stored coefficient: after k is revealed, draw an independent challenge angle A uniformly, and independently generate a binary target Y∈{−1,+1} with mean λ cos(2πkT−A), 0≤λ≤1. The optimal Brier/squared-error improvement given (M,k,A) is exactly λ²J_k/2, since averaging a squared real projection over A yields half the squared complex magnitude. No weak-exposure series or omitted higher-order term is needed for either of these task contracts. Absolute accuracy under a different loss, or Gaussian pilot energy, is a separate claim. This experiment grants the early encoder T; it does not charge or solve how a sensor initially learns it.

A quantizer may use private coins. Any independent shared seed R available to both ends is a separate resource; results below remain valid conditional on that seed with hard N per seed, averaging the J_k values accordingly. No shared seed is needed for the upper constructions. A side observation correlated with T is not such a seed and cannot be treated as charge-free. The harmonic index and challenge angle are legitimate late inputs, not additional phase measurements.

## One known task needs only one bit

With one binary label of mass p, put μ=E[X_k 1{M=1}], interpreting stochastic membership by its conditional probability. Since E X_k=0, J_k=|μ|²/[p(1−p)]. The uniform circular law of X_k holds for every positive integer k. Orient along μ; among sets or fractional sets of mass p, taking the largest cosine values maximizes this real integral. The optimum fixed-p magnitude is sin(πp)/π. Since sin²(πp)≤4p(1−p) (equivalently sin(π|2p−1|/2)≥|2p−1| by concavity), the exact one-bit maximum is
```
J_single^* = 4/π².
```
It is attained by a semicircle bit sign Re X_k. Zero bits yield zero for every mode. We ask the general-purpose archive to retain a fraction τ∈(0,1] of this legitimate standalone one-bit value for **each** later task, under the same archive, not only on average over the menu.

## Dense menus: the exact order is logarithmic in menu size

Let f_j(t)=P(M=j|T=t) be cell membership and p_j=∫f_j, including fractional cells; omit inactive labels. The conditional mean formula gives J_k=Σ_j |∫exp(2πikt)f_j(t)dt|²/p_j. For each real f_j, Parseval counts positive and negative frequencies equally. Its zero coefficient is p_j, and ∫f_j²≤p_j. Therefore
```
Σ_{k≥1} J_k ≤ (N_active−1)/2 ≤ (N−1)/2.
```
In fact equality in the first inequality holds when cells are deterministic. Thus preserving τ of the standalone bit on K distinct frequencies requires
```
N ≥ 1 + 8τK/π².
```
This bounds the actual archive alphabet, not an averaged code length or a stored collection of correlation values. The bound remains after conditioning on an independent shared seed.

For S={1,…,H}, encode T by one of N equal sectors. Its conditional X_k mean is the midpoint phasor multiplied by sinc(πk/N), where sinc(x)=sin(x)/x. Thus J_k=sinc²(πk/N). With N=2H all first H modes reach at least 4/π², meeting every task's full standalone one-bit benchmark with a single common archive of ceil(log₂(2H)) bits. Combined with Parseval, B=log₂H+O_τ(1) is necessary and sufficient for fixed positive τ. The same order and formulas hold for a menu d·{1,…,H}, simply encode dT modulo one; absolute carrier/harmonic index is not a substitute for menu geometry. More generally sector coding after division by the gcd of the menu works with twice its largest reduced frequency, not always the menu's cardinality.

## Sparse divisibility-chain menus: logarithmically many bits cannot work

Here a stronger entropy argument than Parseval is possible. Choose K frequencies with k_1|k_2|…|k_K and each successive ratio an integer ≥2 (in particular 1,2,4,…). Put U_j=k_jT mod 1. Given U_(j+1), U_j is uniform on the q_j=k_(j+1)/k_j preimages, and all later modes are deterministic functions of U_(j+1). Hence X_(k_j) has conditional mean zero given that future sigma-field: the q_j roots sum to zero. The final mode is uniform on the circle. Conditional Hoeffding for the bounded real projection Re(conj(c_j) X_(k_j)) therefore gives, integrating in reverse-martingale order from the earliest-index sign/phase innovation upward,
```
log E exp(Re Σ_j conjugate(c_j) X_(k_j)) ≤ (1/2) Σ_j |c_j|².
```
For each posterior T|M=m let μ_j=E[X_(k_j)|M=m]. The variational entropy inequality applied with c_j=μ_j gives
```
D(P_{T|M=m} || Uniform) ≥ Re Σ_j conjugate(μ_j)μ_j − (1/2)Σ_j|μ_j|²
                       = (1/2) Σ_j |μ_j|².
```
Averaging and bounding the archive information by B ln 2 yields
```
Σ_j J_(k_j) ≤ 2 I_nats(T;M) ≤ 2 B ln 2.
```
The same proof operates conditional on an independent shared seed. Thus retaining τ of the standalone bit on all K modes of this menu forces
```
B ≥ [2τ/(π² ln 2)] K.
```
Conversely K deterministic bits suffice on **any** K-mode menu: store the semicircle bit for each k, and use its value if that task arrives. The finer joint conditioning can only improve its optimal utility. This gives the matching order Θ_τ(K) worst-case bits for menu size K, already witnessed by the dyadic chain. No assertion is made that an arbitrary noncontiguous menu is a divisibility chain or satisfies its entropy/sum bound.

Thus task-known sealing always needs just one bit for its benchmark; with the task hidden, a dense consecutive menu needs logarithmically many bits, while a different menu of the same size can require linearly many. A common archive can exploit correlations between nested question features only when the menu geometry supports it. These are exact conditional readout/label utilities, not aggregated native scores.

Run `python audit.py` for sector examples, exact preimage-coset checks, and all 65,534 nonconstant binary partitions of a separate 16-point cyclic grid as finite checks of Parseval (including the distinct Nyquist contribution) and a dyadic entropy restriction. The grid audit uses numerical phasors except for rational preimage congruences; it does not prove the continuous bounds. No actual I/Q, device, native host, training, or outbound action was performed.

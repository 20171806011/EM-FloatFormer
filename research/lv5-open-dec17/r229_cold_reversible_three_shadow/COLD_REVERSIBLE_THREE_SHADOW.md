# Cold starts do not help a reversible three-state homogeneous archive

**Claim.** Fair iid source signs arrive in one pass. The writer has three payload states and homogeneous stochastic updates T_+,T_-; N and installation parameters may be known but not the current clock, and every initialization/coin is independent of future raw data. Final reader may use the independently uniform query index without limit, but observes only the sealed state (no archived metadata, rewind or late source). If the averaged P=(T_++T_-)/2 is reversible with any strictly positive invariant π, even if its least mass vanishes arbitrarily with N, optimal advantage over guessing is Θ(1/N) in order (uniform upper and matching example). Initial state may be a point mass on the rarest symbol. This resolves cold reversible width three, not nonreversible width three or arbitrary larger width. In particular it is not a terminal world-discrimination result such as R212–214.

## Pairing and spectrally comparable decay
Group two consecutive inputs to get Q=P², reversible and positive semidefinite as an operator on L²(π). For either location in a pair, the signed insertion D is D_original P or P D_original, where D_original=(T_+−T_-)/2. Thus |D_xy|≤Q_xy and D has zero row sums. For odd N, processing a final unmatched input only contracts earlier row L1 norms and adds at most 1 singleton mass itself. It suffices to uniformly bound
  Σ_(i=0)^(m−1) ||ν Q^i D Q^(m−1−i)||₁
for any starting ν, m, and such an insertion. This is exactly one location's total singleton mass; see R226–228 for its relation to MAP gain (divide by 2N).

First assume 1 is simple for Q (the degenerate case follows by substituting Q_η=(1−η)Q+ηΠ, D_η=(1−η)D, then finite continuity as η↓0; Π writes π in each row). Let its other eigenvalues be λ≥μ≥0, and a=1−λ≤b=1−μ. The zero-row-sum and domination imply ||D||_∞≤2 max_i(1−Q_ii)≤2 trace(I−Q)≤4b, where ||·||_∞ is maximum absolute row sum. Also DΠ=0. Put F=Q−I+b(I−Π), so ||F||_∞≤6b. For any t≥0
  Q^t−Π = μ^t(I−Π)+[(λ^t−μ^t)/(λ−μ)] F.
If the eigenvalues coincide then F=0 and use the continuous quotient. For a≥b/2 use |(λ^t−μ^t)/(λ−μ)|≤tλ^(t−1) at t≥1. Hence Σ_t||Q^t−Π||_∞=O(1/b). Multiplying by ||D||_∞ gives a uniform sum even when both gaps vanish, with no π_min dependence.

## Separated slow and fast modes
When a<b/2, the slow rank-one projector E=F/(λ−μ) and fast projector G=I−Π−E have uniformly bounded absolute row norm since λ−μ=b−a>b/2. A fast *suffix* contributes at most O(b)Σ_j μ^j=O(1). For a slow suffix, decompose the prefix νQ^i into π+λ^iνE+μ^iνG. The fast-prefix term contributes O(b)Σ_i μ^i=O(1) even discarding the nonnegative suffix power bound.

For the stationary and slow prefix terms write E=v vᵀ diag(π) for the real slow eigenvector normalized in L²(π). R228's sorted reversible cuts give Σ_xy π_x Q_xy|v_y−v_x| ≤ 4a||v||_(L¹(π)): on each sorted cut the net outward flux equals aΣ_top π_x v_x, is nonnegative and bounds its share of edge variation. Consequently ||π D E||₁≤4a||v||₁²≤4a. Also E D E=⟨v,Dv⟩π E, with
  |⟨v,Dv⟩π|≤4a||v||_∞||v||₁=4a||E||_∞.
So both prefix cases contribute O(a)Σ_j λ^j=O(1) (bounding λ^i≤1). This is the missing cold-start cancellation: the potentially huge normalized eigenvector entry appears only through the *projector norm*, already bounded by separating the two relaxation scales. Summing the terms, both pair locations and any odd bit gives universal constant total mass. Last-input retention is a genuine homogeneous reversible machine with advantage 1/(2N); a spare symbol can be an unused positive-mass recurrent component. All constants here independent of a,b, π and N.

## Limits and replay
Real spectral modes, rank-one slow space and exactly two nonstationary eigenvalues are used. Higher dimensions may have clusters of multiple slow modes requiring another projection/cut argument; no automatic extension. Restricting P to average reversible is substantive. The phase-clocked construction in R227 still reaches log N/N at width three because its transition layers change with phase; the theorem gives a strict separation from every admitted reversible homogeneous writer even under data-independent horizon tuning, but does not prove the same for all homogeneous writers. R228 warm-start spectral flux is used explicitly, replacing its occupancy term by this two-mode decomposition; basic Markov spectral algebra is classical, no priority claim.

Run python3 audit.py | cmp - audit.json. Rational sticky-vs-nearly-periodic cold fixtures directly check singleton insertions and variance-free terminal row sums, not a numerical proof. No external ecosystem, source data, device, training or native model.

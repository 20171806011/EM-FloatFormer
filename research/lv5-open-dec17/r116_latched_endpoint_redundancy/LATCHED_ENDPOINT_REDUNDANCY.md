# R116 — Root resets and local repeat reads are different statistical resources

## Correlated reporter contract

Each root has L independent fair true link signs X_i. A global endpoint polarity G∈{−1,+1} persists across roots, and a separately paid independent trusted truth source reports B=G∏X_i at the end of each audited root (not before selecting local read actions). Within a root there is one latent vector Z of latch signs, independent of X, but with arbitrary cross-link dependence. It stays fixed until a genuinely new root. Paid local copies on link i are fresh independent BSC(p) reports of W_i=X_i Z_i, **not** of X_i. This is a two-layer repeat model: rereading the same digital ticket provides no fresh copy even of W; a fresh local scored copy still sees the same latch. Only root resets draw a new X,Z pair. The qualification budget counts both caps on local calls and independent roots with one trusted endpoint each. Reports may be chosen adaptively within a root; there is no mid-probe access to the endpoint truth. Conditional independence of local copy flips given W is a declared hypothesis, not a claim about a device.

## Exact reduction, independent of adaptive read selection

Let ζ=E∏Z_i. Regardless of how Z coordinates correlate, W is uniform iid and independent of Z (conditional on Z the map X→W is a uniform coordinate sign flip). The complete paid report transcript therefore carries no information about Z. Given fixed independent scheduling coins, conditional likelihood still factors on W because the reports determine the chosen actions. If S_i is the accumulated vote log-odds for W_i, the exact conditional endpoint distribution is
```
 M = ∏_i tanh(S_i/2),
 Pr(B=b | transcript,G) = (1+b G ζ M)/2.
```
Thus even perfect readback of all the virtual W from this root cannot expose the latch parity anew. All edge-only report distributions are independent of G and, in this experiment with unobserved true X, even independent of the law of Z. This does not make the edge-only report law a valid end-to-end calibration substitute.

For one audit policy write K=E M². The Hellinger affinity of the two full root transcripts (including B) is exactly ρ=E sqrt(1−ζ²M²), so ζ²K/2 ≤ 1−ρ ≤ ζ²K. Let K*_C be the maximal K under C local scores. It is computed exactly by finite adaptive dynamic programming: state is all signed vote counts, remaining paid credits is the recursion depth, terminal payoff is M², prediction of the next + bit on link i is (1+(1−2p)tanh(S_i/2))/2; maximize over links and optional stop. For exact best affinity use instead terminal reward 1−sqrt(1−ζ²M²). This finite algorithm is not declared efficient in L; the serial threshold policy below costs far less scratch. Choice of adaptive scoring across qualification roots does not improve the basic affinity bound: at each past transcript the next conditional affinity is bounded below by the best feasible one-root affinity, and multiplying the conditional Hellinger integrals gives its n-th power as a lower bound. Repeating a one-root optimizer attains that affinity product. Standard likelihood-test bounds place minimax sign error between ρ^(2n)/4 and ρ^n/2 for n identically scored independent roots; upper symmetry flips only B. This yields an information converse even when allocating scores on a root or choosing policies on later roots adaptively.

Thus, whenever ζ² K*_C≤1/2 and α<1/4, the independent root requirement to achieve both errors ≤α is
```
 Θ(log(1/α)/(ζ² K*_C))
```
up to an integer minimum of one; if ζ=0 or no policy can cover all L links, the hypotheses are identical. This is a joint cap frontier, not an evaluation of an arbitrary promised score-count average. Each of those roots still spends its independently trusted endpoint label, and the local score bill under a common hard cap is at most nC, not n. Unrounded constants in the near-perfect regime require the affinity, rather than the small-signal reciprocal formula.

## Sharp practical allocations relative to intrinsic fresh noise

For fixed allocation n_i≥1, K=∏λ(n_i) with λ(n)=E tanh²(S(n)/2) under the ordinary local BSC p. Let I=D_KL(1/2||p) and μ=(1−2p)ln((1−p)/p). By the R115 majority/central-binomial argument, 1−λ(n)≍_p e^(−In)/sqrt(n+1); a convexity lower on total deficit and balanced upper allocation give, for fixed allocation optimized under C≥L,
```
  −log max K ≍_p L exp(−IC/L)/sqrt(1+C/L).
```
Thus C/L≈[ln L−½ln ln L]/I reaches constant K nonadaptively. A sequential per-link LLR threshold ln L+c gives constant K under hard C=(1+ε)L ln L/μ. R115's adaptive converse applies verbatim to W: count true-signed observations relative to W, whose per-call drift remains μ, and the conditional expected sum of wrong-sign magnitudes is at most L/e. Below C=(1−ε)L ln L/μ, ∑|S_i|≤(1−ε/2)L ln L with high probability, yielding negligible ∏tanh²(S_i/2) by Jensen. The sequential algorithm stores only a current vote difference, counters and aggregate sign for a constant-strength test; an exact sum of soft log odds across roots is a separate precision/work task. High local intrinsic reliability does **not** imply high endpoint evidence without a lower bound on |ζ|.

If latch flips are independently Bernoulli(r) on each link, ζ=(1−2r)^L. Even unlimited same-root local copies then require exponentially many independent paired truth roots for any fixed 0<r<1/2. Calibration root resets renew latch and true source jointly; their local W values cannot be pooled as repeated observations of the same true link signs from one production root. If a richer instrument can freshly redraw Z while retaining the *same* X within an endpoint root, that is a different causal interface, not a free way to pay the ordinary reset bill. This distinction explains why increasing a nominal repeat budget can cease improving any safety certificate.

## Pairwise-equivalent repeat families with an exponential gap

Take L=16h² for positive integer h, use r=1/4. Compare iid latch flips with an exchangeable vector that chooses the number R of minus signs as follows:
```
 R=4h²−2h  with probability 3/8,
 R=4h²     with probability 1/4,
 R=4h²+2h  with probability 3/8;
 then select the R positions uniformly.
```
The latter has mean 4h² and variance 3h², matching Bin(L,1/4). Hence on any two distinct links the latch indicators are independent Bern(1/4), exactly as under iid (use E[R(R−1)]/(L(L−1))). For any fixed true local signs, **the complete observation traces of arbitrarily many local copies on at most two selected links** therefore have the same law in both families; this is stronger than matching pairwise covariance of one report. The single-copy calibrated error is p+r−2pr in both. Yet all possible R are even in the exchangeable family, so ζ=1 there; in iid ζ=(1/2)^L. The exchangeable model admits O(L ln L) live score calls per root and O(log(1/α)) independent truth roots for a constant information guarantee, while the iid-latch model needs Ω(4^L log(1/α)) independent truth roots even at infinite local-read budget. A statement that either family actually governs I/Q is not warranted by the comparison.

For a prospective falsifier, preassign independent root IDs, label truth after audit, compare truly local fresh scores vs replayed tickets vs fresh-root scores, and inspect whole-loop / endpoint parity rather than only per-link or two-link assurance. This pairwise-matched witness shows why unlimited local repeats and extensive pair calibration may still not certify transport. If root parity itself is unknown, evidence about its sign/magnitude must come from independently paired truth rather than optimistic modeling. No hardware, native execution, first-party sensor data or outward operation was used.

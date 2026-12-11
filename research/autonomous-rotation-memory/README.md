# A known smooth rotation has an autonomous memory bill

**Approximate causal realization; exact order.** A per-time cover can have small size even when a memory state cannot be updated with that many labels. Let α=(√5−1)/2. For a known unit-circle rotation x_t=x_0+tα (mod 1), uniform accuracy ε through time T requires

    K = Θ(max(1/ε, √(T/ε)))

states if the receiver is a deterministic time-homogeneous unary-tick machine with **no external clock**. A free exact timestamp reduces this to Θ(1/ε), uniformly in T. There is no new observation or control choice, and the physical map has Lipschitz constant 1. The difference comes from finite-state periodicity and Diophantine approximation, not from expanding dynamics.

## Interface and theorem

The encoder sees arbitrary x_0 once. The machine has K available states, one fixed transition f on a regular tick, and one fixed phase output g per state. Its transition sees neither x_t nor a timestamp nor its previous unretained output. Program description, per-transition work and arithmetic are unpriced. Require circular distance at most ε from x_t for every initial phase at every integer 0≤t≤T, where 0<ε<1/6. Then

    (1/√12) max(1/ε, √(T/ε)) ≤ K*(ε,T)
         ≤ 2 max(1/ε, √(2T/ε)).

The constants need not be optimal. The bit penalty over the exact-timestamp comparator is max(0, ½ log₂(T ε))+O(1) for T≥1.

**Initial covering bound.** The K output arcs of radius ε must cover all possible x_0, so K≥1/(2ε). For the exact-timestamp comparator, initialize on a uniform grid of p=ceil(1/(2ε)) points. Store only the chosen grid index, and output its phase plus tα modulo one. The comparator takes t as an external input and can compute an output to the required precision; exact arithmetic is used in this statement. Time is not free in the autonomous interface.

**Autonomous lower bound.** On any initialized orbit of the K-state machine, among the first K+1 states there is a repeat at s,s+p with s+p≤K, p≥1. The output at s+jp equals the output at s for all j. If both predictions are within ε, then the true phase difference j pα is within circular distance 2ε of zero. Let q be the nearest integer to pα and set δ=|pα−q|. Irrationality gives δ>0, q is between 0 and p, and δ≤1/2. The integer q²+pq−p² is nonzero because both roots of x²+x−1 are irrational. Factor it:

    1 ≤ |q²+pq−p²| = |q−pα|(q+pα+p) ≤ 3pδ.

If δ>2ε, j=1 already gives a forbidden difference. Otherwise take j=floor(2ε/δ)+1. Its difference before wrapping lies between 2ε and 4ε, and 4ε<1−2ε. Thus in both cases jδ lies strictly between 2ε and 1−2ε, which means either sign of j pα lies outside the allowed arc. The first impossible index is at most s+jp≤K+6εK². Thus T≤K+6εK² (also if T<K). If T≥2K this gives K≥√(T/(12ε)); if T<2K, the initial covering bound implies K≥(1/2)√(T/ε). Combine with K≥1/(2ε).

**Autonomous construction.** Take Fibonacci convergents q/p=F_(n−1)/F_n, with n≥2, and choose the first denominator p at least max(1/ε,√(2T/ε)). The denominators increase by factors no more than 2. For completeness, αF_n−F_(n−1)=(-1)^(n−1)α^n by the Fibonacci recurrence and the identity α²+α=1. Also F_n≤α^(-(n−1)) by induction, so |α−q/p|≤1/p². The machine rounds x_0 to the nearest point on the p-point grid and adds q modulo p at every tick. Circular error is bounded by 1/(2p)+T/p²≤ε. The clock cost is already paid in the set of p phase states; no counter is added.

**Endpoints and scope.** For a fixed rational rotation q/p, a grid size that is a multiple of p realizes the phase increments exactly and still has Θ(1/ε) states, independently of T as ε falls. For an irrational slope at infinite horizon the orbit along any repeated internal cycle is dense, so no finite K can preserve accuracy ε<1/2. The finite-horizon matching constants here use this particular badly approximable slope; do not use them for arbitrary irrational slopes. The lower bound does not automatically apply to a time-dependent update table, stochastic controller, arbitrary timing-gap inputs, or access to output as an unpriced feedback store.

## Relation to the causal continuation programme

The [closed-cover model](https://github.com/20171806011/EM-FloatFormer/tree/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers) has finite branching challenges with explicitly public phases; its early/late width law is distinct. The [late sensor clock geometry](https://github.com/20171806011/EM-FloatFormer/tree/c0c9d23830a58e463d1682c5cd892688d5a44cb1/research/causal-sufficiency-clock-geometry) changes which coordinate is read after an explicit query. Here there are **no** reads after encoding, no challenge and no external time coordinate. The contrast shows why a per-stage metric entropy or a known transition law is not enough to price a finite autonomous implementation. Clock visibility is part of the information interface and must not silently change between bounds. Classical convergent facts can also be found in [MIT's continued-fractions notes](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/188dd907b2b5567d40be6f18591d10a4_MIT18_781S12_lec19.pdf); we do not claim novelty for the Diophantine identities.

## Verification

Python standard library, exact rational signs in Q(√5), no floating comparisons. Replay checks 10,000 nearest-integer inequalities, 2,560 first-cycle escapes, 42 Fibonacci approximants and 63 horizon/precision resource targets. Lean 4.36.0 (611c117), mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

```sh
python3 -B replay.py | cmp - EXACT.json
lean --trust=0 -DwarningAsError=true -o Rotation.olean Rotation.lean > actual-axioms.txt
cmp actual-axioms.txt LEAN.txt
LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}" leanchecker Rotation
sha256sum -c SHA256SUMS
```

Six checked declarations cover iterated equality, cycle multiples, forbidden integer arcs, existence of an escaping multiple, the quadratic gap given a nonzero integer numerator, and horizon algebra. Irrationality, the first repeated state via pigeonhole, the covering measure argument, the Fibonacci induction, and the end-to-end minimax order are written proofs. No physical power or general stochastic claim.

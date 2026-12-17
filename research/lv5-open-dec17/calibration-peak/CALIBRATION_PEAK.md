# Terminal code size does not determine online calibration memory

Consider T independent records. Each consists of a private exact world index in [m] and one bit. A delayed query chooses any one record; on that record only, the decoder may probe at most m−1 indices. The true index returns a marked bit; all other probes return the same null. The encoder is deterministic and causal: it sees each pair once and retains one of at most W states per time, including terminal archive states. The clock/program are fixed and input-independent. No previous inputs, probe log, or free seed are available. All inputs and delayed queries must be answered exactly. Let K be the number of reachable terminal labels. Assume 1≤T<N=2m. Equivalently, the input at a tick is one symbol of [N]. For each label and coordinate, the all-null branch rules out at least one (world, bit) pair. It is safe for a lower bound to choose any one forbidden pair there. Conversely every co-singleton is implementable by omitting its world and taking the opposite bit as the all-null default. Thus a terminal label ℓ can be identified with a word w^ℓ of forbidden symbols, and the abstract problem is to output a label avoiding every arriving symbol in its own coordinate. Different labels may have identical words; count labels, not distinct forbidden words.

## A composable lower bound

Fix any reachable state with d+s ticks remaining and K' distinct reachable final labels. For each state v reachable after the next d ticks, write R(v) for its set of reachable terminal labels. Suppose every feasible s-tick continuation at width W must have at least r labels. Then each R(v) has size ≥r. Moreover for every d-subset D of the K' labels, assign its distinct labels to the d ticks and at each tick input the corresponding forbidden symbol. No selected label can be reached thereafter. The resulting state v has R(v)∩D empty. This is valid from any fixed starting state: take any one actual history reaching it, then future schedules use only the new coordinates. Therefore K'≥d+r and
```
C(K',d) ≤ W C(K'−r,d).
```
If d=0 this just records K'≥r. For d>0, the ratio of binomial coefficients is
```
∏_{i=0}^{d−1} (K'−i)/(K'−r−i) ≥ exp(d r/K').
```
Hence K'≥dr/ln W for W>1. This does not rely on injective omissions per axis, independent label failures, or a fixed-layer canonical encoder. Choosing d=T and r=1 also recovers K≥T+1. Choosing r=s+1 recovers the one-cut bound and with K=T+1 gives W at cut t at least C(T+1,t).

The key is to reuse the argument within every suffix subautomaton, not just once at the original cut. Take d=ceil(2 ln W). Induction from the trivial terminal requirement of one label shows K≥2^floor(T/d). Consequently
```
T < (2 ln W + 1)(1 + log₂ K).
```
As K≤W, even completely unconstrained terminal encoding forces Ω(√T) peak bits. With K polynomial in T, the bound improves to Ω(T/log T) peak bits; in particular **O(log T) actual peak is impossible**, even if polynomially many terminal labels were considered plentiful. This is a worst-case zero-error deterministic statement, not a bound for approximate recovery or average memory. W=1 is impossible for T≥1, because an input can equal the sole label's first forbidden symbol.

For finite lower certificates, set a(0)=1 and let a(n) be the least k∈[n+1,W] satisfying C(k,d)≤W C(k−a(n−d),d) for every 1≤d≤n; use W+1 for impossible and C(b,d)=0 when b<d. Induction proves every feasible n-tick subproblem from one state has at least a(n) terminal labels; inequalities are necessary, not claimed sufficient. At W=8, a(3)=4, so a six-tick recorder would need at least ceil(C(8,3)/C(4,3))=14 states at cut three if it had eight terminal labels. Fewer terminal labels only increase this bound. Thus W=8 is impossible for T=6 despite the simultaneous optimum being seven labels.

## Causal upper bound and remaining gap

Partition into chronological chunks of lengths d_j. In a length-d chunk, start with d+1 different omission symbols and at tick u remove the input if present, then trim to exactly d+1−u survivors. At the end retain the sole survivor as the chunk's terminal label. On a future task use only the label of its chunk; this needs m−1 probes on the requested record, no replay. The terminal alphabet is at most ∏_j(d_j+1). At tick u in chunk j the live alphabet is at most
```
(∏_{i<j}(d_i+1)) C(d_j+1,u).
```
There is no separate history buffer: the compiled state is the tuple of completed labels and current survivor subset. With chunks of lengths at most b, this gives log₂ W≤ceil(T/b)log₂(b+1)+b+1. Taking b on the order of √(T log(T+1)) gives O(√(T log(T+1))) peak and terminal bits. This is truly sublinear (unlike using the minimum terminal alphabet); it leaves a √log(T+1) factor in unrestricted uniform peak, and does not assert an upper matching the polynomial-terminal regime. Exact finite characterization for a specified terminal word matrix: choose at every layer a family of at most the desired width nonempty label subsets, root containing all labels, terminal subsets singletons; for each member S and input a there must be a next-layer member contained in S excluding labels with current forbidden coordinate a. Necessity uses descendant sets, sufficiency uses a transition to any eligible member. This characterization alone makes no claim of efficient synthesis or tightness of the numerical lower.

## Checklist
Run `python audit.py` to recompute finite bounds and directly enumerate a concrete 2+3 chunk policy over 6^5 streams. The executable checks direct omission avoidance (equivalent to the stipulated probe policy), not any analog sensor, training run, or conjectured asymptotic constant.

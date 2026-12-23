# R148｜同样的单次误答率，独立重试和共故障给出不同的存储边界
## Fixed read interface
Use the R146–147 balanced tree: one address per nonroot node of a complete
depth-h binary tree, true leaf L, marked payload positions the h nodes on its
path. A,B are independent uniform bit streams across addresses, independent
of L (lower bounds use uniform L, uppers work for each leaf).
Before sealing payload M, a paid attempt names a real node and obtains a noisy
answer about whether it is on L's path. Must choose before seeing each answer.
Late decoder learns actual L/marking and wants the marked bits of one stream,
receiving only the other's marked bits through h separately costed ordinary
reads, no raw replay or other mode's ticket. Score pooled Hamming mean across
the path, not pointwise error. Archive encoder uses its preseal transcript;
question policy is independent of payload. Addresses, independent
randomness, timers and protocol metadata are not zero-cost hardware.
We distinguish payload bits from path/control metadata explicitly.

In **fresh** channel each attempt flips the true membership bit independently
with probability p∈(0,1/2), including repeats at the same node. In **jammed**
channel draw F once per session with P(F)=2p. If F=0 every membership reply
is true. If F=1 draw one independent fair S and return S to **all** attempts,
on every addressed node. Thus for every prespecified address (and every true
leaf) the one-call marginal is exactly BSC(p); conditional histories can
and do differ. Independent sessions are not an entitlement to fresh
same-leaf probes in this experiment. This is an explicit shared fault, not
a characterization of all per-address permanent noise.

## Fresh answer model: linear-call robust walk
Amplify a membership check by an odd r repeats and majority, r chosen to
make error ≤1/8 (Hoeffding gives r=O((1−2p)^−2)). This primitive costs r
paid attempts each time. Maintain a current node, starting at root.
- At root use only the right-child check to choose the next child:
  being on the root is structural knowledge, not a paid oracle result.
- At an ordinary nonroot node check whether the current node lies on
  the path. If negative, backtrack one edge; if positive, check membership
  of its right child to choose a downward child.
- At a leaf allow a virtual confirmation chain. At each chain node (including
  the leaf), check membership of the **same actual leaf address**. A positive
  reply advances the confirmation counter, a negative reply backs up one
  confirmation (or returns to the tree parent if already at leaf depth).
  There is no sensor at a virtual address and no free success flag.

Use T steps, at most 2rT attempts. On the infinite augmented tree define
potential J=2 depth(LCA(current,true augmented path))−depth(current).
J starts at 0; at each step an edge toward the true path advances J by one,
otherwise decreases by one. At a correct prefix one or two amplified checks
are sufficient for that upward-in-potential move; their noises are fresh,
hence probability at least (7/8)^2=49/64 conditional on all history.
At wrong prefix, a correct negative check backtracks with probability≥7/8.
At true confirmation chain one correct check suffices. An off-target
node cannot have J≥h, so J_T≥h guarantees reaching the true leaf/chain.
The progress indicators dominate iid Bernoulli(49/64) in lower tails
by iterative conditional moment bounds (or conditional uniform coupling).
For T≥4h, failure cutoff in their proportion ≤5/8. Hoeffding yields
    Pr[J_T<h] ≤ exp(−2T(49/64−5/8)^2) ≤ exp(−T/32).
Take T≥max(4h,32 ln(1/δ)). Truncate current node at leaf (or extend
an incomplete prefix deterministically), and store its h parity bits.
If retaining guessed leaf ID explicitly (h metadata bits), decoder can
compare it to actual leaf and guess independently on unretained positions;
success risk 0 and failed-route risk ≤1/2, for any fixed payload. Even
without comparing IDs, a simple depth-indexed output gives worst failure
risk ≤1, so total ≤δ. This proves O((h+ln(1/δ))/(1−2p)^2) paid attempts
with O(h) archive/metadata and fixed scoped pooled D (δ≤D).
No exact zero-error inference from a finite full-support fresh BSC is
claimed.

Current node index uses O(h) controller bits, virtual depth log T, vote and
step counters O(log r+log T); ordinary prefix order and branch labels
must be available. Addresses cost up to ceil(log₂ m) per attempt if sent
explicitly, even for repeated leaf check unless amortized by a protocol
that acknowledges it. Storing an h-bit guessed ID here does not make it
a free payload hint. Static plans can preinstall addresses; thus equal
membership attempt caps do not imply equal physical communications or
time, and this is not an energy bound.

### Lower under same clock, including arbitrary binary-query policies
A truthful static membership plan can simulate the noisy static plan by
adding independent artificial noise, so the R147 static lower at equal
attempt cap (allowing fewer distinct addresses) also bounds fresh static.
Thus at fixed p,D the fresh adaptive linear-call schedule beats static
exponentially in payload retention. For any adaptive binary-reply strategy
with cap K, there are at most 2^K padded transcripts (conditional on
fixed independent coins). With noisy replies the conditional leaf need
not be uniform, but
    P(L=ℓ|T=t) ≤ 1/(2^h P(T=t))
since prior leaf uniform and P(T=t|L=ℓ)≤1.
At depth d a node contains at most 2^(h−d) leaves. Consequently the R147
conditional Cauchy/RD calculation applies with the above posterior mass
bound: expected improvement at depth d is bounded by
    sqrt(ln2 B_arch·2^K/2)·2^(−d/2).
Indeed with a genie supplying the opposite full stream, reconstruct
each bit at its actual posterior-average error by synthetic compatible
leaf simulation (conditional on t and path containing the node); binary
entropy gives sum of its squared improvements ≤ln2 B_arch/2, and then
sum over t of sqrt(P(t))≤2^(K/2). As before the first q depths contribute
at most q/2 and the geometric tail is ∝2^(−q/2). For fixed D<1/2,
    B_arch ≥ c·2^((1−2D)h−K), for (1−2D)h≥2,
with the same absolute c as R147. In particular O(h) archive demands
K≥(1−2D)h−O(log h) even when noise is absent. This is a hard binary
transcript lower, not a claim of optimum scaling in the additional
parameter p→1/2. A full true-leaf genie also forces B_arch≥h r(D)
from h independent requested payload signs.

## Jammed channel: exponential impossibility and matching fallback
Condition on F=1 and S. Every preseal transcript even of a fully
adaptive strategy, repeated or exhaustive probes, is then independent
of true L. Giving the state F,S to both sides does not restore leaf
information. Unconditional pooled error ≤D implies conditional jammed
error ≤D/(2p). If D<p this is below half; applying the no-probe pooled
lower gives, with h r(D) baseline,
    B_arch = Ω_{p,D}( h + 2^((1−D/p)h) ).
Zero-extra-information lower conditional on F=1 is not a statistical
assertion about detecting that jam: even if the controller recognizes
incompatible answers, the lost path witness is unavailable. It cannot
re-query a fresh fault-free session unless such a matched-state reset is
separately specified and counted.

Matching deterministic strategy up to order at D<p: follow reported
right-child answers for h attempts to choose a guessed leaf, even in
a jam. Store parities on that path and on **all nodes of depth ≤
ceil((1−D/p)h)**. Correct route in honest sessions gives zero error.
In jammed sessions at least that universal prefix is exact, and other
uncovered target bits are fairly guessed by using the known final leaf
and the stored guessed-leaf ID. Conditional risk ≤(h−prefix)/(2h),
unconditional ≤D. Count ≤h+2^(ceil((1−D/p)h)+1)−2 payload bits plus
h path metadata (the two sets may overlap). For p≤D<1/2 the universal
prefix is unnecessary, and optimal order is Θ_D(h) (h-bit route upper,
h r(D) genie lower). Thus identical one-query marginals support
polynomial vs exponential retention under an actual positive pooled error
constraint in the same original tree. The jammed fixture uses a deliberately
simple globally shared fault; it does not assert the same impossibility for
independent per-address latches or impose inconsistent tree membership
as a true latent path. Query **addresses** are all legal, but corrupted
histories need not look like any path, as in any noisy channel.

## Audit and safety of extrapolation
At h32,p=1/4,D=1/8, five repeats give 53/512 error; T=128 suffices
with δ=1/8 and at most 1,280 attempts (h ordinary paid late reads
separate), fresh adaptive payload ≤32 plus ≤32 guessed-path metadata.
R147's exact-oracle static lower at K=1280 gives ≥749 payload bits
by its simple rational constants, even allowing read simulation.
Jammed gives ≥3,745 (any K) vs a fallback ≤131,102 payload bits.
These are finite certified comparisons, not exact optimums or measured
bandwidth. Exact small-state replay enumerates all small leaves and
potential transitions with true fresh majority error; different root
and same-root repeats must be logged separately in future evidence.
No model, physical sensor, real I/Q, training or outward work was run.

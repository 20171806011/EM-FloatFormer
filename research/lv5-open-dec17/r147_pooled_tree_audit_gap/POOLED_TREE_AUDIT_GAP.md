# R147｜同样都是总体错误率，自适应早测何时仍能把指数存储降到线性？
## Original hierarchy, not padded
Full binary tree of depth h, with m=2^(h+1)−2 payload addresses, one per
nonroot node. A candidate mask is exactly the h addresses on one leaf path.
A and B are independent uniform bit streams over the m addresses. Before
sealing a common archive of at most B_arch bits, buy up to K exact membership
answers, one node i queried at a time, returning 1[i lies on path]. Selector
sees no payload for these choices. In a static schedule all positions queried
are fixed before replies; random plans can be chosen independently of the leaf
and payload. In an adaptive schedule choose next node using earlier membership
answers. In either case the archive encoder receives its **actual** queried
answers and payload, but not the true leaf beyond this. Decisions and payload
archives can be arbitrary nonlinear; archive can use independent coins.
After seal mode A wants the h marked bits of A and receives exactly the h B
bits on that path and its true ID; vice versa for mode B. No access to the
other mode's side ticket, original off-path payload or unmetered range probes.

Score **pooled mean Hamming error over the h marked positions**, always using
the original balanced path, NO extra common anchors and NO per-level accuracy
promise. Lower bounds allow the leaf uniform and score the expected error
of one fixed mode (worst-mode or worst-leaf contracts only strengthen them).
For uppers the same error holds for every leaf in each mode, for uniform
payload and in the simple routing constructions even under arbitrary
fixed payload if guesses use independent fair coins. There is no
adversarial access to private coins. Fixed D∈[0,1/2) is the allowed pooled
error. The budget is a fixed padded payload register with no free length channel.
We count max archive payload bits over transcripts, not mean length,
tree installation, phase work or addresses in that number.

## Matching static resource order and adaptive improvement
Let τ=(1−2D)h. For fixed D<1/2 the optimal static payload archive is
    Θ_D( h + 2^τ/(K+1) ),
uniformly over K (repeated queries do not help). At K=h, adaptive probes
give Θ_D(h) instead. This is a true exponential-vs-linear separation for
fixed positive pooled Hamming loss even when decoder can ignore some depths.
To get linear storage with static membership a necessary order of count
is Ω_D(2^τ/h); the construction shows that order is sufficient as well.
No claim of a sharp constant in the full finite pooled minimax frontier.

### Lower bound for arbitrary nonlinear static archives
Condition on independent coins (grant them to decoder for a lower), then
on the membership transcript T=t. Uniform leaf is uniform in its compatible
set C_t because inquiries depend only on the leaf. In the static case
the tested subtrees are laminar: a leaf's pattern of positive queries
is determined by the smallest queried subtree containing it (or none).
Hence #nonempty T≤K+1 for each coin realization, not 2^K.

Fix mode A and give full B to the converse verifier. For each node v
with P(v in path|t)>0, simulate the true decoder with a leaf sampled
conditional on t and containing v; the lawful B-path bits are known to the
verifier. The decoder's error at v conditional on such a leaf is reproducible:
leaf is independent of raw payload and M conditioned on t and the coins.
Use a best bit estimate from (M,B,t) for each v to obtain errors
d_{t,v}≤1/2 no larger than those actual conditional errors. Define
g_{t,v}=1/2−d_{t,v}≥0. This gives simultaneous information demands on one
archive, even though the simulated leaves can differ with v. These are
proof-only conditional estimators, no extra purchased tickets.
By binary reconstruction entropy for the m independent payload signs,
and r(d)=1−h₂(d)≥(2/ln2)(1/2−d)^2 (binary KL curvature),
    B_arch ≥ Σ_v r(d_{t,v}) ≥ (2/ln2) Σ_v g_{t,v}².
Include only compatible nodes; on an incompatible node the best estimate
can be assigned d=.5. For every t, M occupies at most B_arch bits and
B,t are independent of A. The argument does not limit encoding to parity,
linear maps, independent lanes, or any deterministic compression. It is
also valid with independent random encoders by conditioning on all seeds
or providing these seeds to the estimate.

At depth d the conditional weights w_{t,v}=P(v in path|t) sum to one,
and w_max≤2^{h−d}/|C_t|. Cauchy–Schwarz then bounds the mean conditional
improvement at that depth by
    (ln2 B_arch/2)^(1/2) (2^{h−d}/|C_t|)^(1/2).
Average over t using P(T=t)=|C_t|/2^h and Σ_t sqrt(P(t))≤sqrt(K+1).
This yields at depth d improvement ≤
    sqrt(ln2 B_arch(K+1)/2) · 2^(−d/2).
The inequality is uniform over the fixed random plan, so average its seeds.
Adding the trivial .5 improvement at each of the first q depths and
the geometric tail gives, for every integer 0≤q≤h,
    (1/2−D)h ≤ q/2
          + sqrt(ln2 B_arch(K+1)/2) · 2^(−q/2)/(sqrt(2)−1).
This is the finite-depth quantitative converse. For τ≥2 take
q=floor(τ)−1; the left improvement minus q/2 is at least .5,
and q≥τ−2, giving
    B_arch ≥ [(sqrt(2)−1)^2/(8 ln2)]· 2^τ/(K+1).
Independently even a genie supplying full leaf and B before encoding
cannot remove the h fair requested bits, so B_arch≥h·r(D) by entropy
and Jensen averaged over leaves. This second genie bound holds also for
adaptive schedules and gives the linear term, with constants allowed
to depend on the fixed D. No assertion of uniform constants when D→1/2
with h such that τ stays bounded.

### Upper under exactly the same ordinary measurements
Let a=min(h,floor(log₂(K+1))), q=ceil(τ). In the static plan query all
right-child nodes through depth a (cost 2^a−1≤K). This reveals the
first a steps on path without feedback. Store parity A_v xor B_v on the
union of compatible path nodes of depth ≤q only. If q≤a width is q;
otherwise width a+2^(q−a+1)−2. Give exact requested signs on these
q levels, output data-free guesses for remaining h−q levels. The resulting
expected pooled risk is (h−q)/(2h)≤D for every leaf. This is
O(h+2^τ/(K+1)), and no distribution beyond the declared scoring is
used by this simple archive. With K=h, an adaptive schedule queries
the right child of the current prefix and follows the reply; retain only
q discovered parities, O(h) bits. It can stop after q membership probes
for this strategy (or still buy at most h). With full path known and
adequate buffering, an ordinary binary lossy code of its h parity
bits can instead approach h·r(D) archive bits as h grows. The current
result requires only the simple finite routing upper; any nontrivial
block-code construction/storage is separately priced.

### Address and working-state accounting
This is a comparison at the same **membership-call cap**, not a claim of
equal address data traffic or execution time. Each explicit remote request
can need ceil(log₂ m) address bits, plus its reply and provenance.
A static installed list need not be resent if shared with the oracle;
an adaptive installed rule can evolve a prefix using one child-response
bit per level, but a remote oracle without the rule/state still needs
the actual request description. If oracle and controller both agree on
the adaptive rule, a cursor of at most h+1 bits identifies its active
prefix; archive encoder needs that prefix/metadata for storage order and
path hits. Static list addresses may cost O(K log m) installed bits and
K scratch reply bits, reducible to known prefix in the exhibited plan.
Explicit q truncation can stream parities on retained addresses, with
known order/position counting and final payload archive separate.
No unpriced mutable raw-history cache, no zero-latency oracle and no claim
of minimum arithmetic. If the addresses are themselves scarce, compare
their separately metered ledger; this proof requires lawful mobility
within the known tree, before the seal.

At h=32,K=32,D=1/8, choose q=23 in the finite converse, using
(sqrt(2)−1)^2>4/25 and ln2<7/10. This certifies ≥29,052 bits for static
regardless of its nonlinear encoding; explicit static upper is 1,048,579;
adaptive explicit upper is 24. These are bounds, not the exact finite
static optimum. The large tree instance was not stored or measured:
only arithmetic is checked, plus an independent small exact posterior
replay for representative nonlinear encoders. At D=0 this gives the
same order as R146's exact support-union result; at D>0 it genuinely
integrates error across marked *depths* rather than imposing old pointwise
accuracy. The added-anchor countercontrol of R146 still lies outside
this law. An arbitrary imbalanced hierarchy or freedom to range-probe can
invalidate the laminar/weight structure and is not covered.

Replay `python3 audit.py | cmp - audit.json`. No I/Q, model or field probe
was run; this is an exact finite stochastic information benchmark.

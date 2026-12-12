# The finite experiment and the exact merger test

## 1. Old information, public history and allowed tests

Let $H$ be a finite nonempty set of old histories legitimately known when a deterministic encoder $E:H\to M$ writes one name. The history itself is then gone. Each realized name must serve every history in its fibre. The common calibrated model is known; the realized $h$ is not revealed. Full recall of the **subsequent** public path is allowed, but no replay of the old data. Only names crossing this one cut are charged; neither program size nor post-cut work space is priced.

A finite public tree has the same shape and labels for all $h$. At every node $v$ the controller may stop. At internal nodes it can instead choose $a$, pay $c_{va}\ge0$, and see $o$ with probability $q_h(v,a,o)>0$, summing to one over receipts. Its next node is $vao$. Actions and receipts are public in the continuation. At a leaf it must stop. The calibrated laws are the ones under the specified actions, not laws estimated by conditioning on an unrelated policy's selections. All legal actions here are common and public. A hidden witness test at stopping is not an unannounced ban on purchasing.

At stop $v$ a bit has conditional mean $p_h(v)\in[0,1]$. Returning $x$ incurs expected Brier loss $(1-p)x^2+p(1-x)^2$. There is no other running loss except purchases. A stop also requires outputting a member of a nonempty set $W_h(v)$ of accepted certificates; this is a hard, separate requirement, not a penalty with a finite exchange rate. The independent verifier can retain sealed records, but does not give a validity signal to the controller. Certificates do not change the score, branch probabilities or future menus. The bit can concern the evolving state, so stopping at different nodes need not score the same random variable. The [packet construction](REFERENCE.md) uses a single immutable bit throughout.

The benchmark sees $h$ but otherwise has the same permissions. Its expected cost is evaluated separately for each history. We require an admissible common policy attaining every individual minimum. The rule can depend on the written name, start node, quote and subsequent public path. It must choose an action **before** knowing the resulting receipt. It cannot be selected separately for hidden members of the same name.

**Test quantifiers.** The encoder is fixed before all of these choices. For each test an evaluator may:

- specify a public node $v$ as a start, using its conditional experiment for each $h$. This can be understood as prescribing the earlier actions and evaluating conditional on the indicated receipts, ignoring sunk prefix costs. Full support makes every such conditional meaningful. The controller cannot command nature to emit a selected receipt;
- post an entire public deterministic price schedule on the subtree, independently variable by node and action. Prices supply no hidden information. No cap, subsidy, intertemporal budget or external price process is implicit.

There must be one policy per name and test, for all histories in that name. Forcing a start below a normally bypassed action and setting different prices after different receipts are genuine additional testing powers.

## 2. The signature

Write $R_h(v)=p_h(v)(1-p_h(v))$. Completing the square gives excess $(x-p_h(v))^2$ at stop. Let the optimal expected cost be $R_h(v)-F_h(v;c)$; $F$ is saving relative to stopping. At leaves it is zero. At an internal node, suppressing $h,v$, put

$$
D_a(c)=R-\sum_o q_{ao}\big(R_{ao}-F_{ao}(c)\big),\qquad
F(c)=\max\{0,\max_a(D_a(c)-c_a)\}.
$$

Here $F_{ao}(c)$ uses only the descendant prices. Individual minima are attained by backwards induction: each stop has at least one legal certificate, and each chosen action has one continuation per observed receipt. Any policy's charge is at least this minimum. In particular a policy attaining the minimum must choose an optimal first move, even if there are ties.

Let $U_v=F_v(0)$ be the free-continuation saving and write

$$
A_{va}=R_v-\sum_o q_{vao}(R_{vao}-U_{vao}),\qquad
B_{va}=[A_{va}]_+,\qquad
G_{vao}=\begin{cases}
q_{vao}, & B_{va}>0,\ U_{vao}>0,\\
0, &\text{otherwise}.
\end{cases}
$$

All terms have a history index. The economic signature $\sigma_h$ is the **labelled tree** of $p_h(v)$, $B_{h,va}$ and $G_{h,vao}$. There is no quotient by permutations of actions or receipts. The maximum of $0$ and the $B_{va}$ is $U_v$. The zeros in $G$ are suppressed coordinates; they are not impossible receipts, and the retained weights need not sum to one. Suppressed probabilities may still affect the aggregate $B$.

### Exact theorem

A set $S\subseteq H$ can use one name in every allowed test iff

1. $\sigma_h=\sigma_k$ for every $h,k\in S$;
2. $\bigcap_{h\in S}W_h(v)\ne\varnothing$ at **each** public node $v$.

Only nonempty groups matter. With trivial certificates, one name per distinct signature is necessary and sufficient. More precisely any other invariant whose equality guarantees common exact decisions for these tests must refine this equivalence. This is a coarsest partition, not a claim of coordinate-by-coordinate algebraic independence or the shortest serialization. With certificates the correct object is a family of serviceable sets, described in [the cover proof](WITNESSES.md).

## 3. Sufficiency: compiling an action and a report

Nonnegative prices imply $0\le F_v(c)\le U_v\le R_v$. The first inequality uses the option to stop; the last uses nonnegative total costs. Thus $D_a(c)\le A_a$. At every node the following clipped net bids are recovered exactly from the signature:

$$
[D_a(c)-c_a]_+
=\left[B_a-\sum_o G_{ao}\big(U_{ao}-F_{ao}(c)\big)-c_a\right]_+ .
$$

If $A_a\le0$, both sides are zero at every allowed price. If $A_a>0$, substitute the expression for $D$; omitted children with $U_{ao}=0$ have $F_{ao}(c)=0$. This is why neither strict activity test may be replaced with a blanket weight requirement.

By induction the signature computes all optimal savings. If the best clipped bid is zero, **stop**, even if some purchases tie and others are strictly worse in different histories. Otherwise choose a fixed first action attaining the positive maximum, and use the same rule after the actual receipt. Ties between positive maximizers are immaterial. At stop use the common forecast and a certificate from the entire intersection there. This is an executable strategy, not an identity between values achieved by different hidden-history policies.

Private randomized policies cannot rescue a failure of exactness: for any fixed test condition on a private tape independent of the plant. Expected excess is nonnegative for each history; zero excess and almost-sure validity on a finite group give a deterministic realization attaining all minima. This observation does not identify randomized and deterministic **positive** regret.

## 4. Necessity: force a stop, then perturb one child

A root price of 1 on every action forces a strict stop: stopping costs at most $1/4$ and future costs are nonnegative. Testing each start forces equality of the labelled forecasts by strict propriety and one **jointly legal** witness at each node.

Fix two histories $h,k$ in a candidate group and action $a$ at one tested start. For any fixed descendant quote $c$, isolate $a$ by pricing the other root actions at 1. Vary its own price $x\ge0$. If $x<[D_a(c)]_+$, buying $a$ is strictly required; if $x>[D_a(c)]_+$, stopping is strictly required. At equality the action may tie (if the raw bid is zero or positive), or may be strictly inferior (if the raw bid is negative). The proof uses only **strict** tests. Unequal clipped thresholds give opposite strict choices at their midpoint, so all clipped thresholds agree. Free descendants give equality of $B_a$ and hence of $U$ at every tested start.

Suppose now $B_a>0$ and $U_{ao}>0$. With all other descendant prices zero, raise every immediate purchase price at the single child $vao$ by

$$
t=\tfrac12\min(B_a,U_{ao}) .
$$

At that child the free saving becomes $\max(0,U_{ao}-t)=U_{ao}-t$: all purchases lost the same amount, and stopping was untouched. The parent's threshold for $a$ becomes $B_a-q_{ao}t$, still strictly positive since $q_{ao}\le1$ and $t<B_a$. A difference of the two probabilities now gives opposite strict choices at the midpoint. Thus the stored $G$ entries agree. If $B_a=0$ or $U_{ao}=0$ there is no such positive perturbation, exactly as sufficiency predicts.

### A finite battery rather than a continuum

For every forced start, test the expensive stop. For each ordered pair $h,k$ and each action, test one threshold midpoint with free descendants. For each receipt test a second kind of midpoint after the above single-child perturbation, using the first history's $B,U$ to set $t$ and the **actual clipped thresholds** in both models to set the midpoint. Inactive tests may have $t=0$. If initial free thresholds or child values disagree, their own earlier tests already suffice. At most

$$
\sum_v \left(1+|H|^2\sum_{a\text{ at }v}(1+|O_{va}|)\right)
$$

tests suffice, taking the inner sum empty at leaves. Test outcomes must be feasible for the whole candidate group, particularly for witness intersections. The quotes depend on the calibrated candidate family, not on which history was realized. Equivalently build the entire battery once before evaluating any proposed partition. The proof above works with exactly those tests; the converse is immediate. This is an exact model-based certificate, not a finite-sample estimator.

## 5. What composes, and what does not

Place two equivalent **continuation subtrees** into the same slot of a fixed earlier decision node. The earlier conditional forecast, receipt law and verifier stay fixed. Equal child signatures give equal optimal costs at free prices and equal child $U$, hence equal parent $B,G$ and the same full parent signature. Equality of the accepted certificate tables per history also passes through the parent. Iterate for a longer fixed prefix. This applies to legal combinations of conditional experiments; if a fixed-truth model imposes additional calibration identities, those identities must still hold.

The direction matters. Changing what is possible **after** a formerly terminal receipt can turn a zero $U$ into a positive one. [Appending a reference](REFERENCE.md) exhibits this failure of right extension and characterizes when the full old law is recovered.

Two restrictions also explain why this is not an unconditional minimum-memory law:

- Without forced starts, take a root with a known zero target and an optional purchase leading to one of two different uncertain target forecasts depending on history. When scored on the evolving target, stopping at the root wins for every nonnegative price. A forced child test would separate the histories.
- With only uniform second-stage prices, let a first action give a tag independent of a fair target but with history-dependent law; every tag permits the same perfect second read. Since every child's saving is the same, the first threshold cannot detect the tag law. A separately priced child can.

For a **report-only** family of forced public nodes, with no purchase options inside the tests, the criterion reduces to conditional forecast equality plus common verification. Applying such tests to a passive tagged filter gives the merger criterion of [the conditional certificate](https://github.com/20171806011/EM-FloatFormer/blob/5b39dfc9f7dd18b6eacc229d279fc1a75d8067c2/research/causal-freshness-depth/README.md). Its infinite-word depth bound uses extra homogeneous linear structure and is not asserted here. For a fixed experiment, the strategy requirement is ordinary common optimality; quantifying it over the stated price tests is what allows the explicit signature.

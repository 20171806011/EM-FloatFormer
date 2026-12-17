# A global corruption budget changes what a repeat read is worth

We extend the [late-query coordinate model](https://github.com/20171806011/EM-FloatFormer/blob/6001c4b2a9cb563e28204fef00837619d1774658/research/dec07_many_read_parity/README.md): encode x∈F₂ⁿ into a fixed-length cache, then reveal any parity query. Each read requests an original coordinate, with rereads allowed. The whole query execution can contain at most e unmarked bit flips and s marked erasures. An erased read consumes a read and emits a distinct symbol. Cache and query are exact. Demand deterministic zero error on every allowed transcript, not a stochastic guarantee.

## Result 1: any robust adaptive reader implies a shorter clean reader

Write C₀(n,k) and Cₑ,ₛ(n,k) for best cache lengths with at most k reads. Then

> C₀(n, max(k−2e−s,0)) ≤ Cₑ,ₛ(n,k) ≤ C₀(n, floor(k/(2e+s+1))).

The lower bound is not merely a distance bound for fixed read schedules: it holds even when the next coordinate depends on every previous response. Let p=max(k−2e−s,0). Fix a cache message and a query. Suppose two possible states follow the same truthful path up to p reads or an earlier leaf. At the cutoff the same tree node has at most 2e+s reads left. Follow a common artificial suffix: use up to s marked erasures first; each time the two truth values later disagree, choose the other world's answer in one world and charge just that world, sharing the charge so neither exceeds e. There are at most 2e such positions. Identical emitted answers force identical future actions and the same leaf, so the two target answers must be equal. In the clean truncated protocol, label each reachable cutoff by that unique target (arbitrary labels at unreachable cutoffs). This constructs a clean p-read protocol with the same cache. The upper bound repeats each required clean read 2e+s+1 times and takes the nonerased majority; the global corruption limit also bounds every individual block.

In particular, **k≤2e+s requires caching all n bits**. At the first useful budget, **k=2e+s+1**, the exact optimum drops to **n−floor(log₂(n+1))** by the [one-read theorem](https://github.com/20171806011/EM-FloatFormer/blob/7333bab32bfa52564f32ad68f77cd810bd959254/research/dec07_one_read_parity/README.md). No tighter general conversion for higher k is asserted. This conclusion does not require prior assumptions on whether the nonlinear cache induces affine cells.

## Result 2: sharp zero-cache adaptive advantage

For n≥1 and no cache, all parities can be answered with an exact worst-case budget of **(e+1)n+e+s** adaptive coordinate requests. With a fixed post-query schedule the exact threshold is **(2e+s+1)n**. For n=1,023, one possible flip and no erasures, that is 2,047 vs 3,069. Both full-memory and partial-memory models count every reread; this theorem assumes the global budget holds for distinct read attempts, not that replaying a stored corrupt token creates another physical observation.

**Adaptive construction.** Get e+1 nonerased replies per coordinate in the requested mask, retrying marked erasures. For coordinate i let mᵢ be the smaller of its two report counts and m=Σmᵢ. Every compatible candidate uses at least m flips. Choosing the minority value at i (either value if tied) requires at least (e+1−mᵢ)+(m−mᵢ) flips. If both polarities at i are feasible, this is ≤e, hence 2mᵢ>m. At most one coordinate can have this property. Every resolved coordinate's value is its majority, since choosing all majorities has the globally minimal flip cost. If there is one unresolved coordinate, get e more nonerased replies there and take the majority over its 2e+1. At most s marked erasures are incurred in total. For an empty query, answer zero without reading.

**Adaptive lower bound.** It suffices to ask for full parity. Spend the s erasures first; correctness requires not terminating before those erasures, because no state has been excluded. Consider the remaining reader with no remaining erasures and at most e flips. Along any truthful path for x, every coordinate must be seen at least e+1 times: otherwise a state y differing only there can mimic the whole path using at most e flips. Let t be the first time all coordinates have reached e+1 observations on this path; t≥(e+1)n. The last coordinate to reach the threshold had only e observations at time t−1. Up to that point the flipped state y can mimic x with exactly e flips. From time t onward, follow y's truth. For any budget strictly below (e+1)n+e, there are at most e remaining observations, so x can mimic that suffix with at most e of its own flips. The identical adaptive transcript would have to answer opposite parities. This proves the lower bound.

**Fixed lower bound.** If any coordinate occurs at most 2e+s times, two states differing only there yield an indistinguishable common transcript by erasing up to s of its occurrences and splitting the remaining disagreements across the worlds. Sufficiency repeats each requested coordinate 2e+s+1 times. When e=s=0 the two read budgets coincide, as expected.

## Verification and relation to earlier work

Lean checks a ternary response tree with explicit flip costs and remaining erasure counts: the common adversarial suffix, truthful-prefix coupling, forced equal targets, repetition-majority arithmetic, the single ambiguous coordinate inequality and the last-threshold budget inequality. Global cutoff relabeling, counting the no-cache path's per-coordinate visits and applying the earlier cache theorem remain in the written proof; the exact read thresholds are also checked by a small independent minimax solver. No end-to-end formalization, claim of priority, Gaussian law, or measured hardware result is asserted. Related classical groundwork: [*Least adaptive optimal search with unreliable tests*](https://www.sciencedirect.com/science/article/pii/S0304397501001165) concerns Rényi–Ulam arbitrary questions; our measurements are restricted to repeated original coordinates. [Feige et al., *Computing with Noisy Information*](https://cadmo.ethz.ch/education/lectures/HS18/SAADS/papers/computing_noisy_information.pdf) addresses stochastic noisy decision trees; the global adversarial budget is different.

```bash
# Lean 4.19.0; Python 3.12
lean --trust=0 -DwarningAsError=true Corruption.lean > /tmp/corruption-lean.log
cmp lean.log /tmp/corruption-lean.log
python check.py > /tmp/corruption-checks.json
cmp checks.json /tmp/corruption-checks.json
```

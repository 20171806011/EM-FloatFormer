# Exact cache cost when later evidence can invalidate a winner

The preceding [two-window experiment](https://github.com/20171806011/EM-FloatFormer/blob/274cdd6dd73b19f0ecd0a23b8a3f1213bc942858/research/dec09_brams_localizer_holdout/README.md) keeps just one winning tile and its label per half. What if a later observation does not tell us the replacement, only that one candidate should be excluded? This is a different operation from simply writing a known new value into the cache. For two groups of 32 tiles, this bounded model needs **12 bits without exclusions, 24 bits with one possible exclusion, and 36 bits with at most two**. Even if only one group receives an exclusion in a run, a query-blind 16-bit cache cannot guarantee correct fallback for both groups.

## Model and statement

There are q disjoint groups. Each group has m distinct indices, an arbitrary strict ranking, and a label from an alphabet of size L attached to every index. The q rankings and labels can vary independently. The encoder sees all of them and sends one fixed-length deterministic cache. The decoder later receives a group index and a forbidden set S of at most k indices, where 0 ≤ k < m; any such query is legal. It must return both the index and the label of the best remaining candidate under the original ranking. It is not allowed another read of that ranking, and the exclusion does not supply a new score or label. This is exact worst-case recovery, not average accuracy nor proof that a ranked candidate corresponds to a physical event. Allowing randomized decoding with zero error does not merge incompatible states.

For one group, the number of distinct observable response signatures is

`N = m(m-1)…(m-k) · L^(k+1)`.

For q groups the optimal fixed cache length is `ceil(log2(N^q))`.

## Proof

The first k+1 ordered and labeled entries suffice: at least one survives a mask of size at most k, and no later entry outranks a survivor. Every allowed top prefix occurs (rank remaining distinct indices after it, with arbitrary labels). To see the lower bound, take different prefixes, and compare their first position of disagreement. Earlier ordered index/label entries agree. Choose the legal mask consisting of just these earlier indices, length at most k; exactly the two different entries are now returned. This works even if the disagreement is only a label at the same index. Therefore two different prefixes cannot share a cache word. For q groups, different tuples already disagree in one group, and the query need only act on that group. Enumerate prefix tuples to attain the bound. The calculation is over answer equivalence classes, not over all complete rankings.

For 32 tiles with two labels, the counts per group are 64 (k=0), 3,968 (k=1), and 238,080 (k=2). The toy design currently packs 6 bits per stored tile+label per group, so storing exactly the first k+1 entries via simple concatenation attains each of the two-group bit totals above. Alternatively a second physical read might recover a missing fallback, but this theorem does not price that observation.

## How to test it without moving the goalposts

Show each method the same recording before the question, cache the same query set and budgets, then provide only an invalidation set (no true replacement label or index). Include masks that remove the best so far; always count unedited facts and citations as correct, not merely unchanged. A genuine waveform change can also reorder several entries or create an unseen candidate; that is outside this exact model. A smaller cache may work for restricted signal distributions or may abstain. If the question permits abstention, score coverage separately rather than counting abstention as an answer.

## Verification

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true Retraction.lean | cmp - lean-axioms.txt
```

Ran Python exhaustive signatures for 45 small parameter settings, 8,666 prefixes (L=1/2/3, m≤6, k≤2), and Lean 4.19 kernel on six statements, including general recovery/identifiability of any distinct-index prefix with binary labels under all smaller masks and exact 12/24/36 bit inequalities. Enumeration counts, q-product and optimal fixed-length coding are written proof; the full communication theorem is not mechanized end to end. This is a formal rank model motivated by prior real-background work, not a new RF or language-model measurement.

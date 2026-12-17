# A sharp round–energy tradeoff for resetting common bias

In the [same registered-sign model](https://github.com/20171806011/EM-FloatFormer/commit/a5c8f6cf4faf5654b988f2119d2e28a620aa07e0), a shot with signed drive vector $t$ observes $y_i=s_i t_i+z+u_i$, with the same hidden word $s\in\{\pm1\}^n$ throughout, shared offset $|z|\le b$ reset arbitrarily each shot, and independent hard errors $|u_i|\le1$. Amplitude and energy are normalized by the common local error radius and gain respectively. Put $T=1+b$, where $0<b\le1$. Cost is the worst-path sum of absolute drives. The integer $d\ge1$ permits at most $d+1$ shots total. The proofs permit arbitrary real, signed, history-dependent drives and stopping within that cap.

**Result.** The optimal cost infimum is $n+\Theta_{b,d}(n^{1/(d+1)})$ for fixed $b,d$. This matches the exponent for unrestricted amplitude designs, not just uniform first shots. With $O(\log n)$ shots the optimal excess is $\Theta_b(\log n)$ when the allowed cap includes $1+\lceil\log_2 n\rceil$ shots. More generally the logarithmic lower bound holds even with $n^\alpha$ shots for any fixed $\alpha<1$.

## Upper bound: batch quantiles on the ordered candidate words

Choose integer $j_r\ge1$ for follow-ups $1\le r\le d$; let $J=\prod_r j_r$. A uniform positive first drive $a=1+b/J+\epsilon$ gives a finite candidate set for each report. For each distinct compatible word select one compatible offset and sort by it. At a coordinate, a $-\to+$ flip at nondecreasing offset would move its center by more than 2, impossible with one common report. Any $+\to-$ flip requires an offset increase of at least $2(a-1)$. Each successive pair of distinct words thus uses at least this much of a span of length $2b$. There are at most $J$ candidates and their sign vectors form a chain with a single downward transition per changed coordinate.

At follow-up $r$, put $K=\prod_{u>r}j_u$. A chain with at most $j_r K$ possibilities is partitioned into consecutive blocks of size at most $K$ by cuts at $K,2K,\ldots$. At each occupied cut, take a coordinate that flips across it. Distinct cuts use disjoint coordinates since each coordinate flips at most once. Drive the at most $j_r-1$ selected coordinates simultaneously at amplitude $T+\epsilon$; leave all others dark. The raw sign of each selected report decodes its sign regardless of noise, so its sign comparison identifies which side of that cut contains the true word. The new set is one block, retaining at most $K$ candidates. Stop if one is left. Hence the infimum is at most
$$
n+\frac{nb}{\prod_r j_r}+(1+b)\sum_r(j_r-1).
$$
All displayed upper budgets are limits from above: choose strictly positive $\epsilon$ to implement a real protocol. Choosing all factors $j_r=\max(1,\lceil(nb/T)^{1/(d+1)}\rceil)$ proves the fixed-$d$ upper exponent. Binary factors and $d=\lceil\log_2 n\rceil$ give an excess at most $b+T\lceil\log_2 n\rceil$.

## Lower bound: splice a chain into the costly round without losing the unpaid cube

Suppose a correct policy has hard cost at most $n+R$. Use polarity-adjusted signs to reason about each shot's nonnegative magnitudes. Construct a **reference** transcript with $z=0$. An as-yet-unfixed axis of amplitude at most 1 reports zero and stays free. When the magnitude first exceeds 1, fix the axis to one sign and report its signed ideal; previously fixed axes may always report their current signed ideals. This maintains a whole cube on the unfixed signs. Correctness requires all $n$ axes to become fixed along this path, and the finite shot cap ensures the path ends. In particular $R>0$.

Select a round of this reference transcript at which $q\ge n/(d+1)$ axes first exceed 1, with $P$ axes already fixed before it. The individual first strong drives along the entire reference path already commit one baseline unit per axis. Therefore the sum of excesses $\delta_i=|t_i|-1$ on these $q$ axes, **plus** the cost of the weak unfixed axes in this same round, is at most $R$. Those current weak costs are not first strong costs on any axis. This counting is on the reference only; it does not assume the later drives will stay the same on the adversarial branch.

At exactly this round, change the reference report while keeping its preceding history. Let $c=\min(b,1/2)>0$. Freeze the $h$ weak unfixed axes with magnitude greater than $1-c$ to arbitrary signs; their reference cost implies $h\le 2R$, because $1-c\ge1/2$. Leave the other $m=n-P-q-h$ weak unfixed axes free. Of the $q$ strong axes, choose the $k=\min(q,\lfloor qc/R\rfloor)$ smallest $\delta_i$, whose sum is at most $c$ by the mean-of-smallest bound. On those axes keep the $k+1$ words of a singleton-flip chain, initially all $+$ in this shot's polarity and flipping one coordinate downward at a time. All other strong axes can be fixed. To make a shared report, begin at offset $-c$, then increment the offset by $2\delta_i$ at each flip. The offset remains in $[-c,c]$. On an unchanged coordinate the centers differ by at most $2c\le2$; across a flip of coordinate $i$ the offsets differ by at least $2\delta_i$ and at most $2c$, so the two centers again differ by at most 2. Finite intervals of radius 1 about such centers intersect. This defines one common report. On the $m$ free weak axes one may always report zero, since their magnitude is at most $1-c$; on fixed axes one can return their signed ideals, since $c\le1$. It is important that every chain word may be combined with **every** assignment of the $m$ independent signs. The new product candidate set shares one full transcript.

In each later shot revert to $z=0$. On the independent cube, freeze and charge each axis the first time its amplitude exceeds 1, and report zero otherwise. On the retained chain, let $p_r$ be the number of chain axes currently driven above 1. Their signs cut the contiguous chain into at most $p_r+1$ blocks; keep the largest block, for which all these signs are constant. Report their ideals and zero on the other chain axes. Fixed axes can still report their ideals. The report therefore preserves a contiguous chain times a cube. This construction is admissible at each step with an actual sign word and a resetting offset, and any resulting terminal path must have singleton chain and no free independent signs.

Before or at the changed report at least $P+q$ units have already been spent: the earlier first strong drives plus the current $q$ strong drives. The $m$ surviving cube axes will each cost at least one more unit, and on disjoint chain axes each later shot costs at least $p_r$ units. The budget thus forces
$$
\sum_r p_r\le (n+R)-(P+q)-m=R+h\le3R.
$$
Since a largest block retains at least the reciprocal of $p_r+1$ of the current chain, correctness forces $k+1\le\prod_r(p_r+1)$. Whichever round was changed, at most $d$ shots remain. Padding with zero counts $p_r=0$ (unit factors) if needed and taking the arithmetic–geometric mean gives $k+1\le (1+3R/d)^d$; separately $p+1\le2^p$ gives $k+1\le2^{3R}$.

For $R\ge c$, $k+1>qc/R\ge nc/((d+1)R)$. In particular every such budget obeys
$$
 R(1+3R/d)^d\ge \frac{nc}{d+1},\qquad R\,2^{3R}\ge \frac{nc}{d+1}.
$$
For $R<c$, $k=q$, so $n/(d+1)\le q<2^{3c}$. Fixed $d$ thus yields $R=\Omega_{b,d}(n^{1/(d+1)})$ for large $n$, and if $d+1\le n^\alpha$ with fixed $\alpha<1$ the exponential inequality yields $R=\Omega_{b,\alpha}(\log n)$. The proof is independent of rank-first, affine or systematic restrictions. It applies directly to deterministic policies, and to randomized policies with correctness and hard budgets required for each fixed seed. Neither expected cost nor unbounded shot count is treated.

## What was verified

`PilotRoundTradeoff.lean` checks 19 declarations in Lean 4.19.0. Over arbitrary common integer scales it verifies the strong-drive flip/offset gap law, the cumulative chain size obstruction, consecutive blocks and query representatives, interval-center bounds for the splice, weak cube and fixed reports, the two disjoint cost ledgers, and multiplicative and binary bounds for any sequence of one-step shrink inequalities. The sorted-set construction, reference/alternate policy transcript assembly, choice of smallest excesses, and the real-valued asymptotic inequalities are proved in the text, not end-to-end Lean. No circuit-energy, Gaussian-error, or temporal-persistence claim is made. The exact replay includes 2,869 shared chain–cube reports (32,356 compatible worlds), 18,942 largest-block adversary steps, and 37,088 complete three-follow-up quantile decodes (111,264 split steps).

```sh
lean --trust=0 -DwarningAsError=true PilotRoundTradeoff.lean > loop.actual
diff -u loop-audit.log loop.actual
python3 verify_round_tradeoff.py > replay.actual
diff -u loop-replay.tsv replay.actual
```

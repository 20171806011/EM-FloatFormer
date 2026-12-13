# How two pre opportunities compare with one post

Use the event notation and one-opportunity lower tables $p_t,q_t$ of [FRONTIER.md](FRONTIER.md). Work with totals: divide by 81 at depth four. Put $u=\lambda$. The following two minima are taken **separately**:

$$
81 W_4(2,0)=27+30u+6u^2,\qquad
81 W_4(0,1)=27+33u .
$$

The latter comes from $Q(R)=60$. To prove the former we give a finite certificate that applies to the full continuum of $u$, not just a rational grid.

## Polynomial certificate

Write $H(a,b,c)=(1-u)^2a+(1-u)ub+u^2c$, without a factor of two in the middle. All three basis functions are nonnegative on $[0,1]$. For a child-size triple $v$ put $m=\sum v_i$, $h=\max v_i$, and $S_v g=\sum_i g(v_i)$.

At depth two, two pre opportunities saturate. A depth-one child of mass $j$ has saturated total $(1-u)j+u\,d(j)$, with $d(j)=3\mathbf1_{j>0}$. Directing the root toward a child of largest mass gives the lower bound $H(m,S_v d+3h,3d(h))$. For all $v_i\le3$ this bounds $H(m,b_2(m),c_2(m))$, where

```text
b2 = 0 6 9 12 12 15 15 18 18 18
c2 = 0 9 9  9  9  9  9  9  9  9
```

The 64 checks amount to $b_2(m)\le S_v d+3h$ and $c_2(m)\le 3d(h)$. The [ledger](Ledger.lean) and [polynomial transfer](Bernstein.lean) formalize them.

At depth $t+1$ with two pre opportunities there are two lower strategies.

1. **Wait.** Keep the proposal; each child has two pre left. This gives $H(m,S_v b_t,S_v c_t)$.
2. **Direct.** Spend at the root toward a child of largest mass. Each child has one pre left, so the [one-opportunity bound](FRONTIER.md) gives $H(m,S_v p_t+3h,3p_t(h))$. This choice need not maximize the continuation; it suffices for a lower bound.

At $t=2$ take the rows

```text
b3 = 0 6 12 15 18 21 24 24 24 30 33 36 36 39 39 42 42 45 45 48 48 51 51 54 54 54 54 54
c3 = 0 9 18 18 18 18 18 18 18 27 27 27 27 27 27 27 27 27 27 27 27 27 27 27 27 27 27 27
```

For all 1,000 triples, **one of** the two routes dominates $(b_3(m),c_3(m))$ in both nonconstant slots. This is a disjunction of two pairs of inequalities, not an illegal assembly of the best coefficient of each strategy.

At $t=3$, $m=27$, the same check over the 406 ordered triples gives the pair $(84,63)$. In addition,

$$
\sum_i\max\{q_3(v_i),h\}\le60
\ \Longrightarrow\
 S_v p_3+3h\ge93,\quad 3p_3(h)\ge72.
$$

Only sorted triples $(4,7,16),(5,5,17),(5,6,16)$ meet the antecedent. Hence every event of size 27 has

$$
v_{2,0}(A)\ge H(27,84,63)=27+30u+6u^2 .
$$

If $Q(A)\le60$ it has the stronger bound $v_{2,0}(A)\ge H(27,93,72)=27+39u+6u^2$. The latter is a sufficient separation certificate, not claimed sharp. See [TwoLayers.lean](TwoLayers.lean).

## Attainment and the fixed-event reversal

For each block below, the one-pre column follows from its $P$ count. Compute the next two columns with the **exact** two-pre recursion: wait for all children to retain two opportunities, or pre-direct toward a child maximizing one-pre value.

| Block | One pre | Two pre, wait | Two pre, direct |
|---|---|---|---|
| $B_8$ | $8+4u$ | $8+8u+2u^2$ | $8+8u+2u^2$ |
| $B_{11}$ | $11+7u$ | $11+11u+5u^2$ | $11+14u+2u^2$ |
| $B'_{11}$ | $11+7u$ | $11+8u-u^2$ | $11+14u+2u^2$ |

For example, the child saturated totals of $B_{11}$ are $1+4u+4u^2,4+4u+u^2,6+3u$, and the child one-pre totals are $1+2u,4+2u,6+3u$. For $B'_{11}$ use $0,5+5u-u^2,6+3u$ and $0,5+4u,6+3u$ respectively. In both cases the highest one-pre value is $6+3u$. The direct column dominates wait, including at the endpoints.

At the root of both L and Twin, waiting yields $27+30u+6u^2$; directing gives $27+21u+6u^2$. Both events attain the two-pre minimum, and also the one-pre minimum. Their one-post values differ by $u/81$. In particular no function of just those two pre values and the common size, strength and depth can reconstruct the post value when $u>0$.

For $u>0$ every one-post minimizer has $Q(A)=60$. The stronger lower certificate therefore exceeds the two-pre minimum by at least $9u$ in total units. No event minimizes both. Yet their separate minimum probabilities differ by only $u(2u-1)/27$, exactly zero at $u=1/2$.

The two fixed tasks make the information-order issue explicit:

* Twin: $v_{0,1}-v_{2,0}=(27+37u)-(27+30u+6u^2)=u(7-6u)>0$.
* R: $v_{2,0}-v_{0,1}\ge(27+39u+6u^2)-(27+33u)=6u(1+u)>0$.

Thus the **same** two events reverse the ordering throughout $0<u\le1$. There is no need to vary the event with the strength. At zero both modes give the fair baseline. [TwoTrees.lean](TwoTrees.lean), [Twin.lean](Twin.lean) and [Replay.lean](Replay.lean) certify the inequalities, crossing and disjoint minimizers.

# When does a fresh, shared zero make feedback worth using?

A shot selects signed pilot half-gaps $a_i$ and reports one registered scalar per channel,
$$
y_i = s_i a_i + z + e_i.
$$
The unknown sign word is fixed for the run and every word is possible. The common offset can reset **arbitrarily between shots**, with hard radius $B$; the local errors have hard radius $\eta>0$. With equal gains, divide amplitudes by $\eta$, set $b=B/\eta$, and charge the sum of absolute normalized amplitudes over the realized branch. A policy must terminate correctly on every legal transcript. These are hard pilot **amplitude-cost** results in the repository's model, not squared amplitude, measured receiver energy, temporal drift or an average/Gaussian guarantee.

## Complete first-saving table

For $n\ge2$ the fixed infimum is $n(1+\min(b,1))$. The first dimension in which feedback strictly improves that infimum is:

| Reset radius ratio | First saving dimension |
|:--|--:|
| $b=0$ | none |
| $0<b\le1$ | $\lfloor 2/b\rfloor+3$ |
| $1<b<3/2$ | 5 |
| $3/2\le b\le\infty$ | 6 |

For $b=1/2,1/3,1/10$ this is 7, 9, 23. Equality at $(n-2)b=2$ is on the no-saving side, not on the saving side. The limiting fixed value is an infimum; in the no-saving band the adversarial argument forces an actual path **strictly above** it, including for arbitrary-depth policies. The $b>1$ rows use the [prior phase proof](https://github.com/20171806011/EM-FloatFormer/commit/22e5597ba09a1a7b799d116b75f10cbc9310df48); the small-radius result closes the interval left open by the [inverse-radius bound](https://github.com/20171806011/EM-FloatFormer/commit/a5c8f6cf4faf5654b988f2119d2e28a620aa07e0).

The proof keeps one common transcript. A full cube can collapse into a star of one-coordinate alternatives without paying for every lost corner of the cube. The proof charges this change of shape, not an assumed loss of an information bit per amplitude increment.

## Exact optimum with at most two shots: $0\le b\le1$, $n\ge2$

Write $T=1+b$. The worst-case infimum is
$$
E_2(n,b)=\min_{0\le k<n}\left(n+\frac{nb}{k+1}+kT\right).
$$
There is no assumption of a uniform, positive, or nonzero first shot in the lower bound. A common report for a singleton-flip chain forces every edge of that chain to be cut by the same final pilot. Conversely a single uniform first pilot limits the length of the possible-world chain; a final pilot can cut its disjoint flip groups simultaneously. The threshold above is already reached with two shots. This does **not** prove two shots are cost-optimal among arbitrary-depth policies above the threshold.

For example, $n=30,b=1/2$ gives an infimum of **38**, not 39 (the best value in the subclass limiting the first report to at most two words), versus the fixed infimum **45**. Reindex by $j=k+1$. The expression is $n-T+nb/j+jT$; its adjacent difference has the sign of $j(j+1)T-nb$. An interior minimizer satisfies
$$
(j-1)jT\le nb\le j(j+1)T,
$$
with endpoint truncation and ties allowed. For each fixed $b>0$, as $n$ grows this gives $E_2=n-T+2\sqrt{nbT}+O_b(n^{-1/2})$: put $x=\sqrt{nb/T}$; the gap for a nearest feasible integer $j$ above the unrestricted minimum is $T(j-x)^2/j$. This asymptotic is specific to the two-shot optimum. The two-word comparison follows from the chain lower bound: any first pilot allowing at most two words must have at most one weak or chain coordinate in the adversarial chain; at this parameter point the smallest qualifying lower cost occurs for one strong chain coordinate. The uniform construction for $k=1$ approaches it.

A separate two-channel argument allows unequal local radii $\eta_i>0$ and gains $\kappa_i>0$: feedback still does not save. For $j\ne i$ write $C_i=(\eta_i+\min(B,\eta_j))/\kappa_i$. Both infima equal $C_1+C_2$. This extends the equal-radius two-channel obstruction but does not identify a heterogeneous high-dimensional phase diagram.

## Scope and reproduction

See the [arbitrary-depth threshold](threshold/THRESHOLD.md) and the [two-shot and unequal-channel proofs](two_shot/TWO_SHOT.md). The whole bundle can be replayed with `bash reproduce.sh` (Lean 4.19.0 on PATH). The kernel checks the stated local/structural lemmas, not a fully formalized real-valued minimax decision-tree theorem. The exact-integer and rational replays are regression checks, not proofs by themselves. In this directory the independent budget regression and its denominator-cleared identities are reproduced with:

```sh
set -e
lean --version
lean --trust=0 -DwarningAsError=true Optimization.lean > optimization-replay.log
cmp optimization-axioms.txt optimization-replay.log
python3 verify_budget.py > budget-replay.tsv
cmp budget.tsv budget-replay.tsv
```

The decision-tree closure is also factored into three kernel-checked lemmas in
`Termination.lean`: nested compatible subsets of a finite set have a common
world if every finite prefix is feasible; absence of an infinite child chain
implies accessibility; and accessibility forces an expensive prefix if a
cheap invariant prefix can always be extended. Here fresh per-shot errors
mean a common world for every finite prefix suffices for a legal infinite
error sequence: each shot's local witnesses can be chosen independently.
The assembly of the pilot-specific local certificates into this abstract
tree statement remains written.

```sh
lean --trust=0 -DwarningAsError=true Termination.lean > termination-replay.log
cmp termination-axioms.txt termination-replay.log
```

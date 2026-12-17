# Pilot budget versus the number of adaptive reads

This is the same equal-gain, equal-local-radius, fresh resetting bias model as [the exact first-saving and two-shot result](https://github.com/20171806011/EM-FloatFormer/tree/6340bc1a5e6aa8bc9134472bd5542775158c65e3/research/dec10_pilot_exact_threshold). Normalize the local hard error radius to 1, let $0<b\le1$ be the shared bias radius, and let $E_m(n,b)$ be the worst-path amplitude-cost infimum for deterministic zero-error policies taking at most $m$ shots. In particular, a three-shot policy is an initial measurement followed by at most two adaptive follow-ups. This is not squared amplitude, hardware energy, or an average error/cost statement.

**There is a genuine hierarchy even after the leading $n$ term is removed.** For every fixed $m\ge2$ and fixed $0<b\le1$, as $n\to\infty$,
$$
E_m(n,b)=n+\Theta_{b,m}(n^{1/m}).
$$
The exact two-shot result supplies a sharper constant at $m=2$. With $O(\log n)$ total shots the overhead is $\Theta_b(\log n)$, where the upper bound uses $1+\lceil\log_2(n+1)\rceil$ shots. The lower bound applies for any at-most-$n^\alpha$ shot budget with fixed $0<\alpha<1$ (with constants depending on $\alpha$). We do **not** establish the minimum overhead when there is no upper bound on the number of shots.

## What changes when more shots are allowed?

- **Construction.** A common first report orders feasible words into a monotone chain. A coordinate that flips between adjacent words becomes a rank test. Use several such tests in parallel to identify a block, then refine within that block in a later shot. With $d=m-1$ follow-ups of arities $j_1,\ldots,j_d$, the cost infimum is at most $n+nb/\prod_r j_r+(1+b)\sum_r(j_r-1)$.
- **Converse.** Start from a reference adversary with zero shared bias that freezes each sign at its first strong read. At least one shot first reads a large set of axes; if total overhead is small, most of the excess magnitudes of that read must be small as well. On a different legal report for that shot, use the bias to keep a long chain of alternatives while preserving a cube on the other uncommitted axes. Later shots can only partition the chain into one more piece than the number of strong chain queries they pay for. The cube prevents counting its mandatory budget as free chain work.

Two concrete examples with $b=1/2$:
- $n=30$: the best two-shot infimum is **38**. Two rank refinements with arity 2 give a **three-shot infimum upper bound of 36.75**, and a concrete legal budget of **37.75** with positive margins.
- $n=4095$: the exact two-shot infimum is **311121/74** (over 4204). At most 13 shots give an upper bound of **4113** (an infimum approached from above).

See the [rank-query construction](upper/DEPTH.md), the [arbitrary-policy lower bound](lower/ROUND_TRADEOFF.md), and their Lean coverage. Run `bash reproduce.sh` with Lean 4.19.0 and Python 3. Neither a finite replay nor individual kernel lemmas replace the written real-valued adversarial proof.

The two independent root replays check 5,396 rank-partition profiles
(219,052 internal intervals) and 107,636 exact chain-times-cube splice
profiles (718,453 coordinate constraints). These are finite stress
tests, not a restriction of the written real-parameter results to a grid.

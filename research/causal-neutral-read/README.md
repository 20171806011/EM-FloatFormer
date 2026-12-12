# Buying a bit that says nothing about the target

A controller has a deterministic old memory name, a private seed of $K$ equiprobable values, an optional paid fair gate $R$, and a final choice of one binary sensor. It may now buy a **neutral physical receipt** $B$ once, after the gate and before selecting the sensor. The entire pair $(R,B)$ is independent of the old history and the target. Either bit alone is fair. The coupling is
$$
\Pr(B\ne R\mid R)=\rho,\qquad 0\le\rho\le1/2.
$$
The receipt cannot be a second old-history code. It can still make more histories compatible with the same name by randomizing which evidence to request.

Let $U$ be the matched sensor's free saving in squared loss, $aU$ the fixed neutral fee when used, $M=2K$ the number of seed/gate cells, and $D$ worst informed regret over **all** public entrance and branch/sensor prices. The controller can stop voluntarily; the informed comparator knows the old history. The controller has one extra read slot available for the neutral receipt, not a free or uncounted measurement.

**Exactly one more history.** For a block of $s=M+1$ histories,
$$
\boxed{\quad
D<U\quad\Longleftrightarrow\quad
\rho>0\quad\text{and}\quad
a<\frac{1}{M-1+1/(\rho(1-\rho))}.
\quad}
$$
Equality at the fee threshold fails. The proof covers arbitrary optional purchases depending on both the private index and the gate. For sufficiency the neutral probe is used on **at most one** of the $M$ cells, hence with probability at most $1/M$. Nearer the boundary it may matter that the purchase is not compulsory.

**Concrete separation.** No private random bits ($K=1$), fee $U/6$, six old histories. With an independent neutral bit ($\rho=1/2$), the threshold is $1/5$ and two old names suffice for a common regret strictly below $U$. With a correlated neutral bit ($\rho=1/4$), the threshold is $3/19$ and three names are necessary and sufficient. Both pairs have full support, exactly the same fair one-read marginals and no history or target information. Forcing everyone to buy even the independent receipt also fails for a three-history block at this fee. If the path budget permits only two purchases, the extra neutral measurement cannot accompany a useful final read.

[Experiment and resource ledger](MODEL.md) · [Sharp threshold proof](THRESHOLD.md) · [Exact finite allocation frontier](FRONTIER.md) · [Memory and all-price bounds](CAPACITY.md) · [Formal and CPU scope](COVERAGE.md)

## More than one extra history

For $s=M+d$, $1\le d\le M$, $\rho>0$, put
$$
a_d=\frac{1}{d\big(M-d+d/(\rho(1-\rho))\big)}.
$$
At a specific private-key schedule the optimal net gain is solved exactly for **every** number of activated cells. Its break-even price is $a_d$. For the full all-price problem, $a<a_d$ is necessary and $a<a_d/16$ sufficient. These are not promoted to equality for $d>1$. The first-extra-history result above is exact. For free nondegenerate receipts, the strict capacity doubles from $M$ to $2M$; for a duplicate $B=R$ it remains $M$.

This continues the [finite private-tape theorem](https://github.com/20171806011/EM-FloatFormer/blob/d928f3f9eaf130a886f362645b22bd809cc68210/research/causal-tape-budget/README.md). It compares sources of randomization inside a finite synthetic control problem. It is not a statement about the informational content or power consumption of real hardware.

## Reproduce

```sh
bash verify.sh --cpu
bash verify.sh
bash verify.sh --fresh
```

Python 3.10+ standard library. Lean 4.36.0 and prepared mathlib; set `M2_TOOLS` to the parent of `lean-4.36.0-linux` and `mathlib4` or use `PATH` and absolute `LEAN_PATH` entries. No download or installation. [Exact output](EXACT.json) · [Lean record](LEAN.txt) · [Checksums](SHA256SUMS)

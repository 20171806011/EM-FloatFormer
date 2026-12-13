# Two binary reads can require arbitrarily large tests of shared memory

A **witness** for the regret of one old memory name is a subset of histories already attaining that regret. The performance requirement is one common policy at each public price list, judged against the optimum for each history separately. Forecast loss is squared error on an unchanged fair bit plus fees. Stopping is always allowed.

**Two binary observations, even with strictly positive tag-bit atoms, do not bound the witness size once the second sensor can be chosen adaptively.** In the example below there are $n\ge3$ old histories and $2n$ second-stage actions. Every fixed action has the same ex ante free saving $U/2$ for every history. Knowing the history and acting on the first receipt gives free saving $U$. All root and branch/action fees can be posted independently.

For every subset of $s\ge1$ histories in this same experiment, the exact price-uniform diameter for a common randomized policy is
$$
\boxed{D_{\rm mix}(s)=U(1-1/s^2).}
$$
The old name itself is deterministic. One policy tape independent of the history suffices; the bound includes both voluntary stops. A direct allocation gives the upper bound at every fee list. A single price list gives a matching lower bound against **all** lotteries.

- The full set needs all $n$ histories to certify its exact randomized cost. At $\epsilon=U(1-1/(n-1)^2)$ every proper subset passes but the whole group fails.
- For deterministic policies on this family the sharp worst witness size is **three**: every pair costs at most $15U/16$, while any group of size at least three costs exactly $U$. The pair upper bound is not claimed optimal.
- At $n=5$ and $\epsilon=15U/16$, a randomized controller can share one old name among four histories, a deterministic one among only two. The five histories need two versus three names. The larger randomized witness size does **not** mean randomization increases regret.

[Two-read construction, all-price proof and exact old-name count](SWITCH.md) · [General finite-tree bounds](TREES.md) · [Verification](COVERAGE.md)

## Fixed-chain comparisons

- With no sensor choice at all, a separate depth-$H$ binary chain requires all $2^H+1$ histories to certify its regret for every $H\ge2$, even with arbitrary independent node prices. The proof controls **all prices on every deletion**, not only the zero-fee table. This is a lower bound for the general class; the randomized upper bound for chains with fair nonterminal prefixes is $2^{H+1}$. [Construction and proof](CHAIN.md)
- In another chain, per-layer prices give an exact whole-to-pair ratio $2^{H-2}$. Independent node fees destroy that large ratio on the same physical example. [Price comparison](TREES.md#why-the-price-family-matters)

The [one-purchase theorem](https://github.com/20171806011/EM-FloatFormer/blob/0f874f6a6f80d67bda3b16139e5a3e747b44588f/research/causal-receipt-dimension/README.md) needed only the largest alphabet for a separately priced sensor menu with equal free saving **per available sensor**. Here equality before the first observation does not imply conditional equality at the second-stage decision. The menu size grows. This is not a counterexample to the one-purchase theorem or a claim that the number of histories must be stored.

## Replay

```sh
bash verify.sh --cpu
bash verify.sh
bash verify.sh --fresh
```

Python 3.10+ standard library. Lean 4.36.0 with prepared mathlib; set `M2_TOOLS` to the parent of `lean-4.36.0-linux` and `mathlib4` or supply `PATH` and absolute `LEAN_PATH` entries. No dependency installation or network access.

[EXACT.json](EXACT.json) · [LEAN.txt](LEAN.txt) · [SHA256SUMS](SHA256SUMS). These are finite synthetic experiments, not measurements or hardware estimates.

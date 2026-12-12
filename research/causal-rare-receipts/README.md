# Approximate pairwise tests can miss a linear memory cost

With one optional read and an unchanged fair bit, let $D_m$ be the smallest worst informed regret for a common policy on any $m$ of $n$ old histories, uniformly over public read prices. In the symmetric experiment below, a clean receipt is replaced by a uniformly resampled tag with probability $0<\rho<1$. Replacement is independent of the bit and **not announced**. Every tag-bit pair has positive probability in every history.

Put $A=1-\rho+2\rho/n$. For $n\ge2$ and $1\le m\le n$ the exact result, for deterministic policies and common randomization, is

$$
D_m=\frac{(1-\rho)^2}{4A}\,
     \frac{m-1}{n-1}\,
     \frac{1+\rho}{1-\rho+2m\rho/n}.
$$

At tolerance $\epsilon\ge0$, one name can hold at most $m_*=\max\{m:D_m\le\epsilon\}$ histories. Exactly $\lceil n/m_*\rceil$ old names suffice and are necessary.

- **Zero regret:** $n$ names are required.
- **At $\epsilon=D_2$:** every pair passes, but $\lceil n/2\rceil$ names are still necessary. For $n=8,\rho=1/3$ the pair cost is $32/945$, the whole-group cost is $4/27$, and the required name counts are 8 at zero tolerance and 4 at the pair tolerance.
- **No dimension-free constant:** $D_n/D_2=(n-1)(1-\rho+4\rho/n)/(1+\rho)$ diverges even at a fixed positive replacement rate below 1. The clean endpoint $\rho=0$ attains the sharp factor $n-1$ in a broader equal-value, one-read theorem.

Thus the [exact pairwise criterion](https://github.com/20171806011/EM-FloatFormer/blob/3c89d26456cd572e875d736bf4646801f9b45e73/research/causal-support-holes/README.md) does not admit a constant-factor approximate analogue. The receipt alphabet here grows as $n(n-1)$; full support is not a dimension-independent probability floor.

[One-read law and proof](DIAMETER.md) · [Any graph, with no impossible labels](COLORING.md) · [Verification and scope](COVERAGE.md)

[Separate horizon result](HORIZON.md): for a declared public conditional-kernel perturbation model, the general all-price Lipschitz constant can grow quadratically in read depth. Starting from exact compatibility it grows only linearly. This argument has separate assumptions and is not needed for the closed form.

## Replay

```sh
bash verify.sh --cpu
bash verify.sh
bash verify.sh --fresh
```

Python 3.10+ standard library. Lean 4.36.0 with prepared mathlib: set `M2_TOOLS` to the directory containing `lean-4.36.0-linux` and `mathlib4`, or supply `PATH` and absolute `LEAN_PATH` entries. No installation or network access.

[EXACT.json](EXACT.json) · [LEAN.txt](LEAN.txt) · [SHA256SUMS](SHA256SUMS). Synthetic mathematics, not a sensor performance or hardware energy claim.

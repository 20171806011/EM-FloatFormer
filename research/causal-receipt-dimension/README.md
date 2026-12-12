# How many histories certify an approximate common policy?

A deterministic old name must serve several possible past histories. After the write a public price is posted for one optional sensor read. The target is an unchanged fair bit and the loss is squared forecast error plus the fee. Assume that each history gets the same informed saving from a free read. Use **worst additive regret relative to the informed optimum**, uniformly over prices. Call the group's regret $D$ and the largest pair's regret $e$.

**With $k\ge3$ possible receipt labels, testing all groups of at most $k+1$ histories is sufficient and in general necessary to certify a tolerance.** There are rational examples with all tag-bit atoms strictly positive, arbitrarily close to uniform tag masses, in which every $k$-member subgroup passes one tolerance but the group of $k+1$ fails. For exactly identical tag probabilities the sharp witness size drops to $k$. The price-uniform answers hold both for deterministic policies and for common independent lotteries.

## Exact boundaries and one open constant

Let $C_k(R)$ be the supremum of $D/e$ over finite groups with $e>0$ and coordinatewise tag-probability ratios at most $R$. The tag-bit reading need not be deterministic. For $k\ge3$:

$$
\boxed{C_k(1)=\frac{2(k-1)}k,\qquad
\lim_{R\downarrow1,\ R>1} C_k(R)=\frac{2k}{k+1}.}
$$

This jump is in the **worst ratio**, not in absolute regret. In the near-uniform examples both regrets tend to zero. At arbitrary finite $R>1$,

$$
\max\left\{\frac{2k}{k+1},\ \frac{(k-1)(R+1)}{R+k-1}\right\}
\le C_k(R)\le
\min\left\{k,\ \frac{k(R+1)}{k+1}\right\}.
$$

Thus the joint scale is $\Theta(\min\{k,R+1\})$. For fixed $R$, the exact limit as $k$ grows is $R+1$. With unrestricted contrasts the optimal factor is between $k-1$ and $k$, even if all tag-bit atoms must be positive. **We do not identify that last finite-$k$ constant in general.** When the common policy loses the whole free saving, the unrestricted supremum is exactly $k-1$. With two labels every group has an attaining pair; with one label there is no gain to lose.

For a finite menu of separately priced sensors, **at most one** of which can be bought, the uniform group cost is the maximum single-sensor cost. The witness and factor bounds use the largest alphabet, not the sum. This does not cover ordered acquisitions or shared price constraints.

[Setup, exact witnesses and menu reduction](RADIUS.md) · [Rational strict witness](FRAME.md) · [Contrasts, limits and extremizers](FACTOR.md) · [Formal and computational scope](COVERAGE.md)

The [previous one-read result](https://github.com/20171806011/EM-FloatFormer/blob/d7e9b2fd7b9ec3b8ae7a617d338d44b04df7fc94/research/causal-rare-receipts/README.md) used $n(n-1)$ distinct tags to produce a linear-in-$n$ pair gap. Here a construction with only $k$ tags and $k$ histories approaches factor $k-1$. The separate $k+1$ witness concerns certifying the exact tolerance, not maximizing that ratio.

## Reproduce

```sh
bash verify.sh --cpu
bash verify.sh
bash verify.sh --fresh
```

Python 3.10+ standard library. Lean 4.36.0 plus prepared mathlib; set `M2_TOOLS` to a directory containing `lean-4.36.0-linux` and `mathlib4` or supply `PATH` and absolute `LEAN_PATH` entries. No network access or dependency installation.

[EXACT.json](EXACT.json) · [LEAN.txt](LEAN.txt) · [SHA256SUMS](SHA256SUMS). Finite decision experiments, not claims about measured signals or hardware.

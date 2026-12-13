# A finite lottery is not the same as a finite random tape

Two individually purchased binary observations, a deterministic old memory name and a public price list. The second sensor is chosen after the first receipt. There are $s\ge2$ possible old histories behind the name. How much **new private randomness** does the controller need in order to match the informed benchmark up to a prescribed regret?

In this [switched experiment](MODEL.md), squared loss is charged on one unchanged fair bit, plus actual read fees. A matched final sensor saves $U=u^2$, $0<u<1/2$, before fees. With unrestricted private randomization the exact all-price regret is
$$
D_* = U(1-1/s^2).
$$

**The distinction is whether the masses of a lottery can be chosen after seeing prices, not just how many outcomes the lottery has.**

| Resource available after the old write | All-price conclusion |
|---|---|
| At most $K$ whole contingent plans with arbitrary probabilities chosen for each price list | Strictly below $U$ iff $s\le2K$. To attain $D_*$, $\lceil s/2\rceil$ plans are necessary and $\lfloor s/2\rfloor+1$ suffice. Exact for odd $s$; for $s=2$ exactly two. |
| Uniform seed of $K$ outcomes, e.g. $K=2^r$ for at most $r$ private fair bits per execution | Same strict threshold. Never attains $D_*$ at any finite $K$, even when $s$ divides $2K$. |
| Any fixed finite seed law, or a fixed finite catalogue of such laws | Never attains $D_*$. Real and irrational masses allowed. The obstruction survives arbitrary price-dependent remapping of the seed. |
| One countably supported fixed seed | Exact attainment is possible with Shannon entropy at most $\log_2(\lfloor s/2\rfloor+1)+\log_2 e$ bits. Alternatively use an almost surely terminating fair-bit sampler; neither certificate bounds the worst-case number of fair bits. |

For the uniform seed, write $N=2K$ for the number of seed/receipt cells. If $s>N$, the exact value is $U$. For $2\le s\le N$ the loss above the unrestricted optimum has the matched order
$$
\boxed{\quad
\frac{1}{3600N^2}\ \le\
\frac{D_{\rm unif}(s,K)-D_*}{U}
\ \le\ \frac{4}{N^2}.\quad}
$$
The constants are not asserted sharp. The upper bound uses only one seed on the realized path and can defer it until after a deterministic entrance. The Lean proof gives the same order with upper constant 16; the branch-pairing improvement to 4 is written. The strict threshold has a separate uniform margin, not a deduction from this estimate. The all-price optimum with a fair-bit bound therefore converges quadratically in seed size, or as $4^{-r}$ for $r$ bits.

**Example.** For $s=4$ and one fair bit, four cells suffice at the free-private-key prices, with regret $15U/16$. A mild re-pricing raises the exact optimum at the test list to $8641U/9216$ rather than $8640U/9216$. Nothing was changed in the physical observations or in the memory. This is a lower certificate for all-price performance, not an exact all-price value at that bit budget.

[Contract and core inequalities](MODEL.md) · [Finite-law obstruction and fair-bit upper bound](TAPE.md) · [Sharp strict threshold and paired plan compression](SUPPORT.md) · [Entropy and timing](ENTROPY.md) · [Checks and formal boundary](COVERAGE.md)

This continues the [two-read switched theorem](https://github.com/20171806011/EM-FloatFormer/blob/b948d1241923473f5030db456e4999b208906818/research/causal-binary-exposure/README.md) by charging its randomness. The seed does not help encode history. The number of second-stage actions grows with the ambient history population. No hardware, RF, energy, or elapsed-time estimate is made.

## Replay

```sh
bash verify.sh --cpu
bash verify.sh
bash verify.sh --fresh
```

Python 3.10+ standard library. Lean 4.36.0 plus prepared mathlib. Set `M2_TOOLS` to the parent directory of `lean-4.36.0-linux` and `mathlib4`, or provide `PATH` and absolute `LEAN_PATH` entries. No installations or network access. Records: [EXACT.json](EXACT.json), [LEAN.txt](LEAN.txt), [SHA256SUMS](SHA256SUMS).

# When a private random bit can be reused

A controller is trying to choose the right sensor, not to identify a changing hidden state. The state is just **two fixed bits**. Each question selects one coordinate. The controller chooses a bit before reading the current sign; a match gives a better reading of an independent fresh truth. The action and the raw sign are public, but neither the truth nor correctness is revealed.

The most one can guarantee over $T$ rounds is $T/2$ expected matches. What does it take to attain this bound?

| How questions are chosen | Exact requirement at $T\ge1$ |
|:--|:--|
| Fixed word, revealed one question at a time | A single private fair bit suffices and is necessary with unrestricted seed access. Repeat it. |
| Next question can depend on past actions and public signs | The source must support $T$ successive exact private bisections. With an unrestricted uniform seed of $K$ points this is equivalent to $2^T\mid K$. |

A private seed is chosen once. There is no assumption that the source must deliver new physical randomness at each time. **Fresh** means fair conditional on the public past, not newly manufactured. Three hidden bits on an inconvenient read interface can be strictly worse than the very same bits with one extra XOR test; the latter adds no entropy.

## When the second bit costs money

One prepaid fair bit $B_1$ is available in round one. After question two, the controller may pay $c$ in match units to see $B_2$, with $\Pr(B_2\ne B_1\mid B_1)=\rho\le1/2$. The pair is independent of the world and both truths. All six second-stage moves are allowed at every decision point, including deciding **not** to buy. For a noiseless match, one match unit is half an expected correct report; the actual fee is $c/2$.

| Two-round criterion | Exact optimum in match units |
|:--|:--|
| Precommitted questions, net total | $1$ |
| Adaptive questions, first sign forgotten by both sides | $1/2+(\rho-c)_+$ |
| Adaptive questions, first sign public | $3/4+(\rho/2-c)_+$ |
| Net single-round guarantee at every positive public prefix | $(\rho-c)_+$ |

Here $u_+=\max(0,u)$. With the public sign, asking **the same controller** for any strictly positive prefix guarantee $g\le(\rho-c)_+$ changes the best total to $3/4+\rho/2-c$. In the band $\rho/2<c<\rho$ the best total drops discontinuously by $c-\rho/2$.

**Example.** At $\rho=1/2,\ c=3/8$, the only non-dominated pairs (total, prefix) are $(3/4,0)$ and $(5/8,1/8)$. This is not a line segment: there is no extra private coin with which to mix controllers. At $\rho=0$ the optional receipt is just a duplicate. Remembering the public sign then lifts the best total from $1/2$ to $3/4$, but does not supply a private fair bit.

[Timing and payoff](MODEL.md) · [All horizons and finite seeds](FRESHNESS.md) · [Purchase and joint frontier](PRICES.md) · [Proof coverage and reproduction](COVERAGE.md)

## Reproduce

```sh
bash verify.sh --cpu
bash verify.sh --fresh
```

Python 3.10+ standard library; the second command also uses Lean 4.36.0 with prepared mathlib. No installation or network request. See [coverage](COVERAGE.md) for exact boundaries between Lean theorems, written corollaries and finite enumeration. [Exact output](EXACT.json) · [Lean record](LEAN.txt) · [Transitive replay](FRESH.txt) · [Checksums](SHA256SUMS)

The [earlier neutral-read experiment](https://github.com/20171806011/EM-FloatFormer/blob/f754d9f3a1d3fe62971c7e31e8f972b1cebb2bbe/research/causal-neutral-read/README.md) varied the histories that fit a memory name. This experiment instead fixes a hidden pair and changes **when future questions can be selected**. Neither constitutes a hardware or universal physical law.

# Almost fair against adaptive questions: hard bits and expected bits separate

A world contains just **two fixed unknown bits**. Each question names a coordinate and the controller selects a bit. A match improves a reading of a fresh truth. The chosen action and the raw fair sign are public; correctness and truth are never revealed. The next question may depend on the whole public past. No other randomizer is free.

The [exact benchmark](https://github.com/20171806011/EM-FloatFormer/blob/1c337a8d0d6e0f32d30af3c96ca720b9946da78a/research/causal-adaptive-freshness/README.md) requires $T$ conditionally fair private actions. **What does one missing bit cost?** For $T$ rounds let $D$ be the worst expected *total* number of hits lost relative to $T/2$, not an average per round. Write $k=T-r$ for integer budgets $0\le r<T$.

| Private resource | Optimal cumulative deficit |
|:--|:--|
| At most $r$ fair bits on every execution | $\Theta(\sqrt{k/T})$ |
| Arbitrary weights on at most $2^r$ seed atoms | $\Theta(\sqrt{k/T})$ |
| Initial private source of Shannon entropy at most $r$ bits | $(1+O(\log T/T))\,k/(4T)$ for $r\ge1$ |
| Fair bits read on demand, expected number at most $r$ | $(1+O(\log T/T))\,k/(4T)$ for $r\ge1$ |

The last two asymptotics are uniform over the indicated integer budgets, not an identification of the two resource models. With **one missing bit**, bounded support costs order $T^{-1/2}$, while the expected and entropy budgets cost order $T^{-1}$. If questions are fixed in advance instead, repeating one private fair bit loses nothing.

**Finite witness.** At $T=65{,}536$ and $r=65{,}535$, any hard-support controller loses at least $1/12{,}288$. An exact variable-length sampler loses at most $65{,}569/17{,}179{,}869{,}184$, over **21 times smaller**. It reads a full $T$ bits on some runs. Those runs are why it is not a hard-budget construction.

## Finite statements

For $k\ge1$, with $D_{\rm supp}$ and $D_{\rm hard}$ denoting the first two resource restrictions in order of increasing constraint,
$$
\frac{1}{48}\sqrt{\frac{k}{T}}
\ \le\ D_{\rm supp}\ \le\ D_{\rm hard}
\ \le\ 6\sqrt{\frac{k}{T}} .
$$
The lower bound allows arbitrary atom weights. The upper bound uses exactly $2^r$ equiprobable source points, with explicit integer padding. No fractional seed cells are assumed.

There is also an exact long-horizon plateau: **if $1\le r$ and $2^r\le T$, both hard optima equal $1/4$**. No private randomness gives deficit $1/2$ at every positive horizon, not a loss growing linearly in $T$. At $r\ge T$ all four models attain zero deficit. For $T=0$ there is nothing to answer.

For either entropy or expected consumption and $1\le r<T$, choose any integer $2\le M<T$. Then
$$
\frac{k}{4T}\le D\le
\min\left\{\frac14,\ \frac14\left(\frac{k}{T-M}+2^{-M}\right)\right\}.
$$
The one-bit alternative alone covers $T=2$. The upper bound counts every bit used for selection. The lower bound needs the expected-read constraint only on one fixed question word.

[Model and stopping argument](STOPPING.md) · [Hard support and integer construction](HARD.md) · [Entropy, expected cost and public orientations](EXPECTED.md) · [Formal scope and numeric replay](COVERAGE.md)

## Reproduction

```sh
bash verify.sh --cpu
bash verify.sh --fresh
```

Python 3.10+ standard library. The second command additionally needs Lean 4.36.0 and prepared mathlib, with no network or installer. [Exact CPU output](EXACT.json) · [Lean record](LEAN.txt) · [Fresh replay](FRESH.txt) · [Checksums](SHA256SUMS)

The bounds concern a synthetic causal decision game with unrestricted private tests and free access to the public past. They do not estimate energy, physical sensor performance or the storage cost of an implementation.

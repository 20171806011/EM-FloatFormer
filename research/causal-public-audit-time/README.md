# Who chooses the audit time? A sharp failure of fixed-cut composition

The same controller must answer questions about **one fixed pair of hidden bits**. Questions are public and adaptive. Each answer and a fresh raw sign are public afterwards. Neither the truth nor a correctness signal is revealed. There is no notification that a particular answer is being audited.

A fixed-cut guarantee allows the evaluator to choose **any one stage before the run**. A predictable audit allows it to choose **one stage during the run, before that stage's answer**. This change matters even when every fixed stage has the same worst expected score.

**The sharp obstruction.** In the public-launch model below, give a controller $r$ private fair bits across $T$ stages, $0<r<T$, and write $k=T-r$. Use hit deficits relative to a fair action. Among controllers optimal for *every fixed cut* in the minimax sense:

| Objective | Deficit |
|:--|:--|
| Worst fixed cut | $k/(4T)$ |
| Cumulative expected total | $k/4$ for **every** fixed-cut optimizer |
| Best possible single predictable audit among those optimizers | $1/4+\max(k,r)/(8T)$ |

The same conclusions hold with arbitrary weights on at most $2^r$ private atoms. With one missing bit the best fixed-cut deficit is $1/(4T)$, but even the best such controller loses $3/8-1/(8T)$ to a predictable audit. The optimal unconstrained predictable deficit is at most $1/4$. Thus no fixed-cut optimizer is predictable-audit optimal at any interior budget.

**Example: $T=4$, $r=3$.** A controller attaining the fixed-cut optimum $1/16$ necessarily loses $1/4$ cumulatively. Its best possible predictable deficit is $11/32$. Revealing the response orientation at launch on every schedule instead gives $3/8$. Both constructions use the same three private bits. Hiding the orientation costs no additional bit: on selected schedules use the last fair action and its raw sign, which appear only after the evaluator's last chance to audit a fair action.

## When optimizing the other two objectives separately

For an arbitrary distribution on at most $K$ private atoms there is a single scalar recurrence $f_T(K)$ with

$$
\inf_P D_{\rm total}(P)=\inf_P D_{\rm audit}(P)=f_T(K)/4 .
$$

The two infima are attained, but the witnesses are **not the same policy**. Use the same random sign word in both. For one audit keep a fixed direction per coordinate. For the total alternate that direction on successive questions about the coordinate. With no private bits and $T>1$, simultaneous attainment is impossible: the first objective wants deficit $1/4$, whereas any audit optimum forces total deficit $T/4$.

At $T=4,K=8$ the weighted optimum for either objective is $1/10$. A controller limited to three actual fair bits has deficit at least $1/8$ for each. A support bound is not a bound on the length of an exact fair-bit sampler.

## Scope that changes the answer

A finite **public launch label** is sampled independently **after** the hidden world and any fixed cut are chosen. Both parties see it before question one. An independent uniform pair of signs and uniform index in $1,\ldots,T$ suffice; neither is private. They are not free bits in the [earlier no-launch model](https://github.com/20171806011/EM-FloatFormer/blob/e8d827bfff7581362844823672cac1fdde1976d5/research/causal-approximate-freshness/README.md). The sharp formulas above use launch randomization. The conditional-bias sandwich and the lower bounds require no launch randomizer. [The timing note](MODEL.md#without-a-public-launch) gives a no-launch separation using paid private bits.

This is a finite causal experiment, not a statement that all sensor data, storage, physical randomness or energy costs reduce to these deficits.

[Model and conditional bias](MODEL.md) · [Optimal weighted law](OPTIMAL.md) · [Fixed-cut rigidity and sharp audit cost](FIXED.md) · [Formal scope and checks](COVERAGE.md)

```sh
bash verify.sh --cpu
bash verify.sh --fresh
```

Python 3.10+ standard library. The second command also requires a prepared Lean 4.36.0 / mathlib environment. [Exact record](EXACT.json) · [Lean record](LEAN.txt) · [Fresh replay](FRESH.txt) · [Integrity manifest](SHA256SUMS)

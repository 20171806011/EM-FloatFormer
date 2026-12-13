# Average prediction with one persistent bit flip per observation

**A rare adversarial suffix is not necessary.** Two scalar predictions
of the same eight-letter passive process are scored on the actual law.
One has a perfect 3k-wire implementation. The other needs more wires at
fixed positive error tolerances. The second result below changes the
source probabilities and is not an asymptotic result for the first law.

**中文摘要。** 这次不要求每段历史都答对。按真实生成概率平均计分，仍有
两个只需预测一个事件的任务，其中一个可以用 3k 位做到精确；另一个即使
允许非零平均误差，受限于每拍最多改一位，仍需要更多位。原有分布证明的
是 k=4 的有限结论；换成更接近均匀的严格正分布，才得到整族线性差距。
每个结论里的 X、Y 使用同一个信号源。两个分布之间不能互换结论。

## Results

The controller sees each letter only once, updates by staying or flipping
one physical bit, and uses only its register and public time to forecast
the next letter **before** it arrives. Combinational work is not charged.
The score averages all 4k forecasts, not just the last 3k, with no
advance notice of a selected tick. X predicts event 0, Y event 1. Errors
are MAE against the full-history conditional probability and excess
binary Brier loss over that same oracle. Either criterion alone suffices.

| Common source within row | Histories | Exact Y | Widths forced above **both** error floors on X |
|---|---|---:|---:|
| Original eight-letter law, k=4 | from the initial state, 16 reports | 12 bits | b ≤ 12 |
| New lower-tilt law, k=5m+4, m≥0 | after **any fixed earlier history**, 4k reports | 3k bits | 10b ≤ 31k |

Error floors: **1/20,480 MAE** and **1/655,360 excess Brier**. On the
original finite instance the proved floors are stronger: respectively
63,950,067 / 549,755,813,888 and 63,950,067 / 4,398,046,511,104.
The fixed-error width gap in the second row exceeds k/10 bits. The
thresholds are deliberately small constants; this is not a result at
arbitrarily high tolerated error.

Both X tasks have one-flip exact constructions at 7k bits. Both can
use 3k bits if rewriting is unrestricted. The tasks have the same
number of exact logical states and matching continuation metrics up
to relabeling. None of this proves optimality of 7k, equality of the
unrestricted *average-loss* minima, or a universal multiplicative law.

* [Proof and source definitions](PROOF.md), including the failed large-k
  transfer to the old law and why revealing a suffix to a converse
  decoder is not an extra read for the agent.
* [Reproduction and scope](VERIFY.md): 23 new Lean modules, 93 named
  theorems and exact Python checks. The top Lean statements are
  [Window.comparison](AverageRate.lean) and
  [Window.original_comparison](PairedRates.lean).
* [Frozen targets](PREREG.md), [finite output](exact.json).
  The exploratory k=4 histogram was known before the freeze.

This is a constructed finite-source theorem, not evidence about
measured RF inputs, energy, memory bandwidth in a particular chip, or
an LLM. The only persistent controller state is a binary register; no
external memory, action, or latent prompt is supplied.

# Nine paid bit changes are necessary and sufficient

A twelve-bit online predictor makes sixteen scalar probability reports.
Only its first four updates are billed. On a fixed positive eight-letter
source, **the minimum hard total fee is nine** at either of two positive
error tolerances, and the same controller attains both. Requiring exact
forecasts raises the minimum back to twelve.

**中文摘要。** 在同一个十二位寄存器中，前四拍允许总共翻转九位，
就能让十六次预测的平均绝对误差和超额 Brier 同时达标。八位不行，
即使允许每拍任意改写、后十二拍的更新免费。关键是尽量在最后
一拍合并少数只影响当前答案的输入，暂时报中点，把仍会影响未来
的问题保留下来。原先的简单跳过策略到十位才达标；这次证明的
九位是这个有限模型里所有确定性策略的最优硬总预算。

For an integer hard budget r, charge a bit every time it changes
between consecutive stored states, even on a wire used before. Count
all 16 **pre-arrival** reports and no unannounced side information.
Start at zero and allow a public clock and uncharged combinational
logic. This is the k=4 task X of
[causal-write-exchange](https://github.com/20171806011/EM-FloatFormer/tree/5ef324eef460b07076960c156e5012f434a48cda/research/causal-write-exchange).

| Criterion | Any controller with r≤8: lower bound | One controller at r=9 |
|---|---:|---:|
| MAE ≤ 1/20480 | 13547/268435456 | 9115/201326592 |
| Excess Brier ≤ 1/655360 | 13547/8589934592 | 9709/6442450944 |

The old table said ten was the first passing budget **for a particular
skip policy**. That table is unchanged and correct. Here only the
last paid cell needs a different encoding. The new table is not a
claim of minimum risk at cost nine, minimum **expected** cost, a
two-flip cap, or a fee for the entire stream.

[Proof and conventions](PROOF.md) · [Main Lean equivalences](NineResults.lean)
· [Exact witness risks](WitnessRisk.lean) · [CPU receipts](exact.json)
· [Reproduction, dependencies and scope](VERIFY.md) · [Frozen claim](PREREG.md)

No RF data, language model, hardware timing or energy measurement enters
this finite mathematical test.

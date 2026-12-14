# 能单独应付每一次追问，不等于能共用一套更新规则

**The exact test arity of a finite sensing controller with a shared update.**

An agent can ask for a second measurement or decline it. Two devices have the
same complete single-entry performance, the same first observation laws and
even the same optimal outcomes under compulsory STOP and compulsory BUY.
Yet at a quarter of a purchase on average they separate, even with free public
randomness. For a finite horizon with at most \(W\) writable names at each
tick, the exact comparison object is a family of *simultaneously available*
response rows. Testing at most \(W\) entries together suffices; no smaller
uniform bound works. This is about one-pass composition with a specified
loss and observation interface, not arbitrary interactive equivalence.

## 一个可以直接复核的数

第一拍，两台设备都能选地址读一位提示。第二拍可以停止，也可以付费再看同一个物理量。每拍最多 **2 个记忆名**，地址不回显。付费上限是平均每四次一次，不要求花满。

| 两个入口等概率 | A：同向 | B：反向 |
|---|---:|---:|
| 强制都停，最佳错误率 | 1/2 | 1/2 |
| 强制都买，最佳错误率 | 5/16 | 5/16 |
| 可择机买，确定性，平均购买 ≤ 1/4 | 13/32 | 29/64 |
| 可择机买，允许免费公开预混，同上限 | 13/32 | 97/224 |

两个入口分别测试，连整条可达风险与费用曲线都分不出 A 和 B。合在一块，A 可以留一个名表示“停”，另一个名表示“买后照读”。B 需要“停”“买后照读”“买后反读”三个不同的反应。强制都买时反倒不再需要“停”这个名。这是可用更新规则的冲突，不是缺一条观察，也不是扣费额外泄露了历史。

## 一般结论及边界

1. [接口与递推](BANKS.md)：一个已装好的后缀给出 \(W\) 行，入口写入器只能从**同一张表**选行。确定性保留极大可服务域的反链；免费公开随机化对整表的同时指派取凸包。两者都有 \(W\) 阶鉴别上界。对公开模型还可从 \(W\) 组非负权直接递推最低价格，把观测后的意图分成至多 \(W\) 组再继续。
2. [物理模型与二名算例](PILOT.md)：给出严格正概率、无外存的两拍实验，逐项推出上表，算清单入口相等的准确含义。**不**把末次原始收据与真值的联合规律也叫作相同。
3. [任意宽度的尖锐性](ARITY.md)：只改同一模型的冷支均值。每个 \(W\ge2\) 都有两台设备通过完全相同的全部低于 \(W\) 阶的联合阈值测试，却能被一个 \(W\) 阶测试区分。还给出由掩码距离控制的**严格正误差间隙和完整平均购买曲线**，即使不限制购买预算也不能修复这个间隙（每次至多购买一份指定的收据）。含一个稳健推论：有界分量、免费公开预混时，少测最高一阶，最坏需给整表的共同松弛量级恰为 \(1/W\)。

“最小”指相对指定测试族的等价类，**不是**最短数据结构、所有资源的普适定理或新颖性断言。允许统一公开时钟和任意重写，受限的是每个切口的名字数，不是每拍只能翻一位。平均购买量不是硬路径预算。全部是有限合成模型，不是实际接收机或语言模型测量。

## 复核与联系

[核验与覆盖表](VERIFY.md) · [Lean 4](Shared.lean) · [CPU 精确复算](exact.py) · [结果](records/exact.json) · [清单](SHA256SUMS)

本包自足，不需要旧文件。可对照本项目的
[因果组合稿](https://github.com/20171806011/EM-FloatFormer/blob/a603b9483fa942382b146bd9223edeeff808df3a/papers/lv5-dec13/04-causal-composition.md)、
[有类型的切口](https://github.com/20171806011/EM-FloatFormer/tree/d6acf208878211279f85e5fdfd2af4a3293e929a/research/causal-typed-ebq)、
[三种资源的联合测试](https://github.com/20171806011/EM-FloatFormer/tree/40cd7abaaf9f60e4455bf6a8d72e4e24dd0c2aba/research/causal-three-ebq)
和[取证与后续决策](https://github.com/20171806011/EM-FloatFormer/tree/67236bfd826b89c837e59727dfce342cd4917883/research/causal-inspection-bridge)。
这里的阶数是**同一切口需要同时服务几个入口**，不是资源坐标数，也不是可选测量的次数。

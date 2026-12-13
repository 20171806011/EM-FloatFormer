# A fixed alphabet caps the price of a single write, but does not erase it

每拍收到一个字母，每拍至多改一位，能否让两个普通记忆成本相同的预测任务，
在可写寄存器位宽上相差任意多倍？

**字母表固定时，不能。** 允许公开时钟、允许在同一拍内重新计算，只要
原来用 L 位就能完成，二元流至多用 6L 位就能边改一位、边照常作答。
办法是把“本次读数”和“旧快照中的一位”一起写进一个小格子。
用完一排格子，下一排的起点就能从上一排重新算出，不必另花一拍搬运快照。

**但两题的代价仍可不同。** 一个八字母源，每个字母每拍的概率至少 1/24。
只问“下一字母是 0 吗？”或只问“是 1 吗？”，都要求报告概率。
给定误差 1/16，最小实例两题各需 12 位普通记忆。一拍最多改一位时，
第二题仍只用 12 位，第一题却至少 19 位（独立整数球计数），28 位足够。
差别不在眼下看见几个答案，而在未来几拍能到达几个不同的预测状态。

## Two theorems, one accounting convention

Let L be the minimum number of unrestricted persistent bits, b the
minimum width with at most one toggle per arrival. All other rules
are the same: deterministic online operation, public time, free
combinational work, immediate output from the updated word and clock.
No separate input latch survives a tick. All finite histories count.

1. **Any D-letter transducer** with finite L obeys

       L ≤ b ≤ 2(2A−1)L,     A = 2^ceil(log2 D).

   This is a compiler, not a search over controllers. It preserves
   every old report, even with time-varying transitions. Two tasks
   of the same positive L therefore have bounded ratio at fixed D.
   A uniform positive floor on every letter's probability also bounds D.
2. **An infinite family at D=8** nevertheless forces linear additive
   overhead. Let k=5m+4 with m≥0, L=3k. On one passive source, the
   two separately deployed scalar tasks have equal unrestricted
   cost L, equal immediate and continued letter partitions, and
   identical state-pair absolute forecast gaps on every shared suffix.
   Simultaneously for all 0 ≤ ε < 1/8:

       b_Y = 3k,       41k < 12 b_X,       b_X ≤ 7k.

   Thus b_X/b_Y > 41/36, but ≤ 7/3. No exact optimum is claimed for X.
   The kernel-checked slope implies b_X ≥ 14 at k=4; the sharper
   19 uses a separate written and integer-checked bound.

The [earlier growing-alphabet gap](../causal-fixed-scalar/README.md)
is not contradicted. Replacing one d-way arrival by r binary ones
changes the write opportunities, forecasts and sometimes the logical
memory cost. See the [serialization audit](SERIAL.md).

* [Proof and limits](PROOF.md) · [compiler](Compiler.lean) · [cost and ratio](Sandwich.lean)
* [Eight-letter theorem](Eight.lean) · [mass and parity](Parity.lean) · [weighted bound](Weighted.lean)
* [Verification and scope](VERIFY.md) · [finite evidence](exact.json) · [initial lock](PREREG.md)

Offline, with the two pinned sibling directories: `bash verify.sh --fresh`.
No time, circuit-size, energy, randomized, average-loss or real RF claim.

# Physical width versus paid writes: an average-risk exchange

**Is the width gap just an artifact of limiting every individual
update? No.** On a strictly positive eight-letter source, a deterministic
online agent can change arbitrary parts of its register after each
arrival. Even if it is charged only for its first k updates, and
only **on average**, reducing the register to 3k bits requires a
linear number of extra bit changes to maintain low error.

**中文摘要。** 允许某些时刻一次改很多位，甚至只对最初 k 拍的翻转
次数取期望，仍不能把 3k 位寄存器和 k 次写入配成低误差方案。
同一信号的 Y 任务能用这份预算精确预测；X 若也只用 3k 位，
平均必须多改超过 k/16 位。若要求所有路径都零误差，
3k 位宽度下的硬总预算恰为 3k 次翻转；但零误差写法的
实际期望可低至不超过 17k/12。允许很小的非零误差后，足够
长的块有一个总写不超过 ⌊3k/2⌋ 的实现。这里**只计最初 k 次
更新**，不是完整运行能耗。全部 4k 次预测均计分。

## Results

Use the near-uniform law in [causal-average-width](https://github.com/20171806011/EM-FloatFormer/tree/92abc2b714e659315d6494633a39f2f49f61297a/research/causal-average-width),
with k=5m+4 and m≥0. Forecast the next event before each of 4k
observations, then update. Write C for the **sum** of Hamming distances
of the first k register changes. All later changes are legal but
uncharged. The controller carries exactly b persistent bits with public
time and free combinational work. The source has two scalar forecast
tasks. For X, it suffices to meet **either** of these mean tolerances:

* absolute error against the conditional probability ≤ 1/20,480;
* excess binary Brier over the full-history oracle ≤ 1/655,360.

After **any fixed earlier history**, the following is necessary:

    32 E[C] + 25 max(0, b−3k) > 34k.

Thus E[C]≤k requires b>77k/25; at b=3k, E[C]>17k/16.
This is a converse, **not** a sharp Pareto curve. It is distinct from
the previous b>3.1k theorem under a per-tick cap of one flip.

| Task and criterion, from zero | Register | Paid update guarantee |
|---|---:|---|
| Y, exact | 3k | ≤1 flip every tick, hence C≤k |
| X, exact | 3k | Minimum **hard total budget** is exactly 3k |
| X, exact, adaptive cell code | 3k | E[C]≤17k/12, hard C≤3k |
| X, both positive tolerances, k≥1800 | 3k | Hard C≤⌊3k/2⌋ |

The X constructions may flip three bits in one paid tick. They do
not give a two-flip-per-tick upper bound. They replay compressed prefix
cells as combinational work; this is not an implementation with bounded
logic depth or energy. In particular, the first uncharged update can
reformat the entire register. Caring about all writes, rather than a
paid burst, is a different question.

[Proof](PROOF.md) · [Reproduction and verification scope](VERIFY.md)
· [Frozen targets](PREREG.md) · [Exact CPU results](exact.json)
· [Main Lean statements](BurstResults.lean)

No new hardware, network access or RF measurements are needed. The
results are about a finite mathematical source, not a measured AI system.

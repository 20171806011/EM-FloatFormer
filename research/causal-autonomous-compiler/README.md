# One flip without a free clock

每一拍只准翻转一位。如果预测器连“现在是第几拍”也不知道，它怎么知道该往哪里写？

把每个格子的奇偶性当成一个路标。翻一位时，既写入这个格子的内容，也改变路标。
把所有路标排成一圈，**与最后一个路标不同的格子有几个，下次就写第几格**
（从零编号）。哪怕数据没变，也有一根只改变奇偶性的线可翻。所有路标都在
计入位宽的寄存器里，不借一个隐藏计数器。

**结论：** 对本来就不依赖外部时钟的确定性有限状态机，若普通记忆最少
需要 L 位，每拍只能改一位也最多只需常数倍的位宽。二元输入时最多 8L 位。
这不是说八倍是最优值，也不是说外部时钟永远没有价值。

## Theorem

Let D≥1 be the fixed input alphabet size and let A be the least power
of two at least D. Compare deterministic online controllers without
access to time in **either** their writer or reader. Count all mutable
state across ticks. The writer sees the old register and one new symbol;
the reader sees only the resulting register. Require an allowed report
after every finite history, including the empty one. Let L be the
minimum unrestricted bit width and b the minimum with at most one
physical toggle per arrival. If an unrestricted solution exists,

    L ≤ b ≤ 4 A L.

In fact the construction preserves every logical state, including the
initial state. For L>0 it performs **exactly one flip** per arrival;
for L=0 it does nothing. Fixed logic and within-tick recomputation are
unpriced. There is no clock, phase input, replay tape outside the
register, extra tick for moving data, or free startup write.

This removes the public-time assumption from the **bounded-ratio
conclusion** of the [alphabet compiler](../causal-alphabet-compiler/README.md)
for time-homogeneous baselines. It does not simulate arbitrary externally
timed machines. Alternating reports on a one-letter stream cost zero
bits with free time and exactly one bit without it.

* [Construction and proof](PROOF.md): phase, startup without a sentinel,
  replay invariant, local optimum and limitations.
* [Kernel theorem](NoClock.lean) · [clock-free interface](Autonomous.lean)
  · [local lower bound](PhaseCell.lean) · [scope control](ClockBoundary.lean)
* [Verification and dependencies](VERIFY.md) · [CPU evidence](exact.json)
  · [local lock](PREREG.md)

With both pinned siblings present: `bash verify.sh --fresh`.
No claim about total circuit cost, asynchronous hardware, randomized
controllers, energy or physical signals is made.

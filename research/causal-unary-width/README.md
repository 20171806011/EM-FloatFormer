# When a one-bit writer must go around twice

**一元无时钟控制器的精确位宽。** 每次收到完全相同的符号，系统要在第
0 拍及以后每拍给出指定输出。它不能看时间，每拍至多翻转一个持久位。
如果输出最终循环，设最短非循环前缀长为 t，最小正周期为 p。普通状态机
需要 t+p 个不同状态；受限的二进制寄存器需要至少 t+r 个不同位型，而且
这个下界可达。p=1 或偶数时 r=p；奇数 p>1 时 r=2p。两者分别向上取
以 2 为底的对数就是最少位数。**多走一圈不一定多占一位。**

例：无限重复 001。即使第 0、1 拍都报零，寄存器也不能不动：下次输入
一模一样，它会永远卡住。三拍回到原位也不行，三次翻转改变总奇偶性。
最短可行回路有六个状态，读成 001001，因此两位不够，三位足够。
若先输出两个零再开始同样的循环，普通状态机需 5 个状态，受限实现
需 8 个位型，**二者都只需 3 位**。这里没有免费时钟、报告延迟或额外状态。

## Exact statement

Let a deterministic, time-homogeneous machine receive the same symbol
on every tick. It reports x(n) after exactly n letters, starting at
n=0. The writer and reader have no external clock. With arbitrary
within-tick combinational logic and an unrestricted number of physical
aliases, the following two tests are necessary and sufficient:

| Model | Existence at b persistent bits |
|---|---|
| Ordinary unrestricted update | t + p ≤ 2^b |
| Stay or flip one physical bit | t + r ≤ 2^b |

Here t is the least start of any periodic suffix and p its least positive
period. Set r=1 if p=1 and r=lcm(p,2) otherwise. A finite implementation
exists exactly for eventually periodic words. The overhead is either
zero or one bit. It is one precisely for odd p>1 with
t+2p > 2^ceil(log2(t+p)). Arbitrary repeated output labels are allowed.
Every (t,p) with t≥0, p≥1 is already witnessed by a binary output word.

The result sharpens the general fixed-alphabet compiler in the
**one-letter, exact-output** case. It charges register width, not
combinational circuit size, latency within a tick, stochastic risk or
energy. Giving the reader free time would trivialize this task.

* [Proof, graph provenance and limitations](PROOF.md)
* [Kernel scope and replay](VERIFY.md), [main theorem](UnaryCost.lean),
  [binary witnesses](BinaryWitness.lean)
* [Frozen checks](PREREG.md), [independent Python construction and enumeration](exact.py),
  [exact output](exact.json)

The cube geometry has classical antecedents; no priority is claimed.
This package is a mathematical result, not a physical radio evaluation.

# 二字母环与重置子族：11,395 名和右长 15 同时最小

这是[二字母主包第 4 节](https://github.com/20171806011/EM-FloatFormer/blob/3e4b6e207cd020a33012b812e50142852d91017b/research/causal-global-tape-binary-gap/README.md)的独立形式化附录。之前是书面下界和有限核验；这里把**任意环色、任意重置概率的下界，以及达到下界的完整 11,393 位循环串、概率和确定性代价**都放入 Lean 内核。无外部枚举假设，无原生计算捷径。

**只对下述指定子族取最小值。** 不主张一般二字母机器的最小分离宽度，不声称任何不满切的情形。

## 1. 准入条件与精确结果

环长 $L\ge4$，右长 $n\ge2$，左长 $J=L+1$，总长 $T=J+n$，宽度 $W=L+2$。二字母 $C,S$，二值末答，全部 $2^T$ 个等长词合法。环态 $c_i$ 的末答 $f(i)$ 可任取；两吸收态 $A,B$ 分别答 1、0。基本表 $D$ 的 $C$ 将环前进一格，$S$ 在环上原地等待，唯独 $c_0$ 送去 $A$。

* 目标从 $c_0$ 起，首笔 $S$ 送去 $B$ 而非 $A$，其余照 $D$。
* 自主随机机从 $c_0$ 起，每笔按同一律独立使用 $D$ 或把其中的 $A$ 整行改送 $B$（概率 $p\in[0,1]$）。每日的表由所有反事实词共同使用，不给日期、首末笔标志、带头位置或额外寄存器。
* 第 $J,J+1,J+2$ 切都有 $W$ 个不同的剩余函数。第 $j$ 切的剩余函数按长度 $j$ 的前缀 $u$ 区分，函数值为所有长 $T-j$ 后缀 $y$ 上的答案 $F(uy)$。最后一切在准入定义中允许等于 $T$，下界会排除它。
* 一条共享带**同时答对所有词**的概率至少 99%。准入不预设存在确定性分离。

[Minimum.lean](Minimum.lean) 的 `feasible` 写出以上条件，`sharp` 证明：

$$
 \boxed{\ \operatorname{feasible}(11395,15)\quad\land\quad
 \forall W,n,\quad \operatorname{feasible}(W,n)\implies
 W\ge11395\ \land\ n\ge15.\ }
$$

不仅两个下界一起达到，实达例还满足更严格的结论。`example_11395` 给出 $L=11393,\ J=11394,\ n=15,\ T=11409,\ p=1/1719$，成功概率**严格大于** 99%，而不限制初态、末答、转移表或重标记的精确自主确定性竞争者恰需 11,396 名。因 $T=W+n-1$，该族的总长最小值也就是 11,409（直接代入）。状态名数不是比特数。

## 2. 下界：只需第三个满切

[Width.lean](Width.lean) 的 `apart_of_saturated` 先从满切推出参考机在给定的剩余长度能区分所有状态。设第三切剩余 $b=n-2$。初位 $1\le i<L-b$ 的路径在此期间不可能绕到 $c_0$，任意后缀的答案仅由其中 $C$ 的个数决定，即由 $b+1$ 个比特描述，共至多 $2^{b+1}$ 种响应。`capacity` 由此得到

$$
 L\le 2^{n-1}+n-1.
$$

另一方面，令 $q=1-p$。第一笔是否重置不影响结果；首笔 $S$ 需要第二至第 $J$ 笔间至少一次重置来消除错误，而以 $C$ 开头的词最早第 $J$ 笔才进入 $A$。尾段一旦有重置，$C^L S S^n$ 必错。因此所有词同时答对的概率**恰为** $(1-q^L)q^n$，与环色无关。参见 [Fresh.lean](Fresh.lean) 的 `exact_event` 和 [Probability.lean](Probability.lean) 的 `probability`。

[Bound.lean](Bound.lean) 的 `algebra_ratio` 不用导数。若 $b'L\le an$，取 $x^{b'}=q^n,\ x\in[0,1]$，则 $q^L\ge x^a$。由加权算术几何平均不等式，

$$
 ((1-q^L)q^n)^a\le(1-x^a)^a(x^a)^{b'}
 \le\frac{a^a(b')^{b'}}{(a+b')^{a+b'}} .
$$

取 $a=11392,\ b'=15$。内核直接比较整数 $(100a)^a(b')^{b'}<99^a(a+b')^{a+b'}$。所以成功率至少 99% 必须 $11392n<15L$。对 $2\le n\le14$，这与容量界矛盾；$n\ge15$ 时必有 $L\ge11393$。`minimum` 甚至只用第三切满，不要求环色满足任何标记或窗条件。

## 3. 上界：内核怎样核验整条串

[ShortData.lean](ShortData.lean) 用自然数低位在前打包循环串 `ink`。令 $B$ 是其整数值，先核 $B<2^{11393}$ 和最低两位均为 1。将两份串首尾相接，取从位置 $i$ 开始的 14 位作为码 $w_i$。对每个 $0\le i<11393$，核验

$$
 0<w_i<16383,\qquad \operatorname{lookup}(w_i)=i .
$$

逆表由 16 块组成，每块含 1,024 个 14 位字段。只有命中实际窗口的字段才有约束。以 `decide +kernel` 核验一个深度 14 的二叉合取，超出长度的叶子直接返回真。[Packed.lean](Packed.lean) 的 `sound` 把该布尔结果还原为每个合法位置上的命题，`read_cell` 证明移位取位恰读出循环窗；故每窗都含两色且各窗互异。即使逆表或生成器给出错误数据，也不能借此证明错误的窗条件。

由主包的 `all_cuts` 与 `deterministic_cost`，这就给出三个满切和任意自主确定性竞争者的下界；`upper` 给出加一个专用初态的实现。`witness_integer` 与 `score` 把严格成功率归结为整数比较：

$$
 99\cdot1719^{11408}+100\cdot1718^{11408}
 <100\cdot1719^{11393}\cdot1718^{15}.
$$

精确成功率是 $(1-(1718/1719)^{11393})(1718/1719)^{15}$。独立 CPU 取整得 $[0.990000251772,0.990000251773)$；小数不是内核证明的前提。

## 4. 自含复跑

```bash
python3 -B certificate.py | diff -u ShortData.lean -
python3 -B checks.py | diff -u EXACT.json -
M2_TOOLS=/absolute/path/to/m2-tools bash replay.sh
```

Python 3.12 标准库。Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，mathlib4 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。工具目录含 `lean-4.36.0-linux` 和带编译依赖的 `mathlib4`；或设置 PATH 与绝对 LEAN_PATH。先核文件 SHA256，再从空输出目录 `--trust=0`、警告作错重编，逐模块运行 `leanchecker`，核对每条依赖与三份输出。无需联网或先生成任何文件。

* 14 个模块、122 条定理，其中 9 个模块、92 条来自上述固定版二字母主包，源码逐字相同；新增 5 个模块、30 条定理，分别是 `Bound`、`Width`、`ShortData`、`Packed`、`Minimum`。依赖报告见 [LEAN.txt](LEAN.txt)，重放结果见 [CHECKER.txt](CHECKER.txt)。
* [certificate.py](certificate.py) 从二进制图欧拉回路中裁剪，再打包出 [ShortData.lean](ShortData.lean)；这只是产生候选数据的方法，不需要信任生成算法。复跑时对生成文件作逐字比较，不覆盖原件。
* [checks.py](checks.py) 不使用生成器或逆表，从 `ink` 直接重建循环串，逐窗去重，并按两字母后继递推所有定长后缀响应类数、用最短路核可达性。另对 $4\le L\le9$ 的所有环色与剩余长度 0 至 7 共 8,064 项配置检查局部响应。以上均为独立旁证，普遍下界和实达例不依赖 CPU 结论。


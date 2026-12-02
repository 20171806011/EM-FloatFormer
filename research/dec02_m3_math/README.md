# M3 曲线查询网格的记忆指数

**同样是三个查询，让其中一个随噪声尺度移动，会严格提高所需记忆的首项。** 对 $T_r=\{0,\sigma,1\}$，本轮书面证明将一般可测协议的指数从 $[7/8,1]$ 收紧为 **$[25/28,15/16]$**。下界允许三个动作随消息任意变化。上界由一份缓存和每题一次高斯读取达到，对任意三个移动查询的位置一致。两个端点加任意一个固定实数查询的旧指数为 $7/8$。因此，移动三点能分开固定题族和移动题族，也分开了一般协议与 Lipschitz 动作。旧分支针对高度离散缓存所用的另一组三点 $\{0,bB,1\}$ 同样落在本轮一致上界内。[下界的几何证明](MOVING_TRIPLE_LOWER.md) · [下界的度数计数](DEGREE_REFINEMENT.md) · [编码与解码](TRIPLE_CODE.md)

## 参数与量词

令 $r=\sqrt\varepsilon$，$\sigma=\sqrt r$，$u=F(s)=s+e^s$。沿用 $[0,\log 2]^2\times[0,1]$ 上有上界密度的源 $(s,v,z)$。可预先知道允许的查询集合。编码器在实际查询揭晓前发送 $N$ 个符号中的一个。解码器根据符号及 $t$ 选 $a\in[0,1]$，读取一次 $v-as+\sigma G$（独立标准正态 $G$），估计 $z-tu$。允许独立协议随机种子；要求每个允许查询的期望平方损失分别至多 $r^2$。

$N_*(T;r)$ 表示最小字母表大小。以下区间分别约束 $\log N_*/\log(1/\varepsilon)$ 的下极限和上极限。最坏题集先在每个 $r$ 对所有同基数子集取上确界，再考察极限。$Q_P=\{j/P:0\le j\le P\}$，$P=\lceil\varepsilon^{-\kappa}\rceil$，$0<\kappa<1/4$。

| 题集 | 本轮核对后的指数界 |
| --- | --- |
| 均匀 $Q_P$，一般协议 | $[7/8+\kappa/2,\min(1,7/8+\kappa)]$（沿用原分支） |
| 最坏 $P+1$ 点，一般协议 | **$[\max(25/28,7/8+\kappa/2),1]$**，在 $0<\kappa<1/28$ 严格抬高旧下界 |
| 指定 $\kappa=1/8$，均匀与最坏分别计算 | 两者目前均为 **$[15/16,1]$**；尚无匹配界或极限存在证明 |
| 最坏三个移动点，一般协议 | **$[25/28,15/16]$**；指定 $\{0,\sigma,1\}$ 也满足这两个界 |
| 固定含两端点的有限题族，以及含两端点的最佳 $P+1$ 点 | $7/8$（沿用旧解） |

最坏集的新下界来自将 $\{0,\sigma,1\}$ 补满到 $P+1$ 个不同查询。相反，围绕这三个中心、半径至多 $r/(16h)$ 的点云可包含任意多个不同查询，仍可用三点上界，其中 $B=\sigma\sqrt{8\log(1/r)}$、$h=\sqrt B/8$。例如加上 $k r/(32Ph)$，$1\le k\le P-2$，便得到恰有 $P+1$ 个不同查询的增长题集；其一般协议区间仍为 $[25/28,15/16]$。这样的增长题集与含端点最佳点集的 $7/8$ 已严格分开。$\kappa=1/8$ 时，均匀网格横跨整个区间，其内点间距还大于 $\sigma$。

## 三个动作如何进入证明

在下界中，固定消息和种子，按查询 $0,\sigma$ 的两个传感器箱号建立二部图。一条边的好状态占用质量至多 $C\sigma r^2$。当两动作接近到 $\sigma$ 以内，单行便足以限制状态。当动作跳变时，四条边组成矩形，两个一元读出的混合差抵消，$s+e^s$ 的混合差却有正的显式下界。远查询 $1$ 限制每个窗口里的边数。按行列度数分组后，四角计数给出

$$
N_*(\{0,\sigma,1\};r)\ \ge\ c\,r^{-2}\sigma^{3/7}/[\log(2/\sigma)]^{12/7}.
$$

上界使用三个整数数位。查询 $i$ 选动作 $i/2$；其传感器投影能区分另外两个数位，而待估的中心目标值恰好只依赖这两个数位。这样即使两查询在时间上几乎重合，也能用不同动作读取同一条消息。平移覆盖把离散中心推广到源的整个支撑，切线近似只用于控制观测保护间隔。所得上界为 $C r^{-2}B^{1/4}\log(1/r)$。[四角与指数混合差](MOVING_TRIPLE_LOWER.md) · [度数选择](DEGREE_REFINEMENT.md) · [有限确定覆盖](TRIPLE_CODE.md#a-finite-deterministic-covering-list-with-no-exceptions)

## 一般增长题数的另外三个界

- 任意固定 $m\ge2$ 个**移动**查询的最坏上指数至多 $1-1/[8(m-1)]$，常数可依赖 $m$，对位置一致。令 $L_r=\log(1/r)$。$2\le m\le L_r/(1000\log L_r)$ 时还有 $N_{\rm worst}\le C r^{-2}m^2L_r\exp[-L_r/(100m)]$。故 $m=o(L_r/\log L_r)$ 时与直接缓存相差的位数趋于无穷；当 $m\to\infty$，归一化首项仍可能为 1。这一步使用可变长度的整数数位，证明中显式跟踪了 $m$ 依赖。[任意位置的编码与计数](WORST_MENUS.md)
- 宽度 $65536\sigma$ 的等距 $P$ 点云加上查询 $1$，已有一般协议下界 $c r^{-2}\sqrt{\min(1,P\sigma)}$。换成整个这样的收缩区间加 $1$，上下界同阶为 $\Theta(r^{-2})$。旧的点云下界要求宽度至少 $r^{1/2-\gamma}$，其中 $\gamma>0$ 固定。这里的常数是充分条件。[临界宽度的证明](CRITICAL_CLOUD.md)
- 在均匀 $Q_P$ 上，若每条正质量消息的动作表中都有一对动作距离 $O(\sigma)$，即使是哪一对由消息和种子决定，$\kappa\le1/6$ 时也要 $\Theta(r^{-2})$ 个符号。因此在指定 $\kappa=1/8$ 路径，任何使用 $o(r^{-2})$ 个符号的协议，都必须以趋于一的概率让**所有**动作对避开任一固定倍数的噪声尺度。这给候选改进编码提供了可检验的必要条件。[动作碰撞概率的定量界](ACTION_PAIR.md)

## 远端依据与核验

2026-12-02 UTC 首次 fetch 取得 79 个远端分支头，交付前又 fetch 取得 84 个。新增分支对应本日的 M2、M6、M7、M8、M9。三个 PR 头与已取回的 P6 分支头相同。当前独立分支从主索引提交 `26174d0` 建立，所有改动均在本目录。原 M3 起点在独立分支，故以下引用固定 SHA。

| 核对的远端材料 | 对本题的影响 |
| --- | --- |
| [原题范围及主索引](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md) · [固定有限题族](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M1_M2_M3_M4_FRONTIER.md) | 固定有限题族和完整区间的旧结果提供两端参照。 |
| [固定三点的早期构造](https://github.com/20171806011/EM-FloatFormer/blob/5396999567076eea25ea9a7e5d99c20fbb5f5cf9/research/one_read_continuum/THREE_AND_FOUR_QUERIES.md) | $\{0,\tau,1\}$ 的旧构造含 $1/[\tau(1-\tau)]$；取 $\tau=\sigma$ 会丢失其固定集合指数保证。 |
| [无对数网格反演](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/NO_LOG_PROOF.md) · [保护间隔与余数编码](https://github.com/20171806011/EM-FloatFormer/blob/9a38f46b3780847b35eae28e5edb62718181ed03/research/m2_m3_sharp_closure/M3_SHARP.md) · [指定 M3 起点](https://github.com/20171806011/EM-FloatFormer/blob/a0bc89a0aa88005b08dbe67992fd2c699f0efc3f/research/m3_grid_frontier/README.md) | 均匀网格一般界、凸图带匹配界、Lipschitz 动作与离散高度两类最坏结果均为旧结果。原文另有三个查询的有限闭环例子，须另证连续源占用量才能得到指数。 |
| [12 月 2 日预印本](https://github.com/20171806011/EM-FloatFormer/blob/0b977be114b9a0c3be791788ff930c436d065798/papers/finite_continuum_memory/paper.tex) · [本日独立 M2 分支](https://github.com/20171806011/EM-FloatFormer/blob/7352f2eb635885141bd15f04cc0e5893f931d74e/research/m2_dec02/README.md) | 预印本对仿射目标、固定 $\sigma/r=\lambda>2.289981080$ 给出 $\Theta_\lambda(\min(P/r,r^{-2}))$。M2 新分支收紧固定比值的连续查询门槛。本题目标有曲率，且 $\sigma/r\to\infty$。 |

## 从实际入口复现

使用 Lean 4.36.0 官方发布版（含同版 `leanchecker`）和 Python 3，在本目录运行：

```sh
python3 -B check.py
```

脚本在临时目录编译每个 Lean 模块，逐个重放其声明，核对逐定理公理输出，再运行两个 Python 复算。数学界在本文中均指书面推导；内核覆盖的精确命题与连续部分的分界列在下表链接中。[覆盖映射](COVERAGE.md) · [构建命令及完整公理输出](LEAN_CHECK.txt) · [解码复算](results.json) · [图计数复算](degree_results.json)

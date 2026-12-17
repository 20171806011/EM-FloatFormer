# M3 曲线查询的记忆指数

移动三点 $T_r=\{0,\sigma,1\}$ 的已证指数区间为 **$[17/19,15/16]$**。四点 $\{0,\sigma,1-\sigma,1\}$ 的下指数达到 **$61/68$**，比三点的已证下指数高 $3/1292$。四点证明同时利用靠近两个端点的查询。均匀网格还得到一个关于动作分布的必要条件，适用于任意 $0<\kappa<1/4$。[三点的稀疏分块证明](MOVING_ADVANCES.md) · [四点的双端高度证明](FOUR_MENUS.md) · [网格动作匹配定理](GRID_ADVANCES.md)

源 $(s,v,z)$ 在 $[0,\log 2]^2\times[0,1]$ 上具有有界概率密度。令 $u=F(s)=s+e^s$，$r=\sqrt\varepsilon$，$\sigma=\sqrt r$。编码器在查询公布前发送一个符号。解码器依据消息和查询 $t$ 选择 $a\in[0,1]$，读取一次 $v-as+\sigma G$，估计 $z-tu$。$G$ 为独立标准正态。允许独立的协议随机种子，每个查询的期望平方误差均须至多 $r^2$。$N_*(T;r)$ 是所需的最小字母表大小。

表中左右端点分别约束 $\log N_*/\log(1/\varepsilon)$ 的下极限与上极限。最坏菜单在每个尺度上先对指定基数的所有菜单取上确界。均匀网格 $Q_P=\{j/P:0\le j\le P\}$ 取 $P=\lceil\varepsilon^{-\kappa}\rceil$。

| 查询集合 | 下指数 | 上指数 |
| --- | --- | --- |
| 移动三点 $T_r$，或最坏三个移动点 | $17/19$ | $15/16$ |
| $\{0,\sigma,1-\sigma,1\}$，或最坏四个移动点 | $61/68$ | $23/24$ |
| 最坏固定 $m\ge4$ 个移动点 | $61/68$ | $1-1/[8(m-1)]$ |
| 均匀 $Q_P$，一般协议 | $7/8+\kappa/2$ | $\min(1,7/8+\kappa)$ |
| 最坏 $P+1$ 个点，一般协议 | $\max(61/68,7/8+\kappa/2)$ | $1$ |
| 含端点的最佳 $P+1$ 个点，或含端点的固定有限集合 | $7/8$ | $7/8$ |

**三点。** 在同一高度带中，两个近查询的传感器箱构成二部图。把物理箱号分块，一端的活跃箱号稀疏时，可限制短边矩形数。对另一端相距较远的行，公共列的直径又受指数函数的混合差约束。将两种计数按动作距离 $d$ 合并，得到 $N_*\ge c r^{-2}\sigma^{8/19}/[\log(2/\sigma)]^{2/19}$，较基线 $25/28$ 严格提高 $1/532$。三数位编码仍给出 $15/16$ 的上界。非线性剪切的限制取决于完整乘积数位和传感器保护间隔等假设，详见证明。[新计数与编码分析](MOVING_ADVANCES.md) · [三数位上界](TRIPLE_CODE.md) · [原始几何归约](MOVING_TRIPLE_LOWER.md) · [原始度数计数](DEGREE_REFINEMENT.md)

**四点及最坏集合。** 同时按 $z/\sigma$ 和 $(z-F(s))/\sigma$ 分带，可用远端的高度数限制近端矩形的短边选择。一次筛选给出 $43/48$ 和显式对数损失。两端交替筛选后，对每个固定 $\gamma>7/17$ 且充分接近 $7/17$ 可得 $N\ge c_\gamma r^{-2}\sigma^\gamma/[\log(2/\sigma)]^{C_\gamma}$，继而得到 $61/68$ 的下极限。该论证给出三点到四点的严格下界增量，五点及以上沿用四点子集。最坏 $P+1$ 点的新界在 $0<\kappa<3/68$ 超过均匀网格下界。两种集合在 $\kappa=1/8$ 的区间仍均为 $[15/16,1]$。[高度筛选与迭代](FOUR_MENUS.md) · [固定及缓慢增长基数的上界](WORST_MENUS.md)

**均匀网格。** 令 $W_r=\sigma\sqrt{\log(1/r)}$。若以有正下界的概率，有至少 $\beta(P+1)$ 对互不共享查询的动作间距不超过 $A$，则 $Nr^2\ge c\sqrt{\min(1,W_r/A)}$。尤其当 $A=O(W_r)$ 时，需要 $\Theta(r^{-2})$ 个符号。动作表可有直径一，且最近两个动作的距离也可以达到 $W_r\gg\sigma$。一般协议的网格首项区间仍见上表。[定理、例子与权重条件](GRID_ADVANCES.md) · [原单对碰撞定理](ACTION_PAIR.md) · [临界宽度点云](CRITICAL_CLOUD.md)

## 云端复现

本分支从 `ff28dde18c3ac8bcd97bd5a3a90e76f164cdf337` 建立。分支推送和手动触发均使用 Ubuntu 24.04、Lean 4.36.0（核心提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）和固定 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。脚本先复现三项独立 Python 有限检验（`verify.py`、`verify_degrees.py`、`verify_sparse.py`），再根据实际导入建立全部 **27 个 Lean 模块（129 个公开定理）** 的拓扑编译顺序，以 `-DwarningAsError=true` 逐个编译并核验公开定理的公理输出（仅允许 `propext`、`Classical.choice`、`Quot.sound`），最后对每个模块执行 `leanchecker --verbose` 内核回放。已通过云端全量核验的运行记录为 [GitHub Actions Run `47009393903`](https://github.com/20171806011/EM-FloatFormer/actions/runs/47009393903)（验证提交 `0a43dd49fe9b53b26d407c0718dc036cfa501b1a`）。连续高斯与测度论模型（含 `GaussianMidpoint`、`RealAssembly`、`ExpGeometry`、`TripleFiber`、`GridFiber`、`GaussianRectangle`、`GaussianWindow`、`HarmonicGraph`、`GaussianGraph`、`MenuMinimum`、`GraphMinimum`）、稀疏分块与四点迭代（`SparseBlocks`、`FourMenuPowers`）、网格选对与负载分配（`GridSelection`、`GridDispersion`）、Bertrand/Chebyshev 素数基（`PrimeMenus`、`BoundedRadices`）及书面渐近极限的完整对应关系列在专表中。[工作流](../../.github/workflows/dec03-m3-lean-ci.yml) · [复现入口](check.py) · [覆盖范围](COVERAGE.md) · [完整回放记录](LEAN_CHECK.txt)

## 基线的远端依据

2026-12-02 UTC 首次 fetch 取得 79 个远端分支头，交付前又 fetch 取得 84 个。新增分支对应本日的 M2、M6、M7、M8、M9。三个 PR 头与已取回的 P6 分支头相同。12 月 2 日的基线工作从主索引提交 `26174d0` 建立，所有改动均在本目录。原 M3 起点在独立分支，故以下引用固定 SHA。

| 核对的远端材料 | 对本题的影响 |
| --- | --- |
| [原题范围及主索引](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md) · [固定有限题族](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M1_M2_M3_M4_FRONTIER.md) | 固定有限题族和完整区间的旧结果提供两端参照。 |
| [固定三点的早期构造](https://github.com/20171806011/EM-FloatFormer/blob/5396999567076eea25ea9a7e5d99c20fbb5f5cf9/research/one_read_continuum/THREE_AND_FOUR_QUERIES.md) | $\{0,\tau,1\}$ 的旧构造含 $1/[\tau(1-\tau)]$；取 $\tau=\sigma$ 会丢失其固定集合指数保证。 |
| [无对数网格反演](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/NO_LOG_PROOF.md) · [保护间隔与余数编码](https://github.com/20171806011/EM-FloatFormer/blob/9a38f46b3780847b35eae28e5edb62718181ed03/research/m2_m3_sharp_closure/M3_SHARP.md) · [指定 M3 起点](https://github.com/20171806011/EM-FloatFormer/blob/a0bc89a0aa88005b08dbe67992fd2c699f0efc3f/research/m3_grid_frontier/README.md) | 均匀网格一般界、凸图带匹配界、Lipschitz 动作与离散高度两类最坏结果均为旧结果。原文另有三个查询的有限闭环例子，须另证连续源占用量才能得到指数。 |
| [12 月 2 日预印本](https://github.com/20171806011/EM-FloatFormer/blob/0b977be114b9a0c3be791788ff930c436d065798/papers/finite_continuum_memory/paper.tex) · [本日独立 M2 分支](https://github.com/20171806011/EM-FloatFormer/blob/7352f2eb635885141bd15f04cc0e5893f931d74e/research/m2_dec02/README.md) | 预印本对仿射目标、固定 $\sigma/r=\lambda>2.289981080$ 给出 $\Theta_\lambda(\min(P/r,r^{-2}))$。M2 新分支收紧固定比值的连续查询门槛。本题目标有曲率，且 $\sigma/r\to\infty$。 |

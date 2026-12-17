# 核验范围与复现方法

主命题的量词为“一个预查询编码，对任意查询对，存在正先验质量的共同事件”，并允许两个查询重合。下面的模块证明组成这个命题的定量引理。最后将实际消息、后验及分辨率幂代入各引理的步骤使用书面证明。[命题、编码与拼接](README.md)

| 模块 | 实际内核覆盖 | 书面连接或限度 |
| --- | --- | --- |
| [Frame.lean](Frame.lean)，7 项 | 真实复数的四行强度、每题最多一行不达阈值、删除一行后两题仍共有一行、抽象常数取等例 | 将父提交的互补投影能量代入。[推导](FRAME.md) |
| [Anchor.lean](Anchor.lean)，4 项 | 对真实区间上的复 Fourier 积分平移，再将锚偏移与传感器相位精确抵消。双题实部阈值在每个完整锚相同的相对坐标上成立 | 将重复铺设的具体微格表代入局部函数 |
| [Near.lean](Near.lean)，10 项 | 任意源相对位置的中心化复积分、相位权的离散变差、互补行及其组合的 $16\alpha\rho$ 差界、同一相位上的双题实部传递 | 物理坐标到父提交微格积分的仿射换元、从能量选出一条大振幅正负组合。[近距离推导](NEAR.md) |
| [NearArea.lean](NearArea.lean)，3 项 | 在受限 Lebesgue 乘积测度上，由中心投影的振幅与差界得到两题实部同时达标的面积至少 $h\lvert J_0\rvert/(8\pi)$。两个投影可以依赖真实 $s$ | 将前一行的微格投影和参数作为输入。更大的 $1/6$ 面积份额有单独的书面弧长证明，主命题使用前一常数 |
| [MidPhase.lean](MidPhase.lean)，10 项 | 相对半相位的纵向好区、横向共同余弦块、周期计数和实际联合好集指标的二维迭代积分。中相位可为任意可测函数 | 用 $s=s_i+hz,\ v=\sigma y$ 作仿射换元并代入非零投影的辐角。[中距离推导](MID.md) |
| [FarPhase.lean](FarPhase.lean)，10 项 | 任意平移与正频率的实际周期积分，以及矩形上两相位均达到 $1/2$ 的事件面积至少 $h\lvert J_0\rvert/(8\pi)^2$ | 调整两题先后次序，将两个复辐角及频率代入。[远距离推导](FAR.md) |
| [KernelPair.lean](KernelPair.lean)，10 项 | 三个活动标签的总权界、实际复 Bochner 积分的组合、标签密度和中心化曲率矩、两题增益亏损的带误差转移、同一残差带贡献的乘积测度，以及在同一事件上筛选两种矩 | 父提交的有限支撑物理后验分式与外层高斯导数适用于复权重。具体似然、均方风险、全查询偏差及一致余项的代入见[后验推导](TRANSFER.md)和[冻结版本的覆盖](../m2_bayes_continuum/COVERAGE.md) |
| [SourceMass.lean](SourceMass.lean)，9 项 | 对任意三维可测事件，残差剪切保体积，归一化残差拉回物理源的因子恰为 $\Delta/2$。任意平移网格的完整格判据、总宽、不交性和有限求和均已核验 | 将局部双题相位事件、真实标签残差带和完整条带字段装入每个物理格，应用统一面积下界 |
| [Prior.lean](Prior.lean)，2 项 | 对原盒上显式密度 $c_\lambda e^{s+\lambda v}$ 的测度，任意支撑内可测事件的质量至少是三维体积乘 $c_\lambda$。另由三标签联合质量提取一个共同标签名及其下界 | 分别代入两种先验的归一化常数；统一展开、参数取整和足够小的 $r_0$ 由[主证明](README.md)给出 |

新目录共 **9 个 Lean 模块，65 项显式公理输出**。实际构建将警告视为错误，并对每个模块运行独立的 `leanchecker`。完整输出对每项均列出标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。两个从冻结版本重编的依赖不计入这 65 项。原模型端到端的单一 Lean 定理仍待形式化，表中给出每个接合处。[完整内核日志](LEAN_CHECK.txt)

## 构建

从本分支检出整个仓库，使用 [lean-toolchain](lean-toolchain) 声明的 Lean 4.36.0 和[父提交锁定的 lake-manifest.json](../m2_dec08/lake-manifest.json)。mathlib 的完整提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在本目录运行

~~~sh
(cd ../m2_dec08 && lake exe cache get)
./replay.sh > /tmp/m2-pair-lean.txt
cmp LEAN_CHECK.txt /tmp/m2-pair-lean.txt
python3 -B check.py > /tmp/m2-pair-numeric.txt
cmp CHECK.txt /tmp/m2-pair-numeric.txt
~~~

如果已有相同 SHA 的已构建 mathlib 工作树，也可指定该目录

~~~sh
M2_MATHLIB_DIR=/absolute/path/to/mathlib4 ./replay.sh
~~~

[replay.sh](replay.sh) 从旧目录的源码重建并重放 `Complementary` 和 `Gain`，然后对新目录中的每个模块实际执行以下两条命令。临时输出目录在 Lean 搜索路径首位，退出后自动删除。

~~~sh
lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
leanchecker -v "$mod"
~~~

## 数值与精确算术的独立检查

[check.py](check.py) 用整数枚举 624 个非零复向量的 $389,376$ 个有序输入对，逐类计数核对三行中确有共同行。物理后验部分采用原指数 $V$ 先验、实际内框、同一锚和同一量化格，直接计算有限高斯积分及外层得分。对 $n=128,256$ 各取重合、近、中、远四个题对；积分在同一真实标签带上累计两项导数都达标的样本网格权重。这八个样例中的最小比例为 0.067101，加倍网格后单状态的标准化增益最大变化为 0.00000571。高斯积分在八个标准差处截断，偏差只在有限查询上检查。全查询筛选、统一正质量和渐近的 $r_0$ 均由解析证明给出。[运行输出](CHECK.txt)

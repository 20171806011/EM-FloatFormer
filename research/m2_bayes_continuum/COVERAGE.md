# 证明覆盖与复现入口

定理及其量词见[主报告](README.md)。本地逐文件编译、逐模块内核重放覆盖 8 个模块和 60 个带独立公理输出的命题。下表列出哪些命题以 Lean 4.36.0 的真实测度、积分和导数表述，哪些跨模块步骤仍按书面证明连接。没有把单个概率不等式的核验记作整个连续协议已经端到端形式化。

| 证明步骤 | 内核覆盖 | 书面连接 |
| --- | --- | --- |
| 符号表在所有查询上的投影 | [Complementary.lean](Complementary.lean) 显式构造两行 $\pm1$ 系数，核验单位圆能量、任意前缀界、复数加权分部求和、实际复指数在单微格的积分，以及 `projected_bounds` 和 `projected_weighted` | $s=s_i+(j+x)\delta$ 的物理分格换元、以曲率残差的连续总变差界代入离散变差预算。[详细推导](COMPLEMENTARY.md) |
| 源依赖、无随机种子的标签 | [Gain.lean](Gain.lean) 中 `band_mass` 和 `band_first_moment` 对实际 Lebesgue 双区间给出质量及零一阶矩；[Assembly.lean](Assembly.lean) 的 `flatten` 给出两种先验的精确密度校正 | 从原 $Z$ 量化格到归一化绝对残差坐标，活动标签划分组成一个全源编码 |
| 核验使用的是真实贝叶斯读出 | [Assembly.lean](Assembly.lean) 中 `likelihood_mean` 将有正有限质量的真实加权测度归一化为概率，并给出均值的比值公式；`posterior_minimizes` 证明平方损失极小性。[GaussianCarrier.lean](GaussianCarrier.lean) 对标准高斯证明指数载波及其一阶矩、正分母和后验均值公式 | 对实际标签和固定读数代入相应似然密度；按读数与消息积分以恢复原模型的逐题风险预算 |
| 参考后验与平滑增益 | [BayesHarmonic.lean](BayesHarmonic.lean) 核验分式余项、任意有界可测函数的实际高斯平移和导数、误差平滑导数 $\le\|E\|_\infty/\sigma$。[Score.lean](Score.lean) 将实际得分导数恒等式证至线性增长的可测函数，适用于全线参考读出。[PosteriorExpansion.lean](PosteriorExpansion.lean) 的 `ratio_derivative` 直接把谐波分式接到真实高斯平滑导数，并保留非线性及曲率余项界 | 由具体标签密度得到后验分子分母，将互补表和曲率预算代入参考式。[详细推导](BAYES.md) |
| 从全线公式返回有界源支撑 | [Boundary.lean](Boundary.lean) 的 `full_v_section` 检查物理内框；`ratio_stability` 控制分子分母扰动；`localized_integral` 在真实标准高斯上控制任意固定阶的加权尾积分 | 将实际先验带指标的两个后验积分及第二次卷积依次代入内外层估计。[详细推导](BOUNDARY.md) |
| 原先验上的正质量及发散比值 | [Gain.lean](Gain.lean) 核验复相位选择、增益亏损与误差、精确偏差预算及双题筛选，并对宏观坐标测度与实际残差 Lebesgue 乘积作积分。[Assembly.lean](Assembly.lean) 的 `ratio_gap`、`query_integral` 核验最终比值和任意有限查询测度的积分 | 完整锚及完整残差格覆盖固定质量，$n$ 的取整、参数幂的渐近以及各部件组成联合可测的协议。[最终概率界](GAIN.md) |

## 如何重放

使用 Git 检出本分支，在本目录运行以下命令。[依赖清单](../m2_dec08/lake-manifest.json) 直接沿用固定父提交的 Lean 4.36.0、mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。已安装对应依赖时无需再次下载。Python 脚本仅使用标准库。

~~~sh
(cd ../m2_dec08 && lake exe cache get)
./replay.sh
python3 -B check.py
~~~

若已有该精确提交且已构建的独立 mathlib 工作树，可使用以下入口。脚本首先核对版本和依赖 SHA，然后将每个模块的 olean 生成到临时目录，执行 `lean -DwarningAsError=true -o <module>.olean <module>.lean` 和 `leanchecker -v <module>`。[复现脚本](replay.sh) · [实际完整输出](LEAN_CHECK.txt)

~~~sh
M2_MATHLIB_DIR=/absolute/path/to/mathlib4 ./replay.sh
~~~

[check.py](check.py) 独立用整数验证 2,047 个自相关系数，用有理数验证对称标签带的质量和一阶矩。浮点部分直接求积有限 $V$ 窗口的物理后验以及外层高斯得分，涵盖 9 个查询、8 个活动标签、3 个微格数。输出包括最强标签的增益减量、筛选偏差和加倍网格的差异；连续查询结论来自解析证明。[实际输出](CHECK.txt)

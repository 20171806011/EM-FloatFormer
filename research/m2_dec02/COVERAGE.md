# M2 核验范围

Ubuntu 24.04 上的工作流固定 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。脚本检查 Lean 源码、输出每条公开定理的公理、按依赖顺序逐个编译，再用 `leanchecker -v` 重放每个模块。源码和生成的数值模块遵循同一检查。每个进程结束后才启动下一个。输出中允许的标准公理为 `propext`、`Quot.sound`、`Classical.choice`。[工作流](../../.github/workflows/dec03-m2-lean-ci.yml) · [验证程序](verify_all.py) · [运行记录](LEAN_CHECK.txt)

| 环节 | Lean 定理及其输入 |
| --- | --- |
| 两个移位高斯的平方风险 | 给定两份密度加权的平方损失可积，`gaussian_risk_floor` 从移位正态密度和逐点配方推出实际积分风险下界。任意均值和噪声方差可书面平移和缩放到这里的对称单位方差形式。[BinaryRisk.lean](BinaryRisk.lean) |
| 连续重叠函数 | 在标准正态测度上定义 $H$，通过积分号下微分求出一阶、二阶导数，给出全实轴上下界和数值网格范围内的 $\lvert H''\rvert<2$。$H''(0)=-1/4$，倒数的弦线估计用的是 $u\mapsto1/u$ 在正半轴的凸性。[GaussianSech.lean](GaussianSech.lean) · [GaussianMoments.lean](GaussianMoments.lean) · [GaussianOverlap.lean](GaussianOverlap.lean) · [GaussianChord.lean](GaussianChord.lean) |
| 真实内层积分 | 高斯半轴积分、正的舍弃尾部、指数 Taylor 包围、逐次平方和双曲正割的有理表示，连同 $[0,8]$ 上 3,072 小区间的复合梯形误差。[解析推导](GAUSSIAN.md) · [GaussianNumerics.lean](GaussianNumerics.lean) · [GaussianNodeBound.lean](GaussianNodeBound.lean) · [NormalConstant.lean](NormalConstant.lean) |
| 从整数到实数 | 有理半径的有限整数递推向下包围高斯被积函数。分块证书的输入是外层证明使用的同一组整数表。`certified_node_lower` 的对象是真实 $H$。[递推和舍入](INNER.md) · [InnerNode.lean](InnerNode.lean) |
| 有理积分证书 | 旧的 257 和 1,025 个外层节点验证倒数代价与三角权二次矩的具体有理和。新壳使用 1,025 个节点，不等权检验使用 1,024 个右端点。数值模块检查逐格不等式、单调有效权及清分母后的严格余量。两端门槛使用向上取整的十进制值。[Quadrature.lean](Quadrature.lean) · [OuterIntegration.lean](OuterIntegration.lean) · [Variation.lean](Variation.lean) · [生成新权重](variation_certificate.py) |
| 多尺度与局部碰撞 | 原有七个离散模块给出三平移格、凸能量记账、均匀网格最小方差、含误差的三次排斥以及层号和颜色编码。新模块给出不等权反射不等式和齐次三次预算。对任意真实协议构造三种推送测度、证明尺度近似并从数值裕量排除远碰撞的完整应用见书面证明。[FlatEnergy.lean](FlatEnergy.lean) · [Geometry.lean](Geometry.lean) · [ShellWeight.lean](ShellWeight.lean) · [Shell.lean](Shell.lean) · [FlatTent.lean](FlatTent.lean) · [Packing.lean](Packing.lean) · [Signature.lean](Signature.lean) · [变分论证](VARIATION.md) |
| 有限查询到连续源 | 在 $\mathbb R^3$ 上以有界密度支配源测度。由有限查询的筛选质量、坏层期望及局部几何条件，推出 Markov 截断、签名、真实体积界及显式消息数下界。远距层同时属于两端时，全局赋色将 $(1+3J)^B$ 换成 $3^B$。文档列明输入、常数、实数取整与可测性条件。[连续组装](ASSEMBLY.md) · [Assembly.lean](Assembly.lean) · [AssemblyColor.lean](AssemblyColor.lean) · [AssemblyM2.lean](AssemblyM2.lean) |
| 过渡窗动作分散性 | Lean 检查从二次风险分割界到 (D1)、(D2) 的代数。两个观测密度的积分、Jacobian、随机动作集中事件和临界指数推论由书面证明完成。[Dispersion.lean](Dispersion.lean) · [DISPERSION.md](DISPERSION.md) |

**全模型的接口。** 源测度定理从逐点筛选及坏层能量界、正权查询的近点风险约束、局部远碰撞落在指定坏层的蕴含出发。支撑直线引理、从实际推送测度取得各项局部裕量、两种测试权的变分最优性和加噪模拟仍有书面环节。$N_*$ 的实际高斯协议可行集的定义及这些接口的全部实例化没有合成一条无假设的 Lean 协议定理。数值曲线的最优性只在 [VARIATION.md](VARIATION.md) 指明的测试族内成立。

**数学开放区间。** 对 $1\le\kappa D_\delta<1.621026597$，新的动作分散限制适用于任意读出，但一般协议的匹配指数仍开放。对 $1.621026597\le\kappa D_\delta<1.846213033$，已证斜率为 1，一致去除消息数下界中的对数幂因子仍开放。[全局证明](PROOF.md)

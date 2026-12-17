## 核验覆盖

Lean 工具链为 4.36.0，核心依赖仅 Std。运行 bash replay.sh，编译将警告视为错误，然后运行独立 leanchecker。lean.log 保存 23 项声明逐项公理输出和内核重放；只有 propext、Classical.choice、Quot.sound。源代码公开每项输入条件，不把前提当成已形式化结论。

* TagLedger.lean 中 shiftedSq、optimalWithinFibre、secondMoment、scoreCurvatureSplit 对任意有限加权纤维，在一般有序域所含的交换域运算下证明条件方差分解、带号交叉项与最佳常数读出。symmetricPair、oppositeTag、tagLossPolynomial 核验对称带与标签修正的代数。scoreInterior、normalizedCrossAbsorption 核验从局部下界和交叉项得到预算的代数步骤。
* posteriorQuarterCost、weightedLocalCutoff、globalAbsorb 等核验后验首尾质量的方差贡献、任意不均匀非负源权重下的账本求和与吸收。nonuniformExp、unstripPower、stripPower、priceAtFrontier 等核验一旦具备文中不等式，就能推出 9/10、6/7 与例外质量的指数；fineBandRisk 核验非均匀编码的最终常数余裕。fineMassNeeded 与 pruneFineCore 检查预算吸收和剔除三类尾部后仍保留正质量的代数；[稀有细锚必要性](CONCENTRATION.md)的参数选取与原概率计数拼接仍是书面证明。
* [下界](CONVERSE.md) 中的实际高斯卷积、二维 Fourier 换元/Plancherel、除以密度、边界及曲率后验的概率估计、Jensen 与完整非幂律计数仍是**书面证明**。有限条件纤维定理不是连续条件期望定理。[上界](ENCODER.md) 的实际标签质量、连续相位及高斯积分、物理坐标下的读数不可或缺性，以及与真实源的整体接合也是书面证明。**没有**声称在 Lean 中从连续模型端到端推出本文定理。
* python3 -B check.py（仅标准库）输出 CHECK.txt：有理指数网格、独立二维高斯和相位积分、真实指数 V 先验下固定种子的均匀和非均匀两种构造。两种诊断均实际比较加入标签前后的有符号真实风险，未把正部导数当作噪声节省。有限样例不替代连续证明。

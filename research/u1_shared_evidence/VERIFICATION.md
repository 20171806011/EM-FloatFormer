# 核验记录

本次 CPU 核验覆盖有限缓存的决策定理、若干复数与实数恒等式，以及两种生成模型下的数值对照。两种模型的后验推导、频率格判据、中心极限定理的应用、四维高斯极值的应用及线性码率编码定理均有书面证明，见[研究入口](README.md)。

## Python

在本目录运行以下命令。记录使用 Python 3.12.7、NumPy 1.26.4、SciPy 1.13.1、mpmath 1.3.0，随机种子为 20261130。

~~~sh
python -m pip install -r requirements.txt
python verify.py --output verification-rerun.json
~~~

默认参数运行完成，退出码为 0。从待提交目录再次独立运行默认参数后，按 JSON 解析逐字段比较，结果与[存档](verification.json)完全一致。不同平台的数学库可能产生末位浮点差异；脚本给出了逐项容差和蒙特卡洛标准误。

| 核查 | 实跑内容 |
| --- | --- |
| 复高斯后验 | 65 位十进制运算直接积分与 Bessel 后验均值之差为 $3.56084\times10^{-66}$。A 的三组直接三维积分与解析式相差至多 $2.22\times10^{-15}$。 |
| 频偏与导频位置 | 三组单导频及四组固定总能量的多导频检查。$\omega_{\max}=\pi,\ \tau=(1,2)$ 时，一组给定观测的 B 后验均值约为 $(0,0.32176651)$，A 两项均在解析零点。 |
| 一位、两位有限样本最优值 | 两种模型共八组。每组七个经验样本，分别穷举动作表与编码分区；相同动作网格上的最优值最大相差 $2.78\times10^{-17}$。另按每个编码分区内的合成相量求出连续动作经验最优值。 |
| 独立留出集 | B 的六组对照各以一万样本选动作表，以另外两万样本比较后验预测得分和隐藏真值实现的得分。BER 换算取 $\delta=0.4$。 |
| 固定位前因子与线性率 | 三组 SNR 求积；题数 12、48、192 的块长检查；四组指数倾斜通道核对，每组十二万抽样。A 的四面体表在有限块长处报告实现值。 |
| 单题闭式结果 | 三组等导频与业务 SNR、两档缓存，一共六行。每个模型、每组 SNR 使用九万个样本；同一组样本用于比较两个缓存预算。 |

## Lean

从本目录运行。有限码本的纯标准库文件可独立检查。扩展文件使用固定版本的 Mathlib；新环境可先准备依赖和编译缓存。

~~~sh
lean -DwarningAsError=true FiniteEnvelope.lean
lake update
lake exe cache get
lake env lean -j4 -DwarningAsError=true U1Routing.lean
~~~

[FiniteEnvelope.lean](FiniteEnvelope.lean) 在本机 Lean 4.36.0 编译通过，输出见[独立码本定理公理清单](finite-envelope-axioms.txt)。源文件也在 Lean 4.30.0 作过独立核验，两条定理的公理列表均为空，校验数均为 505024。两条定理允许任意有限非空二叉树；取 $2^b$ 个叶子并以逐样本后验效用作叶子分数，即得到码本最大值由某个实际动作表取得，且其分数支配所有候选表。

[U1Routing.lean](U1Routing.lean) 用 Lean 4.36.0 及 Mathlib v4.36.0（提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）在本机预装的依赖缓存上编译。启用 `-DwarningAsError=true`，退出码为 0。13 条声明的 `#print axioms` 均仅列出 `propext`、`Classical.choice`、`Quot.sound`。两个已核验文件均无 `sorry`、`admit` 和自定义公理。[原始内核输出及本机命令](lean-axioms.txt)

| 内核核验的内容 | 对应声明 |
| --- | --- |
| 每个编码的分数上界、取到最大值、可测性、可积性与期望最优性 | `score_le_envelope`、`encode_attains`、`measurable_envelope`、`measurable_word_event`、`integrable_envelope`、`expected_book_optimal` |
| 一位二选一与加入一个对称符号坐标的效用界 | `binary_advantage`、`add_sign_coordinate` |
| 复平面上单位模动作的最优一阶矩及达到条件 | `unit_action_bound`、`unit_action_attains` |
| 共用导频的功率乘积、协方差矩恒等式、代入复高斯功率矩后的严格正性 | `shared_power_product`、`common_power_covariance`、`gaussian_power_covariance_pos` |

协方差引理中的独立矩分解和复高斯功率矩由正文从观测模型导出。机器证明核验了这些矩条件如何推出正协方差。

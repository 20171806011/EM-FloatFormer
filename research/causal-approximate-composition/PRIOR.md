# 基线、相关工作和本包实际增加的内容

本研究对应有限模型中的近似因果充分性。这里的等级指 LV5 研究目标。没有改名或发版。所有对比均限于所列文件、固定提交和选读文献。未做全文穷尽检索，未向任何外部作者询问，不作优先权断言。

## 仓库去重

[上游读取记录](records/upstream.json) 包含 20171806011/EM-FloatFormer 的分支、提交号、文件路径、链接及可用的 Git blob 标识。通过 GitHub 连接器对分支分页读取。下表是工具时钟的 UTC 时间，分页过程不保证原子快照。

| 2026-12-12 UTC | 本轮见到的不同分支名 | 最初 19 个对照中所见变动 |
|---|---:|---:|
| 05:52:42 至 05:52:44 | 588 | 0 |
| 07:33:36 至 07:33:39 | 600 | 0 |
| 09:11:47 | 610 | 0 |
| 10:10:25 | 616 | 0 |
| 11:07:50 至 11:07:53 | 621 | 0 |
| 11:51:39 至 11:51:42 | 621 | 0 |

六次读到的主线都是 [26174d02](https://github.com/20171806011/EM-FloatFormer/tree/26174d029899674a6e0844bcbc3f8ab0b060073e)。19 个对照的原文件读取来自同日 02:59 至 03:00 的前一轮工作。另保留 9 项较早读取和分批选取的 5、12、10、6、5、7 项 README。第六次分页读取时，前五次对照用过的 66 个分支的提交号均与所记值相同。分支数是所见名称的数量，未逐一审查所有分支的源码。比较时没有执行仓库里的外来程序。

* [A 部分公开时钟](https://github.com/20171806011/EM-FloatFormer/blob/291275cd0a46083406a007974639ba32011b1bc1/research/causal-rotation-partial-clock/README.md)、[B 随机时钟](https://github.com/20171806011/EM-FloatFormer/blob/7fc10f5ea4d7a7ea255b9e369e71d76363a13de1/research/causal-rotation-random-clock/README.md)、[C 主动证据](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/README.md)、[二元回声](https://github.com/20171806011/EM-FloatFormer/blob/5acbe4d872d136f8fde60bbd1682a63a322c4bbf/research/causal-binary-echo-gate/README.md)、[置换校准](https://github.com/20171806011/EM-FloatFormer/blob/d738009bb16d5db5be8aa5deec3f82a5f820f38c/research/causal-permutation-calibration-cache/README.md)、[布线漂移](https://github.com/20171806011/EM-FloatFormer/blob/43cacb3f8d1366cc92fc02f1fa4771a6dd907396/research/causal-one-swap-drift-evidence/README.md)、[全局随机带](https://github.com/20171806011/EM-FloatFormer/blob/0ebd674ba05a0255d745c8fcb110b187f6672fec/research/causal-global-random-tape/README.md) 固定了比较中的观察时序、记忆切口、共同实施和收费问题。本包不分析私有种子的全局承诺域，也不研究连续两次读取的校准或布线漂移。
* [闭覆盖](https://github.com/20171806011/EM-FloatFormer/blob/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers/README.md)、[风险前沿](https://github.com/20171806011/EM-FloatFormer/blob/e5ce95b5545830fa8e759c2bc9b921bc1b5bc073/research/causal-sufficiency-risk-frontier/README.md)、[主动风险区域](https://github.com/20171806011/EM-FloatFormer/blob/f23bb0b1f672efca787e19121297ede81ddc30a7/research/causal-active-risk-region/README.md)、[共同写者下的实验比较](https://github.com/20171806011/EM-FloatFormer/blob/3063716b535dd851e1918aecc3c710d92f679edb/research/dec09_dynamic_experiment_comparison/README.md) 已有共同策略、受限转移和多维风险的前提。本包继续区分同一套读写表与按任务或隐藏状态选表。有限树的 Bellman 递推、共同策略量词和一般区间覆盖本身不列为本包的贡献。
* 最接近的是 [前一轮精确组合](https://github.com/20171806011/EM-FloatFormer/blob/baa0a50c9f85a32f969edce2000cbd4f22b71e6b/research/causal-module-composition/README.md)。该工作已经使用标记出口、正支撑、出口费用峰值，给出固定写入的单次总变差线性证书和有序费用下的标量记忆解。这里重新写出所需基础，从有限折点比较推到任意前后环境的**最小加性误差**，并求出模式选择和有限宽度的紧代价。上一轮的封存目录和归档不需要加载。
* [硬能量证据时钟](https://github.com/20171806011/EM-FloatFormer/blob/cc056db1bd140123a3b0864de99083f13fdb1844/research/causal-hard-energy-evidence/README.md) 研究主动选择证据所需的硬能量。[共享随机带的合取](https://github.com/20171806011/EM-FloatFormer/blob/72696102c073aa3dcddf4746a26d19e1ae6c3f68/research/causal-global-tape-and-composition/README.md) 研究共享随机性组合。这里的 [三张票试验](ADAPTIVE.md) 比较相同总变差的两行实验，在指定票价下做恰好两次调用，优化的是包络的反馈增益。
* [经济签名](https://github.com/20171806011/EM-FloatFormer/blob/16b834a3872460aaa79d312795cd6aac3b287744/research/causal-economic-signature/README.md)、[预测与证明的可达性](https://github.com/20171806011/EM-FloatFormer/blob/a809e5d189d82baf6e90743f9317cbabb53a5d42/research/causal-root-exposure/README.md)、[缺失记录](https://github.com/20171806011/EM-FloatFormer/blob/3c89d26456cd572e875d736bf4646801f9b45e73/research/causal-support-holes/README.md)、[稀有记录](https://github.com/20171806011/EM-FloatFormer/blob/d7e9b2fd7b9ec3b8ae7a617d338d44b04df7fc94/research/causal-rare-receipts/README.md)、[见证维数](https://github.com/20171806011/EM-FloatFormer/blob/0f874f6a6f80d67bda3b16139e5a3e747b44588f/research/causal-receipt-dimension/README.md)、[二元读出见证](https://github.com/20171806011/EM-FloatFormer/blob/b948d1241923473f5030db456e4999b208906818/research/causal-binary-exposure/README.md) 研究不同价目表下的预测、证明和共同策略所需的历史子集。二元前缀的两个结果只检验一套给定表的误差包络。它们不限制预测问题中要一起约束的历史数，不能把对偶见证缩成两条历史。
* [保护旧规则](https://github.com/20171806011/EM-FloatFormer/blob/10a2fef83fb17ae1d48e04b2eafafd810ea2e4a2/research/causal-safe-code-capacity/README.md)、[物理板半径](https://github.com/20171806011/EM-FloatFormer/blob/f7308d2f901bcf6957d85a4db38a525ae07f326a/research/causal-physical-margin/README.md)、[批量写入](https://github.com/20171806011/EM-FloatFormer/blob/f2689c59414a465acf0ce695235dde451dd1958e/research/causal-batched-writes/README.md)、[批量写入的局部障碍](https://github.com/20171806011/EM-FloatFormer/blob/b25268dd5644093afb0f63fdb26aa4a3f5406255/research/causal-batch-obstructions/README.md) 约束板上每次物理改写。这里的名字是一次接口可传递的有限符号，顺序费用和读写许可由世界另行给定。本包没有推导部署板的更新时限。

* 第五次选读的[有限提示局部界](https://github.com/20171806011/EM-FloatFormer/blob/0613cb1e0d6b4e84f22205cf4216b2ead385e273/research/causal-finite-hint-locality/README.md)、[分拍写入额度](https://github.com/20171806011/EM-FloatFormer/blob/54686208a0ef497dfcc2d2aa735e59fbf3bc6e1e/research/causal-timed-capacity/README.md)和[提示树因果取整](https://github.com/20171806011/EM-FloatFormer/blob/d537e4875063dd3d938e782f255b0d856fe1581b/research/causal-tree-rounding/README.md)分别研究子码本、各拍翻位上限和前缀实体板的兼容性。[中性读数](https://github.com/20171806011/EM-FloatFormer/blob/f754d9f3a1d3fe62971c7e31e8f972b1cebb2bbe/research/causal-neutral-read/README.md)把一次付费独立信息用于改变传感器选择的随机性。[延后方向菜单](https://github.com/20171806011/EM-FloatFormer/blob/5fe67d2f2428a09f7ad0bfe850991c348c79925d/research/finite-late-direction-menu/README.md)用一个相位比特回答不同投影。下文的共同表问题限定有序账单和不可见的第二笔费用，私有随机化本来就允许。精确的两道阈值和严格小于 $3/2$ 的共同宽度比来自这一特定世界。

* 封存前补读的 [Q19 资源证书](https://github.com/20171806011/EM-FloatFormer/blob/59aed813784beb13b9216dd387342944006fa0da/research/dec09_resource_certificate/README.md) 已构造逐任务最优分数、统一验证分数相同而共同记忆资源选择不同的系统。共同实施这一量词问题本身已有先例。这里另求同一个随机读者在两个后缀上的额外代价、有序硬收费下的共同宽度和题库最小值。[噪声记录](https://github.com/20171806011/EM-FloatFormer/blob/b4454ee4197bd8a9852fa47f645abcd750d29d7f/research/causal-rotation-round3-risk/README.md) 研究闭区间噪声、因果联合义务和网格转移。[Q18 写前探针](https://github.com/20171806011/EM-FloatFormer/blob/de6b3d333ff33cec3188b24b6c0c06b4256a707c/research/dec09_q18_feedback_probe_before_write/README.md) 检查一张物理修正能否兼容多个接收器。[Q10 组合证据](https://github.com/20171806011/EM-FloatFormer/blob/aab37f1373d15274bcc0ba578312725c2debb0c7/research/dec09_q10_composed_evidence/README.md) 区分正确回答与定位证据。在本包中“测试”是后续概率对，限制的是其右行非零原子，题库不能给读写器传输任务编号。另三项选读的标题和固定文件见上游读取记录。

## 最接近的数学工具

**二元实验和近似充分性。** [Liese](https://www.kybernetika.cz/content/2012/4/690) 讨论凸散度、充分性与 Le Cam 亏损的关系。[Jenčová 的定理 5](https://arxiv.org/pdf/1110.4792) 已经给出二元实验加 $(1+t)\epsilon$ 的检验曲线比较。[Kaissis 等的定理 2](https://arxiv.org/pdf/2406.08918) 在隐私机制比较中也给出同型平移。把两行容差分开是自然的带权比较。若只看等额平移，在本包记号下所需最小值是

$$
D=\max_{e,z\in Z_B}\frac{\phi_{A_e}(z)-\phi_B(z)}{1+z}.
$$

由 [MARGINS.md](MARGINS.md) 直接有 $D\le d_*\le2D$。任一总额为 $d$ 的分摊都被 $d(1+z)$ 覆盖，反向可以用 $(D,D)$。本包的问题固定**相同的根权重**比较两个最坏增量，允许支撑良好的前缀依结果选择本次输入。求的是左右容差之和的最小值。二元反证还要照顾单向支撑与不能取到上确界的情形。这个比较层允许给出统计分摊，不会自动产生服从写入和路径费用约束的物理模拟器。

**任意续接。** [Dong、Roth 与 Su 的定理 3.2](https://arxiv.org/pdf/1905.02383) 给出检验曲线的自适应组合。[Doroshenko 等的引理 2.1](https://arxiv.org/pdf/2207.04380) 给出正部散度曲线的表示。使用曲线与独立乘积描述串接已有这些基础。标量 $1-(1-d)^n$ 的紧界也见 [Bian 与 Abate](https://arxiv.org/html/1701.04547v3) 的近似概率迹工作。关于总变差与其他检验界的并用，可参阅 [Ghazi 与 Issa](https://arxiv.org/html/2311.01553v2)。自适应与非自适应的差异已有 [Dong、Durfee 与 Rogers](https://arxiv.org/abs/1909.13830) 和 [主动假设检验](https://arxiv.org/abs/1211.2291) 等不同模型的研究。我们只主张本文给定计划、观察权限、后缀族和硬预算下的具体界。

**有序模型。** [Cohen、Grinshpoun 与 Weiss](https://arxiv.org/pdf/2207.07916) 已研究有限支撑的单侧 Kolmogorov 近似。严格费用、零宽限、单次总变差的标量优化与之直接相连，见 [DISCLOSURE.md](DISCLOSURE.md) 的双向归约。区间击中数等于最大不交数是经典 Gallai 定理，可参看 [定理 1.6](https://arxiv.org/pdf/2303.16240)。二次目标与多种凸目标的同时最优化也有更一般的[主序和多面体理论](https://arxiv.org/html/2201.06596v2)。本包另行证明如何从真实费用和检验曲线推出前缀约束，如何把合格分布实现为共同读写器，以及由此产生的最优宽度、分支与公开时机的变化。

**本包的物理匹配部分。** [MATCHING.md](MATCHING.md) 把有序模型的统计判据实现为一个事先给定、只有二元标记的有限任务族。匹配针对允许共同重设计后的最小记忆。[BREAKPOINTS.md](BREAKPOINTS.md) 和 [COMMON.md](COMMON.md) 对同一账单过程求出整个风险曲线及其逆，并允许两道约束来自两个不同任务。[PROBES.md](PROBES.md) 改变列题时机，求出来源未知时有限题库的障碍、带原子下限时的最小题数和失真。这里没有把一般的有序耦合、正部曲线或区间贪心法作为新的定理。

文中涉及的上界、反例和构造均给出本包内的证明或明确标注的计算，不将文献中的通用性质计作独立的新结果。[LIMITS.md](LIMITS.md) 说明可转移的范围。

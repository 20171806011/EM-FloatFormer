# 固定来源、核验入口与证明边界

## 一、与已有工作的关系

以下为用 GitHub 连接器按完整提交号实际读取的 README 快照。每个链接都固定到相应提交，第二列是返回的文件对象 Git SHA。限定新意时以这些同题结果为比较对象，不主张全球首创。

| 已核对的来源 | README 的 Git 对象 | 沿用与推进 |
|---|---|---|
| [第四轮固定基线](https://github.com/20171806011/EM-FloatFormer/blob/a0344247eee08634210e6edacb76aae55e3b0156/research/causal-rotation-round4/README.md) | `df9111452c1c8f47f1f73fc795de8eb7a0e99bdc` | 固定连续噪声旋转、公开时钟与自主时钟的比较。此版本自主时钟只给出 $\Omega(T^5/(\log T)^4)$ 至 $O(T^5)$，本文完全不以其后续闭合为前提。 |
| [总路线](https://github.com/20171806011/EM-FloatFormer/blob/1037a579361b7e57f76b57c55f20b9e962b0e7a9/research/universal-causal-sufficiency/README.md) | `131af44cbc72d651138575abe9e383cd96b07f7d` | 已提出从实验能力和有限资源讨论因果充分性的目标。本文给的是有边界的有限类结果。 |
| [闭合覆盖 §3](https://github.com/20171806011/EM-FloatFormer/blob/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers/README.md) | `b432f3380aa3d645ecf21b301df441cce991345b` | 已明确完整开环联合测试相同蕴含反馈测试相同，也已处理零额外风险。本文不把这两个事实当作新发现。 |
| [覆盖核心](https://github.com/20171806011/EM-FloatFormer/blob/113cc57906d64b3a366940d68512d8bff22c8eaf/research/causal-sufficiency-cover-core/README.md) | `8b21b4f89f955c3b3b40015dd67184a5e51b4593` | 擦除读数、答案律相同但所需测量不同、子集兼容性已有先例。本次另要求所有固定实验的解码风险一致，分析这种条件何时仍会失败。 |
| [风险前沿](https://github.com/20171806011/EM-FloatFormer/blob/e5ce95b5545830fa8e759c2bc9b921bc1b5bc073/research/causal-sufficiency-risk-frontier/README.md) | `c68d63cc9f331b6e8ac411a04902bf1e2c0c7cca` | 已有整套后缀风险向量、忘记投币与保留种子的差别，以及写入前后共用种子的中心辐射图。定理 8 的种子在旧标签确定后才产生。 |
| [地址审计](https://github.com/20171806011/EM-FloatFormer/blob/aeb99117b5a3ae64fb84aed53f9a7dd5c67da7c1/research/causal-sufficiency-address-audit/README.md) | `a6105b2d3bf3f8c65eaf47214ffa8e82b37f53cf` | 冻结分组的幂和代价、无种子与无限保留种子的端点已知。本文新用总命中与最小命中的联合不等式，覆盖 $0<g<1$ 与有限种子及不同基准风险。 |
| [主动风险区域](https://github.com/20171806011/EM-FloatFormer/blob/f23bb0b1f672efca787e19121297ede81ddc30a7/research/causal-active-risk-region/README.md) | `f0cc8e73509b5f3dacf85cc5a07c2632ffe6a44d` | 已有多条成功路径、耦合分数覆盖与寄存器重写校验。这里从开环误差推出反馈风险界，另给出带写入边的词覆盖递推。 |
| [观测耦合](https://github.com/20171806011/EM-FloatFormer/blob/038cdba572760da95b86ad08f38b33cc22ac45e1/research/dec06_observation_coupling/README.md) | `5b740e33704c06f0c8bdcad88db573169dea899a` | 目标和读数边际分别相同仍需记忆，已有实例。本次求逐词预算下的最坏合并损失，并给出固定核的双策略界。 |
| [最小取证请求](https://github.com/20171806011/EM-FloatFormer/blob/9b8eaccc342f148ecd54a2fa1ed81b4aa285b011/research/dec09_minimum_evidence_requests/README.md) | `ac15d9eafd526737588f9faf3dc93f2bda0d39e4` | 已区分所需读数个数与读哪些位置。这里允许带噪的随机动力学、非零风险和后揭问题。 |
| [预测充分性](https://github.com/20171806011/EM-FloatFormer/blob/29307fa7d2587597a5f5ddfee646ee0d7b9229a9/research/dec09_q14_predictive_sufficiency/README.md) | `ac9639fb733c8f2c22581e7e07cd3a0bf3f489fa` | 已有给定测量视图的行空间判据。本文检验所有固定实验下报告损失的列差，以及默认损失在物理反馈下是否变化。 |

行动条件下的预测测试和输入输出通道的因果状态可参看 [Littman、Sutton 和 Singh](https://proceedings.neurips.cc/paper_files/paper/2001/hash/1e4d36177d71bbb3558e43af9577d70e-Abstract.html) 与 [Barnett 和 Crutchfield](https://arxiv.org/abs/1412.2690)。[Castro、Panangaden 和 Precup](https://ijcai.org/proceedings/2009/276)讨论部分可观测环境下的轨迹等价。[Subramanian 等](https://www.jmlr.org/papers/v23/20-1165.html)讨论近似信息状态。完美回忆下的实现权重与序列形式可参看 [von Stengel](https://doi.org/10.1006/game.1996.0050)。最大化独立样本间距离的量在势论中已有研究，见 [Farkas 和 Révész §5](https://arxiv.org/abs/math/0503427)。本文的推导自足，既不靠这些引文补证明步骤，也不把经典工具本身列为新结论。

## 二、如何复跑

本目录只包含源码、说明、两份执行记录及哈希清单。所有命令都在本目录中执行。运行已有工具时无网络依赖，无需改动工具目录。

```bash
bash verify.sh
```

该入口依次做四件事。

1. 检查 [SHA256SUMS](SHA256SUMS) 中每个文件。此清单便于对照收到的副本，本身没有外部签名。
2. 用 Python 标准库重新运行 [oracle.py](oracle.py)，将有理数结果与 [records/oracle.json](records/oracle.json) 逐字节比较。测试关闭字节码写入并要求启用断言。
3. 在新临时目录中按依赖顺序只复制本地 Lean 源码。逐个执行 `lean -j2 --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` 和 `leanchecker -v NAME`。解析每一个 `#print axioms`，拒绝超出所列范围的公理。最后在空白内核环境中用 `leanchecker --fresh -v Replay` 连同导入依赖复跑。
4. 将版本、命令、公理、复跑输出与退出状态标记组成的记录同 [records/lean.txt](records/lean.txt) 逐字节比较。退出状态标记在进程成功返回后才由 [replay.py](replay.py) 添加。最终一行应报告 118 条具名定理均通过。

只要 CPU 小例和清单检查可运行 `bash verify.sh --cpu`。要打印本次 Lean 全日志，可运行 `bash verify.sh --emit-lean`。审阅者修改源码后若有意跳过清单及旧 Lean 日志比较，可运行 `bash verify.sh --check-only --emit-lean`，此模式仍核对有理数记录。初始记录来自 `python3 -B oracle.py` 的标准输出，以及上述 `--check-only --emit-lean` 的标准输出。无论采用哪个入口，都不会原地替换保存的记录。

**实测工具链**　Linux x86-64，Python 3.12.16，Lean 4.36.0 发布构建 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，预装 [mathlib4 快照](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。版本由现有源码归档顶层目录及其 `lean-toolchain` 核对。Python 代码只用标准库。没有将 Lean、mathlib、二进制缓存或开发中间文件打包。

| 核对项 | SHA-256 |
|---|---|
| mathlib 源归档 | `0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f` |
| mathlib 的 lake-manifest.json | `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5` |
| lean 可执行文件 | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| leanchecker 可执行文件 | `2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798` |

[verify.sh](verify.sh) 默认读取 `../m2-tools/lean-4.36.0-linux/bin` 与 `../m2-tools/mathlib4`。挪到别处后，可以这样明确指定本机现有依赖。

```bash
M2_TOOLS=/path/to/m2-tools bash verify.sh
```

如果使用别处已建好的相同版本，将 `lean` 及 `leanchecker` 放入 `PATH`，并指定 `MATHLIB_ROOT` 指向已有 `.lake/build/lib/lean` 及包依赖的 mathlib 根目录。也可以在找不到默认构建目录时直接传入 `LEAN_PATH`。这个入口不安装工具，也不声称在另一台机器上重建了 mathlib。不同平台的版本输出可能不逐字节相同，审阅时可比较 `--check-only --emit-lean` 的输出。

## 三、Lean 内核实际核验了什么

[Replay.lean](Replay.lean) 通过导入关系聚合下列十一个证明模块。Lean 使用同一套内核重放声明，未使用独立实现的第二个内核。所有 118 条具名定理均有同名公理打印。`Active.nonempty_word` 不依赖公理，其余 117 条只列 `propext`、`Classical.choice`、`Quot.sound`。本地证明没有 `sorry`、`admit`、新增公理、`unsafe` 或 `native_decide`。源码扫描是辅助检查，实际依据是编译、内核重放和公理结果。

| 模块 | 条数 | 经核实的数学内容 |
|---|---:|---|
| [DecisionDual](DecisionDual.lean) | 11 | 有限混合风险集的非负分离、物理核 Bellman 值的下界与可达性、随机阈值充要式和确定性共同最优判据。形式化分离用 mathlib 的 Hahn–Banach 分离定理 |
| [KernelBridge](KernelBridge.lean) | 4 | 未归一化物理核到开环切片的风险恒等式、归一化、非负性和整合到共同策略上界的 `transfer_kernels` |
| [Sharing](Sharing.lean) | 9 | 从同一物理核整合到无需预设基准的 `bellman_common_iff`、完整联合律推出共同最优的 `joint_shared_optimum`、所有固定得分相同后的 `fixed_feedback_iff`、给定反馈下问题真值联合律不变的 `immutable_shared_optimum` |
| [PrefixCapacity](PrefixCapacity.lean) | 8 | 同一动作型和同一读数型下覆盖与整数分配的双向对应、递推极值和选择分支后的风险上界 |
| [CellLottery](CellLottery.lean) | 5 | 不同基准风险的混合权重、平方和界与反馈共同遗憾上界 |
| [ShiftPlant](ShiftPlant.lean) | 17 | 匹配质量分配、循环平移观测的两个边际和总变差、任意解码的命中上界、混合可达性与差值计算 |
| [LossMoments](LossMoments.lean) | 14 | 损失列零缺陷和零化子的等价、单点解码差值、正负部分归一化、双路线三分组的精确支撑值与双方遗憾代数 |
| [FixedScore](FixedScore.lean) | 7 | 单词上拼接默认与实际解码器、逐词误差放大、默认报告恒等式及三点平方损失例的关键代数 |
| [SeedBudget](SeedBudget.lean) | 16 | 任意实概率的联合命中不等式、盲控制下界、均衡分组代价与给定均衡映射时的命中率 |
| [SeedSynthesis](SeedSynthesis.lean) | 8 | 抽象风险表上的重排、条件抽样、一致命中及转移上界。重排使用可交换加法群作指标，并假定已有相应分组 |
| [Geometry](Geometry.lean) | 19 | 单纯形势函数极值、支撑等式、非均匀策略混合、逐对前缀界到遗憾的 `geometric_feedback`、对称信道概率与总变差代数及 `minimax_noise` |

**仍为书面证明的步骤**　Lean 已直接证明开环联合律和不可变真值两种充分条件，也证明了 Bellman 充要判据。尚未把全文和程序组装成一个总定理。可变字母表和排序合并算法、一般控制核与每一个下界构造的逐步装配、损失振幅的完整数值对偶式、两个策略的所有路径和终端律构造、最短路闭包和最小支撑线性系统、寄存器和写入图求解流程、跨旧切口共享种子、均衡映射的存在与任意有限指标的重编号、紧凑列空间算法、Python 实现和计算复杂度都仍需阅读相应的书面论证。Lean 中的 `tv` 使用正差之和，等质量分布上等于绝对差之和的一半。

## 四、独立有理数检查

以下计数来自 [本次执行记录](records/oracle.json)。这些有限回归测试用于查错。实概率与任意有限规模的结论依据前述证明。

* [evidence.py](evidence.py) 由物理核进行未归一化递推，按需要添加风险列，给出先验与混合策略。独立小例直接检查 12 个受控模型、36 个权重方向和 288 次取证表，逐个重算混合的风险、对偶价格与互补性。还区分公开环境、隐藏环境、后揭问题和提前揭示。
* 另用固定种子生成 72 个零至二阶段含一般损失的模型，将 Bellman 定价、最优策略混合、紧凑空间和逐对误差界放在一起检验。71 例中各历史的知情最优风险并不全相等，55 例存在严格正的合并代价，25 例的逐对界优于统一直径界。
* [spans.py](spans.py) 只保留线性独立的物理列。小例另枚举 24,576 个含终端回答的完整策略，核对预测、固定得分、自适应得分、遗憾与不可变性。80 阶段例直接处理紧凑状态，未枚举 $2^{80}$ 个固定词。
* 前缀递推另用 33,518 张完整取证表核对 684 组权重与 45 个齐次实例。带寄存器版本核对五种图，并另验 2,428 张旧历史写入图。平移构造在四个模型的每个非空子集上核对最优反馈解码。
* [weak.py](weak.py) 的损失表线性规划及双路线递推，对照 208 个独立的有理数有符号质量线性规划和一个受控读数核的 4,096 对取证策略。不可变真值的平方损失例另验全部 324 个策略。
* [geometry.py](geometry.py) 对 100 组问题用 14,300 个单纯形网格点检查，并构造四个完整可控物理模型。直接枚举取证路线后求最优后验报告，另用价格递推求得同样的极小极大值。网格本身不充当全局最优证明。
* 有限种子部分在七个有理网格上检查 7,813 个去重命中向量组合，涵盖十一个误差值。另核对 2,880 个带权抽样案例，其中 360 例把每个阶段的选择显式展开。有限网格不用于替代实概率上的不等式。

<!-- Dot2API Archival Provenance -->
- **Task Label**: P5 — P5: Stage 15 M3B.2c zero_gap_failure 深度机理审计与 Phase 1 最小 P0/P1 探针矩阵
- **Dot2API Task ID**: `task_eda0be0d5883ea42125de98729329914`
- **Subagent Engine**: ChatGPT Dot (`astral-6.2`, `reasoning_effort=ultra`)
- **Base Commit**: `5fcd0703663498f45af59b6260fd7032ea35c471`
- **Completed At (UTC)**: `2026-12-08T19:18:32.666744Z`

---

P5｜Phase 0 失败不能归为单因；建议只开一个最小的、预注册的 P0/P1 诊断。以下为公共代码审计与实验设计，未跑 GPU、未花费、未改仓库或提交。

三项容易误判的证据：
1. CPU 物理参考分数是有条件的正对照，不是盲端到端解码。参考路径收到家族、金标证据区间、目标种类/单位，JSON 证据字段复用金标；真实连续值才由 IQ 估计。因此它证明「沿指定坐标、在已知解题条件下，信息仍能提取」，不能证明宿主找得到证据、不靠标注识别任务，或 BF16 token 可供原宿主直接使用。[物理参考代码](https://github.com/20171806011/EM-FloatFormer/blob/5fcd0703663498f45af59b6260fd7032ea35c471/research/stage14_open_signal/stage15_train.py#L9384-L9483)
2. donor_repro 是与 donor 自己生成文本做等式，不是 donor 物理真值。若两边一贯输出同一个错误答案，它也可以是 1；pair_both=0 意味当前输出不可靠，单凭两指标还无法识别是哪种常量、位置偏向或证据错位。[对照代码](https://github.com/20171806011/EM-FloatFormer/blob/5fcd0703663498f45af59b6260fd7032ea35c471/research/stage14_open_signal/stage15_train.py#L4305-L4333)
3. gap=0 仍有正常 post_prompt。因此「零间隔也失败」排除仅由额外 gap 造成，但不能排除正常后置提示的冲淡。门控均值也不是物理证据的充分统计量。[序列定义](https://github.com/20171806011/EM-FloatFormer/blob/5fcd0703663498f45af59b6260fd7032ea35c471/research/stage14_open_signal/stage15_train.py#L4018-L4061) 总 CE 下降不等于目标值 CE 下降：监督掩码和格式 token 使其混合；数值正误也可与 JSON 解析/证据题评分混淆。冻结规划，不继续堆 750k 旧配方。[负结果](https://github.com/20171806011/EM-FloatFormer/blob/5fcd0703663498f45af59b6260fd7032ea35c471/research/stage14_open_signal/results_stage15/M3B_PHASE0_NEGATIVE_CLOSURE.md#L27-L91)

P0，CPU 输入可读性检查。每家族建立新鲜双胞对（建议 512 对，拟合/验证/最终评估分别独立种子），不要开 qual/qual_bridge。整个父波形、孪生、交换与 nuisance 噪声块在同一 split。两孪生共享元数据和提示，仅物理真值相反；振幅独立增益配平、相位 C5 纯功率精确匹配，答案次序随机平衡。主读出：① raw IQ 和 BF16 逆变换上固定 DSP，仅提供公开测量说明，不提供金标证据或答案；② 固定小容量 reader 在完整标记、仅功率、仅元数据、同层随机置换标记上配对测试；C5 包括预先固定的相位乘积特征，避免将线性探针的阴性当成没信息。统计 amp 排序、signed freq 和 Hz 误差、C5 标签和角距离；数值与格式/证据各自评分。报告负对照。P0 陷入歧义则先查标定与数据，不上 GPU 补救。

P1，冻结宿主，只跑少量新样本。主臂预先选 arm B 750k，arm A 只作为小型重复。取每家族固定组别 32–64 对用于快速判别，保留同一条信号预填的 B=1 独立 cache 分叉。三边界取快照：信号结束、正常 post_prompt 结束、共同回答前缀结束（不含目标值 token）。同一射频记录对照原长度/短版/长度匹配语义无效填充，冻结读写组件，在同一前缀缓存上做交叉读出；如果要归因写入才局部换 writer。保持位置与 attention mask 对齐。各边界做相同容量、同一划分的 CPU 探针，并记录层输入范数、余弦对齐与读出子空间谱；DeltaNet 特别记录 signal 投影分量从写入到 post_prompt 的保持，而不是平均门控替代分量衰减。主结果不是整段字符串，而是首个有区分能力的目标值 token 的有符号 logit margin、双胞两条各自是否正确。标签 A/B 对称换序；有无 RF、文本 oracle、同真值假替换、反真值 RF donor 保留相同问题和掩码，检验结果是否跟随 donor 的真实标签，而非复现 donor 错误。CE 分解用共同前缀直到首个分歧位，输出报告模板、物理值、单位、证据 token 的独立损失及匹配切片，核对无 RF/乱 RF 的模板收益。[监督掩码](https://github.com/20171806011/EM-FloatFormer/blob/5fcd0703663498f45af59b6260fd7032ea35c471/research/stage14_open_signal/stage15_train.py#L1072-L1124)

预注册决策：P0 真实输入能读、信号结束的宿主边界对该探针也不可读→写入/投影优先（只是该探针上的不可读）。信号边界有可迁移信息、干预输出不跟随，交叉读出却能翻转→宿主读出/目标优化优先。信号边界已有正向双胞对照，正常 post_prompt 分量下降，语义等效短提示或位置对齐状态替换相对 sham 能恢复→支持 post_prompt 冲淡。模板 CE 改善同时物理值、donor 方向与无 RF 的差距在预注册等效区间内→支持格式捷径；不要把不显著当等效。不设唯因，可能共存。各家族固定主要指标、按物理会话/孪生块计算配对置信区间并校正三项比较；建议进入 Phase 2 的门槛为测量准确 ≥0.70 且对最强负对照的增益 95% 下限>0。在样本不足时标记不确定，不后选层或 checkpoint。<$5 是预算目标，不是已证价格；先查看当时实例费率、加载/空闲同计、预留余量；只做共享预填，不跑训练和长自由生成，不能证明够用则停。

结论：优先验证「宿主是否在提示之前写入了哪一条可读的物理差异」，再问提示有没有擦掉它；这比再跑一轮 0/32/96 的总分有鉴别力。

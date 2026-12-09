# Astra Phase 1.5 (Option B(i)) Causal Diagnostic Verdict Reply (`astral-6.2 ultra`)

- **Task ID**: `task_2d027826078015f7b49b8cdbc9aec9a8`
- **Sequence**: `16`
- **Terminal Status**: `completed`
- **Base Commit (`PRE_GPU_COMMIT_SHA`)**: `b3ea9b339b8bec409ce2df2a331d0ccd2665075c`
- **Created / Updated UTC**: `2026-12-09T14:58:00.537558Z` / `2026-12-09T15:00:44.258486Z`
- **Archived UTC**: `2026-12-09T15:01:50Z`
- **Authorized Dot Branch**: `research/dec09-dot-phase1_5-verdict` (fallback returned full text via `complete_task`; Dot noted no remote push executed)

---

# Phase 1.5 裁决：先修合约，暂不进入 Phase 2 / 3A / 4

我静态核对了锁定的 `b3ea9b339b8bec409ce2df2a331d0ccd2665075c`；下文 GPU 数字是委托所附清单，不是我复跑所得。**选择 Option 1。当前可推进的是 $0.00 的离线代码与判分核对；本次未启动 GPU、未批准扣费、未推送。** `P/R/U=100` 可保留为这次运行的三个诊断位，但不能当作已经定位到「宿主丢掉频率信息」的科研裁决。锁定代码和清单一致：`contract_clean=false` 时最终闸门是 `FIX_CONTRACT_BEFORE_INTERPRETING_PRU`。

## 1. 0.375 不能判成正常 BF16，也不能据此判成 fork 出错

[现有对照](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L1490-L1581) 同时改变了分叉、分段和 `use_cache`：多次有缓存推进 S→P→A 对比拼接一次的 `use_cache=False`。一例、一个末位 hidden、一个最大绝对值，没有分离这三个因素。FLA chunk/recurrent 的 dispatch 与 Torch 卷积 fallback 使数值路径差异合理，但并不提供 0.375 的容差证明。hidden 0.375 超过已锁 0.1，logits 0.1875 低于 0.5；不能用后者冲掉前者。即使对同一个词表向量有逐项误差上界 ε，两候选 logit 差也可能变动 2ε；按这一个观测数字，0.375 以下的候选间隔没有由该界保证符号不变，且这不是其余样本的误差上界。

指针/存储不重叠、根未被改写、self-donor 零漂移，证明隔离或同路径重复性，不证明分叉复制了全部有效状态，也不证明另一内核上的计算等价。旧 KV 比较只覆盖全注意力层的原始信号范围，不覆盖新增文本 KV、卷积和递归状态。[KV 检查](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L1584-L1621)

**修法是四路同输入阶梯**：整段 cache-off；整段 cache-on；缓存不 fork 但按完全相同的 S/P/A 边界推进；缓存按相同边界真实 fork。已有 [同分段、不分叉的参考实现](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/gated_lora.py#L1104-L1205) 可以复用。先比 clone 前后状态，再比第一个分歧层/位置；覆盖无 LCP、有 LCP、单 token/多 token、互换运行顺序。记录实际有效位置/因果 mask、token 计数、卷积/递归状态、旧和新 KV、pre/post-RMSNorm、候选 margin、完整 LL 和决定翻转；同一路重复建立基线。锁定实现显式提供绝对 `position_ids` 和全长 mask（取决于签名），未显式传 `cache_position`；查实际解析/写入位置，不要猜着补参数。[续写实现](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/gated_lora.py#L876-L937)

相同后端和分段下，只有 fork 路径偏离：优先追 clone 元数据/状态、位置、mask 或 latch；两个分段路径一致、与整段都不一致：优先追分块/精度/算子路径。在可用且真正独立的参考路径上做高精度检查；把既有模型的 BF16 权重上转为 FP32 只能隔离算术差异，不恢复原始精度。只有同分段 fork 对照、结构与语义比较都过关，才可**在新的开发样本上预先登记**兼容数值包络，并区分「同分段 fork 正确」与「整段和分段只在某些决策上近似」。不事后把 0.1 改成 0.375 或换成 logits-only，然后重签同一份 sealed 报告。若没有修到跨路径决策等价，相关实验只能采用一个经验证且匹配的执行路径，并明示结论只对该路径成立。

## 2. R/U 没有定位到单一机制，而且有两个可静态证实的对照缺口

- **P：**主频率 P1 是独立训练的校准浅探针 29/32（0.90625），交换与仅元数据都为零，说明在该冻结前端/面板和指定探针下，物理排序可读。不能把它等同于 Qwen 的线性读取；普通线性探针仅 3/32。**R：**频率 `attn_kv_sig` 对旧信号 KV 做六片均值，幅度 `attn_kv_routed` 则另有依赖题目窗口的 C(q) 投影。19/32 与幅度 15/16、P1 29/32 同时改变了任务、投影、训练样本和模型，不能相减得到「注意力损失」。相同 KV 的 `R_t=1` 对有效分母是存储恒等式，不等于查询真的访问了 KV。这里 sign 衡量真值定向后的**配对排序**，不能一概读成逐条频率符号正确。幅度的 `abs(target_diff)` 在 ±1 对上为常量；代码给零方差 Pearson 返回 0，该值应报告为未定义/不适用，而非「零相关」。[提取与读回](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L1624-L1749) · [Pearson 与分母](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L1843-L1931)
- **真正显示的现象**是频率旧槽在这份投影里弱可读，`dn_rec/dn_conv/resid` 的已冻结 S 方向在许多 P/A 位置衰减，而重新拟合的读取也没有达到主闸门。低 `R_t` 不是彻底擦除证明：DeltaNet 取的是均值/范数摘要，resid 只取边界末 token，且 P/A 方向只在 F-dev 拟合后外推给 C/N。要区分「线性方向或池化错了」「宿主有内容却没访问」「递归中真正丢失」，先锁定等容量的区间/相干频率池化，分别做独立 dev 上的条件内读回和跨条件迁移，再对真实消费者做槽位/头/层干预，与同形状假换、置乱和对向物理控制对比。幅度是有价值的阳性候选，不是主频率的因果证据。F/C/N 的同分 0.3125 是聚合分数，不是三路等价证明；短 C 失败不足以排除格式，也不能证成洗出；`equal_length_verified` 指 F/N/Null，不包含短 C。
- **U 与 donor：**在 prompt 和 metadata 匹配时，代码直接调换原 F margins，并令 `swap_out_0=raw_out_1`、`swap_out_1=raw_out_0`。这样的 `donor_repro=1` 是构造出来的重现，不是独立发生的因果移植；先按每对 `reused_intact_F` / `anti_truth_greedy_reused_intact_F` 拆账。即使不是复用，替换整根最多说明整份条件敏感，不能定位某一个物理字段或内部机构。更直接的是 `unch_swap_both = unch_intact_both`；`unch_matches` 比的是两份原根对未变题的文本，既不是同一 recipient 干预前后，也不证明事实正确。不要把 0.5625/0.8125 或 `local_update_claim_all` 当作保持事实的证据。修成 recipient 的同前缀实际干预前/后，分别评「仍正确」和「仍相同」，并以独立同源真值和 no-op 验证。现有 U 还把可复用的 anti-true first-div 与空信号作差，这不是独立 donor 检验。[donor 复用](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L2932-L2973) · [greedy 复用、未变题和 oracle](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L3031-L3142) · [U 判定](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L3539-L3566)
- **oracle 0.0 是正对照失败，不是 RF 传递机制的证据。**它给真值文字但仍走短 greedy、分叉与严格 JSON 判分；只回传两人都对的布尔值，且用短路 `and`，左侧错后右侧可能根本没评。现在没有 oracle 逐条原输出/停止原因/解析与槽位拆分，不能断言是 JSON、单位、近似数值、生成长度还是缓存。CPU 先让 gold JSON、带 Hz/kHz 等值边界和错误符号故意失败的样本走同一评分器；显式记录两成员、停因、解析、单位、值、证据；包装器的 `required_slots/gold_evidence` 当前未用于严格真值证据匹配，证据定位应另评分。oracle 至少三层：文本给真值的等 token 长候选强制评分；带固定格式和选项对换的极简输出；结构化自由生成。逐层定位，不把 1/32 first-div、完整 LL、全 JSON 和轨迹迁移当同一指标。务必保留 same-sign 与 cross-sign 子组，并披露 token 边界混合，避免把 BPE 或短答案偏好算作物理效果。[JSON 包装评分](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L2198-L2218)

## 3. 付款闸门与建议决策树（不是支出授权）

1. **当前 $0.00 / 0 GPU / 0 Colab CU。** 先做上述 CPU 测试，除原有 mock 外加带真实缓存布局的无下载小配置测试（已有依赖可用时），正反控制必须可证伪：人为错位至少一个预定检查必失败；正确的显式 gold/单位/证据与同分段 fork 控制全过；真实 donor 与 no-op 的代码路径分开且未变题不再重用旧结果。现有 CPU 的 47/47 报告不是这批新增检查通过。先锁新协议和新留出；原 32 对已被用于本次诊断，不能再当全盲。
2. **只有所有 CPU 闸门通过、且账户所有者另行批准**，建议先做一轮固定 L4 BF16 **开发微诊断**：单容器、无自动重试、无训练、无 sealed、无 amp 自动附加、最多 600 秒，新增预算建议 **$0.40**。按锁定脚本记账参数 0.00030324 美元/秒 + 0.15 美元开销，600 秒账面约 $0.332；这不是最终账单保证，需看独立账单并在开工前选定更严的自停限。不能把全量 runner 加一个低 cap 就当微诊断。按已报 $20.460580，若花满 $0.40，总额 $20.860580。遇到结构失败、同路径不再可复现、正对照在极简强制选择仍失败、无法按时落盘或预算无法核对，立即停止；不转 Colab，也不自动重跑。
3. **微诊断清楚且另行批准后**，才建议一次锁定修正版本的 Phase 1.5 独立验证：同一 L4、最多 1 个容器、不重试、无训练、以独立划分跑主频率；新增上限 **$1.50**，可比同历史计费参数的最大约 4,452 秒更保守，将超时设 **4,200 秒**。微诊断加正式轮全花满约 $22.360580，原软上限剩 $5.139420；这不是可以预支的额度。保留原 P 门槛、报告 R 的效应区间/分母及每个预注册读取空间，并保留 U 的主双赢下界，同时把空对照以外的真实移植和正确未变事实列为独立的必要验收；任一失败不进入训练。
4. **解读干净结果后才选分支。** 若极简文字已错：先修 prompt、评分或格式，三个训练/结构选项都不启动。若 P 不稳、独立直接读出在明确控制下也失败：才审前端并评估 Phase 2（所提 $2.25 不是当前批准）。若 P 稳、A 在合格保留输入中可读、文字阳性过关而真实 U 仍失败：先试零训练的确定性输出分离；只在物理选择仍落后时提出最小 Phase 3A payload 对齐，不把 2×2 和 QR 同时铺开。若 S 的匹配读回可靠而 A 在多种合理读回皆失败，且正对照、同分段契约与假换过关，才优先提出一个**严格匹配共享输入、输出、预算和延迟**的纯注意力/混合路径对照，以检验 DeltaNet 解释；它不是此时启动的 Phase 4 扩展。在所有情况下，未获批准的 Phase 2、3A、4 预算均为 **$0.00**。

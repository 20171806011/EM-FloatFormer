# Astra Phase 1.5 (`--mode dev-micro`, Attempt 3) Causal Diagnostic Verdict Reply (`astral-6.2 ultra`)

- **Task ID**: `task_99e68c6cd632ca850534155e3f677d3a`
- **Sequence**: `17`
- **Terminal Status**: `completed`
- **Idempotency Key**: `emff-phase1-5-devmicro-r3-verdict-v1`
- **Payload Bytes**: `80,374` (`total_body_bytes`: `81,604` < `100,000`)
- **Base Commit (`PRE_GPU_COMMIT_SHA`)**: `4d48dddec8b37f0f71698913234be26271330396`
- **Created / Updated UTC**: `2026-12-09T22:34:35.343418Z` / `2026-12-09T22:36:08.988318Z`
- **Archived UTC**: `2026-12-09T22:36:45Z`
- **Authorized Dot Branch**: `research/dec09-dot-phase1_5-devmicro-verdict` (fallback returned full text via `complete_task`; Dot noted no remote push executed and no subagent spawned)

---

## 裁决：NO-GO，暂不运行 `clean-rerun`
我对照了 [4d48ddde 的宿主代码](https://github.com/20171806011/EM-FloatFormer/blob/4d48dddec8b37f0f71698913234be26271330396/research/stage14_open_signal/phase1_5_host_spa.py) 和 [launcher](https://github.com/20171806011/EM-FloatFormer/blob/4d48dddec8b37f0f71698913234be26271330396/research/stage14_open_signal/launch_modal_phase1_5.py)，复核了任务附带的四对样本和五个路径对照。GPU 数据来自附件，未独立重跑。未启动子代理、未改仓库、未花费算力；队列内交付的是文本审稿，不是发布授权。

### 1. 冻结宿主契约：同分段 fork 通过，跨分段等价未通过
- 单次加载解决了运行问题：附件记录 `rc=0`，宿主侧报告在 403.899 s 写完，账本估算 $0.272478，Modal 账单增量 $0.10，未遗留容器。这与科学验收是两件事。
- `(1,2)` 整段不留缓存/留缓存一致；`(3,4)` 同样的 S→P→A 分段、不 fork/有 fork，在五个用例里 hidden、logits、边界 margin、全序列似然差均为 0，缓存比较相等，根和 P 状态不被修改，指针与 storage 隔离；两种执行顺序下的重复也为 0。在已覆盖的状态和输入内，没有 fork 克隆损坏的证据。
- `(2,3)` 与 `(1,3)` 在**没有 fork 的比较**里就分歧：最长差异 hidden 8.75、pre-RMSNorm 7.8125、logits 4.65625；所有用例最大边界 margin 漂移 0.125、全答案似然 margin 漂移约 0.291733。P=141 在第 0 层、S 的首个 token 即可分歧；P=1 例的第一个分歧在 token 95，即 P 的首个 token。两者都与分块形状/执行算子切换相符，不足以证明只有 BF16 舍入；同样可能涉及递归/卷积边界、掩码或状态导入。报告的 resolved positions 一致，但五例均未直接观察到传入 `cache_position`，不能代替掩码和状态轨迹核对。FLA 为 `partial_fla_only`；卷积在参考实现上回退，算子调用计数并不意味着 causal_conv1d 已加速。clean bypass 零差是另一个对照，不覆盖本比较。
- 当前 [L2581–2612、L5520–5538](https://github.com/20171806011/EM-FloatFormer/blob/4d48dddec8b37f0f71698913234be26271330396/research/stage14_open_signal/phase1_5_host_spa.py#L5520-L5538) 把跨路径的 all-token 最大误差 0.1/0.5 与零翻转共同作为硬门；8.75/4.65625 超界，五例无翻转也救不了 gate。应分别报告 `fork_integrity_ok` 与 `full_segment_equivalence_ok`。前者对同路径保持严格，缺字段、非有限数、根或状态污染一律拒绝；后者若要主张整段与分段可互换，继续阻断，不事后调阈值。如果改用**只对原生分段路径**做因果结论，须先锁定同一分段参考与所有干预的有效 token 计划、位置/掩码、输入转换和调度，且新增边界状态及充分覆盖的分段内对照；跨路径差异仍公开为未通过。不要把它改成仅凭无翻转就放行，也不要只改外层布尔值。

### 2. 科学信号到哪一步
- P0 的 raw DSP/BF16 逆变换在本四对均正确，排除这组样本的粗粒度输入丢失；不保证目标在冻结宿主里可读。**micro 的 P/R/U=000 是占位：代码 L6009–6012 显式给三个 False。** 报告里由 000 查表产生的“前端/宿主/读出都失败，下一步 Phase 2”不是实测定位；真正的裁决是 `FIX_CONTRACT_BEFORE_INTERPRETING_PRU`，建议输出各位未测及原因、屏蔽查表下一步，不能把 000 当作三次负结果。
- 文本真值对照：Tier1a 双顺序成对 2/4，同号 2/2、跨号 0/2（既定门为 ≥3/4）；Tier1b 在给定候选文本下 first-div 和 full-LL 均 4/4。两组跨号 first-div 混入标点及符号 token；另有一对候选长度不同。Tier1b 说明能在给定答案形状下区分这些候选，并不证明自主读取正负、单位或波形。Tier2 C/F = 0/4 对 2/4，两组提升来自同号；这只是提示语差异在小样本上的定位线索。Tier3 0/4、格式有效 0/8，无 max-token 截断；存在把槽名当键和区间右括号错误。格式、单位、数值、证据应独立评分：严格解析失败不能证明物理数值不懂，修复括号也不能让错值成对。
- 真正的 donor 路径在 recipient 前缀和元数据下重新输入 donor 波形，非重用已算 F；no-op/self margin 漂移 0。完整输出、donor 真值和 recipient 残余的成对正确均 0/4。donor_repro 是去空白后的文本相等：4/4 对、错误 donor 8/8 复写、正确 donor 0 个可评（不是 0%）。有真实干预代码的执行证据，但不能把“复写错误输出”当作跟随物理真值。核对接受者元数据下 donor 的物理真值、候选互换及输出坐标；用同真值、无效波形、乱序、错配元数据及 no-op 做有分辨力的对照，不宜在全部落底时解释负对照。
- 不变量前、后及保持正确均为 0/4；文本相同只有 1/4；无预先正确成员，因此条件保持率不可估计。 `local_update_claim_all=true` 是输入对预设条件，不是输出通过。先让不变量在干预前可单独答对，才测指定字段是否只被局部改动。
- R_t 是固定 S 探针方向上的比值，并对小分母筛选。在 F/A 的四组中，dn_rec=.1532 (4/4)、dn_conv=.0107 (3/4)、attn_kv_sig=1.0 (4/4)、resid=.1459 (4/4)。KV 保留只是所测投影，且附有 KV 不变检查；不代表宿主从中读到了目标。低值可以是方向旋转、表示变化或可读性问题，不能证明信息消失。独立校准、按层/时间的留出读出与匹配干预，才有机会区分“存着读不到”和“没存”。

### 3. 顺序、验收及花费门
1. **$0 CPU：先锁定验证合同。** 冻结哈希（源码、checkpoint、tokenizer、数据分割和实际算子配置）。将同分段克隆等价与整段/分段可替代性分开。做逐项故障注入，覆盖 mask/offset、漏复制递归/卷积状态、兄弟与根污染、NaN、缺字段、两个运行次序；显式保存观察不到的位置字段，而不是默认为审过。把 `ready_for_clean_rerun` 绑定到版本化预检收据及真实预算、复跑证据；当前 micro 布尔表达式只合并 contract 与 Tier1a，而 clean 路径可继续评估，不应把 launcher 当成会自动阻断的措施。
2. **$0 CPU：修提示和评分，不修前端。** 固定等 token 长标签与双顺序、共同单位、明确同号和跨号，检查符号边界及长度偏差。给严格 JSON 一个合法示例，从现有输出做正反解析/单位换算/范围/证据索引 fixtures。分别留下受限选择、事后确定性序列化和原生自由生成三个指标；不能以程序拼出的 JSON 冒充自由生成通过。优先获得一个正确且能保留的不变量正对照，另用早期 DSP/已知状态探针作为可读正对照。所有选择在开发集完成，不看封存输出。
3. **仅在另获预算许可且 CPU 条件全通过后**，一次非封存 L4 BF16 小测（≤$0.40、≤600 s，仍单次加载）。匹配参考后先复跑五个 parity 用例；若主张整段可替换，还需同 backend/相同 chunk 对照或独立合适精度参考定位残差，否则严格限定为分段路径。校验正负两类和未见模板的文本对照，双顺序原门 ≥3/4 并要求各符号组有成功，且主评答案格式/不变量能给出有效正对照；另保留真实 donor、同真值、no-op 和错误 stratification 的成员级记录。任何 contract 或文本正对照失败即停；不要降低阈值后原样重跑。P0 正常但正对照仍差，先修宿主读出或提示；只有合同、文本正对照均有效，且独立宿主外 P1 在匹配数据上确实失败，才有证据走 Phase 2。
4. **封存后只跑一次**：前项可复核收据齐备再评是否批准 ≤$1.50 的 clean run。4200 s 对应 launcher 内墙 4080 s，按其费率和开销账面上限约 $1.4236，不等于实际账单的保证。micro 的 4 对完整评估约 171.381 s（42.85 s/对），比该轮预估 35 s/对高；以修后实测速率加实际装载/探针、首批冷启动及同步余量做门控。默认频率面板开发 16 对、封存 32 对；若只够 teacher-forced，将其明确标为部分/未完成，不能据此填自由生成或 U 的负值。超墙/超账或无清理收据即停止，不自动重试、不启用可选幅度面板。上述为审稿建议，未发起任何付费运行。

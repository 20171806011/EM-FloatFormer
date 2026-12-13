# V2-J A4 · Linux 原生历史诊断的只读计分合约

**此包只冻结如何验分。没有训练器、真实输入回执、拟合与模型，不签发执行许可，不接管运行器。** 设计状态为未激活；单独复制本包不能绕过 A3 或启动任何实验。A3 失败、缺片、未审或未取得独立锚定的 A4 运行回执时，不得套用实测结论。R5 原阴性和 V2-I 的 `DIAGNOSTIC_HISTORY_ONLY / NO_GO` 原封不动，没有选臂、独立母组确证、Fresh、3A 或 GPU 预算。

## 1. 先把能比较的和不能比较的分开

重用 [R5 固定统计器](https://github.com/20171806011/EM-FloatFormer/tree/51d194876ac71d5f1c89833770cd68c8719ac413/research/stage14_open_signal/v2j_a_guarded_archive/stats) 的原始判题、5 种子和配对运算，不走其要求旧数值全等的整包入口。原数值源为 `1619bded35762e98aa66f8712908e0dc6be211cf`，A3 的 Linux 锚来自 [A2](https://github.com/20171806011/EM-FloatFormer/commit/36f4b5a93e40e9df96e95db9e083abde9941d343)。`frozen_a4.json` 固定了原统计器、旧面板、A3 只读审计器及完整 63 文件 A3 控制树的 SHA-256。旧冻结文件的历史数值指纹、成绩与向量均不得代入 Linux 输入或运行结果。仅保留旧裁决、外部计数界及设计约束。Linux 与 Windows 之间的首个数值分歧仍未定位。

| 判别量 | A4 能解释什么 | 不能推论什么 |
|---|---|---|
| 同机、同切片、同种子的 FP32/BF16 | 量化后单项、最坏种子、稳定交集、受损并集 | 不是独立观测，不能把 5×2 次评分当十倍样本 |
| TIMING 与 FREQ 的 116−92 | 同一逻辑父组重训不同长度后的配对差异，含谁得谁失 | 不是只遮后 24 槽的即时反事实，不能仅凭差值判定机制 |
| 旧两强的 TIMING/FREQ 计数 | 固定目标有多远，逐种子逐参照分别列出 | 不是同平台对照；即使首种子编号相同也不能报告 Linux 对 Windows 的逐对胜负或宣告放行 |
| AMP/C5 的 first92 | 新 Linux 结果自身的角色、方向与精度诊断 | 不把历史 10 次满长 confirm5 填来配对；满长、与 92 的差、相对门与四端点宿主总判定均空缺 |
| FREQ ID；混合 RF | 前者可报告新分数，后者只保留独立历史 | 无 ID 历史参照，不编造阈值；不把混合对照移植成 Linux 证据 |

旧筛选胜者 S3 的 11 个失败格（角色 2、定时 8、混合 RF 1）仍在冻结表。旧 C25 的 AMP H 五种子 B=488，S3=512；E 只有首种子，511 对相同首种子的 488。C5 H 五种子，C25 与 S3 的 B 是 470 比 320，而 L 是 1 比 0，B 的优势不能抹去 L 的退步。旧角色绝对下限 461、S1/S2 只有两种子的比较、42 项混合对照及全部相对要求留在原面板，不挪用、不降格为新实验通过。

## 2. 预算、顺序、统计单位

固定 C25。表内每个非空视图按 2241900、2242900、2243900、2244900、2245900 顺序各独立拟合一次，每个 40×32=1,280 更新。FP32/BF16 是同一冻结读出器的两次评估。只要一行缺失、顺序或内容不合、失败、裁剪无证据、输出出现非有限数，拒绝完整分；禁止跳格、重抽、补零和按分调整计划。

| 顺序 | 视图（依次） | 分片 | 拟合数 |
|---|---|---|---:|
| TIMING | full116、first92、direct 24 | P、ID、H | 15 |
| FREQ | full116、first92 | P、ID | 10 |
| AMP | first92 | P、H | 5 |
| C5 | first92 | P、H | 5 |

合计 35 次 / 44,800 步，**不是** 45 次。实际计划填 17/21 个端点×视图×分片格、5/9 组同平台 116−92 比较，余者为 `null`。补齐两项角色满长至少另需 10 次 / 12,800 步，不在此合约内。first92 要真实裁剪信号、坐标和掩码并重训；非 direct 用 S_absorb，direct 是独立的旧参数化强制诊断。总数含 130 条标量判分向量和 240 条角色方向向量：40 个角色评分 × 3 情形 × 2 个方向；另验 40 个 odd 记录。仅首种子 direct 有附属 6100026 的四格×64 对：要求在评分前独立重生 Linux 输入摘要、历史目标精确匹配、四个输入分明及原归因检查，不代替 A3 或主切片。

* 四个数据种子按训练/P/ID/H 为 2241000/2341000/2241500/2441000。ID 在 train 机制生成，用独立 ID 种子。逻辑轴为 13 个切片、124 个逐列 SHA，训练 2,048 对，评测 512 对，各自第 i 与 i+n 个成员成对，只在同一完整切片内按索引连接。不是跨端点全球父组 ID。再对同一份 A3 锚核验新 Linux 的成员顺序、窗口、标签、信号、坐标、掩码、紧凑块、载荷、H、反演以及 direct 摘要。
* W 要一对两员全对，角色还要正反向都过；另保留 F/R/W，逐项核 query-only 和 chronological 负控。B 是五种子 BF16 成功集合的交集大小，L 是各种子 FP32 对而本种子 BF16 错的集合之并；不是五次正确率取平均。116−92 的 won/lost 是两边集合差；L 增大反而更差。定时另复核中心绝对误差、半宽绝对误差与带符号均值，负值表示预测偏窄。误差统计允许数值求和差（绝对 1e−9 样点或相对 1e−12），不得改变任何逐项判题。
* 每个种子逐项看 14 个固定标量界 × 两个参照。TIMING 对历史计数最多少 10/512（11 已超过 2 个百分点）；FREQ P 不退。两参照同时满足所需的 FP32/BF16 最低对数：满长 TIMING 在 P、ID、H 为 465/465、502/502、444/444；direct 为 400/402、502/502、392/389；满长 FREQ P 为 512/512。8 格满长优先解读，6 格 direct 必报，不设 first92 晋级门。

## 3. 可信边界与重放

在新进程中以绝对路径指向：`STATS` 为旧统计器与 `frozen.json` 所在目录；`A3_PACKAGE` 含 A3 的 `audit.py`、原代码和公开 synthetic_receipt；`A3_CONTROLLER` 为 A3 按原程序组装的无缓存树；`E` 为同一固定 CPython 3.12 环境（原 wheels 与 venv）。拒绝内容或路径歧义。不向任何候选文件请求 Python 代码，仅从核过 SHA 的审核器、源树和安装环境加载。容器需在 Linux x86-64，禁用优化断言。旧标量验证器导入依赖 NumPy；不导入 Torch。当前回放仅有公开负控和内存小例，分别校验设计与评分原语，不是已完成 A4 实测或端到端真实正例。

```bash
sha256sum -c SHA256SUMS
PY=("$E/venv/bin/python" -I -S -B -u -X pycache_prefix=/dev/null)
"${PY[@]}" a4_panel.py "$STATS" --design | cmp - frozen_a4.json
"${PY[@]}" test_offline.py "$STATS" "$A3_PACKAGE" "$A3_CONTROLLER" "$E"
```

**以下接口在本包冻结时未运行。** 若未来另经审批，先由独立监督端验明实际运作、摘要、训练/评测顺序、完整受限环境、发放互斥和每臂回执，再从该端取得只读导出及其外部 ledger SHA-256。不能拿候选自报的摘要作信任根。计分器检查这条摘要链，重验原始 A3 及其私有 sidecars、分片、逐拟合与预测记录、关联、计数、判题和负控，不承担调度授权；特别是无法仅凭哈希证明运行过程、先后次序或防止伪造的上游收据。direct 附属归因的四格记录也依赖上游监督判定，非独立测量。只在隔离环境下执行；score、ledger、原始 A3、个体预测以及私有侧件均不发布。

* `ledger.json` 仅有 `a3_sha256, a3_permit_sha256, score_sha256, arm_sha256`。最后一项为按冻结顺序排列的 1 个或 35 个互异 arm 字节摘要。
* `score.json` 仅有 `schema=v2j_a4_scoring_input_v1, scope=SENTINEL|COMPLETE35, a3_sha256, a3_permit_sha256, receipt_sha256, endpoints, factorial_reference`。其中 receipt_sha256 为上述摘要列表的原规范 JSON 指纹。endpoints 为每端点 slices / full116 / first92 / direct，未计划视图放空字典。切片按训练和原分片顺序，scores 和 score_associations 按原分片及 fp32、bf16 插入顺序；不要重排后序列化。factorial_reference 首格时为 null，完整时仅 cells，按 base、F、D、FD 各含 x_sha256、targets。
* SENTINEL 仅限首个 TIMING / full116 / 2241900，显示 P、ID、H 的六个 W 与定时误差，不判阈值、不准继续。COMPLETE35 复验原首格的外部摘要、切片和同一读出记录，首格不能重跑或覆盖。两次导出用分开的目录。
* 未经批准不得运行拟合。若未来启动，建议串行一次一臂，保留原 4096 训练成员、128 训练批、64 流式合成/评估分块与相同校准协议；单子进程、四线程、Linux 预导入硬限 2,999,984,128 B 地址空间（不是 RSS 或 Windows Job 提交量）。原训练紧凑块按 full116 508,166,144 B、first92 432,668,672 B 验证，无需额外常驻整份评测载荷。任一问题停止且保留现场，无自动重试。

```bash
COMMON=("$STATS" --release "$A3_PACKAGE" --controller "$A3_CONTROLLER" --env "$E" --reference "$REVIEWED_A3/a3_receipt.json")
FIRST=("$V1/score.json" "$V1/ledger.json" "$LEDGER1_SHA256")
"${PY[@]}" a4_panel.py "${COMMON[@]}" --input "${FIRST[@]}"
"${PY[@]}" a4_panel.py "${COMMON[@]}" --input "$V35/score.json" "$V35/ledger.json" "$LEDGER35_SHA256" --prior "${FIRST[@]}"
```

退出 0 仅表示对应设计或计分校验完成。首格为 `PARTIAL`，完整也仅 `SCORED_NATIVE_DIAGNOSTIC_ONLY`；任何非零退出都没有可用评分。无需输出私有数据进行失败分析。

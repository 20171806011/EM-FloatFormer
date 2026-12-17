# EM-FloatFormer 研究进展

更新于 2026 年 12 月 17 日（分支 `research/stage10-obs-to-operator-v2`，Stage 17 Route B 物理算子 vs Route A 全注意力门控 LoRA 已在真实 `Qwen/Qwen3.5-4B` L4 BF16 上全量闭环；Stage 16 三轨协同与全仓库 2026-12-13 至 2026-12-17 主线进展同步归档）。

**当前处于 Stage 17 双路线真机实测收口与 2×2 瓶颈解耦完成节点**：Stage 14 `V2-J`（`Qwen3.5-4B` / `116-token` 线）维持 `DIAGNOSTIC_HISTORY_ONLY` · `NO_GO`；Native I/Q × `Qwen2.5-0.5B` 线完成 `V37 → V50` 归档；LV5 因果记忆 5 篇论文已完成 Zenodo 预印本发布；Stage 16 三轨完成冻结三列与逐词元桥接阴性收口；**Stage 17 已在单机真实 `NVIDIA L4 22.03 GB BF16` 上按 24-slot Bonferroni 契约完整测完 Route B（无问题 $U(1)$ 物理相干算子 + 冻结 4B 符号/连续接口）与 Route A（解锁 4B 全 8 层全注意力门控 LoRA，314.6 万参，原始 I/Q），彻底解耦“前端双线性算子缺失”与“冻结无思考宿主单步读出受限”两大瓶颈**（详见下文第 6 节）。

- **总计划与路线图**：[六阶段长期计划](LONG_TERM_RESEARCH_PLAN.md) · [多模态宿主接入计划](MULTIMODAL_INTEGRATION_PLAN.md) · [vNext 真正实验总计划](plans/em_llm_true_experimental_plan.md) · [报告与取证总索引](reports/INDEX.md) · [同步清单](SYNC_MANIFEST.json)

---

## 一、主线阶段进展总表（Stage 1 → Phase 2 V2-I）

| 阶段 / 里程碑 | 状态 | 核心结论与主要产物 |
| :--- | :--- | :--- |
| **Stage 1–3 · 四相缓存边界、配对基准与受约束编码器**（2026-11-23） | 已完成 | 确立相对相位 2-bit / 双问 4-bit 边界、CPU 配对基准及旋转约束编码器；8-bit 带约束模型首符号 69.30% vs 手工 68.95%（差 +0.36 pp，95% CI −0.49 至 +1.20）。[Pluto 报告](https://github.com/20171806011/EM-FloatFormer/blob/ade8333fb68126251a83e484b69b821b5d97bcea/research/realdata_pluto_qpsk/REPORT.md) · [CTTC 报告](https://github.com/20171806011/EM-FloatFormer/blob/1887aee6de9649bc0dd8a4f05fe3c4542f3f6d77/research/realdata_cttc_qpsk/REPORT.md) |
| **Stage 8–10 · 观测到算子与多查询盲评** | 已完成 | 完成 `research/stage8_*`、`stage9a`、`stage9b_*` 与 `research/stage10/` 契约和评估体系。[Stage 10 总计划](plans/stage10_master_plan.md) |
| **Stage 11 Pilot · Qwen3.5-4B 桥接先导验证** | 阴性收口 | 完成 A100 BF16（`results_run1`）与 T4 FP16 探索性运行（`results_t4_fp16_exploratory`），因 Tier 2 P3 flag 杠杆未达标诚实止损（`STOP_P3_LEVERAGE_FAILED`）。[Stage 11 目录](../research/stage11_pilot/) |
| **Stage 12 · 理论瓶颈形式化（Lean 4.36.0 C1–C5）与先导实验** | 已完成 | 完成 C1（RMSNorm 饱和）、C2（数字符号流形）、C3（单纯形鞍点与 Softmax）、C4（写碰撞与窗塌缩）、C5（相位盲性与相干提升）五个 Lean 4 定理及云端 CI 证书。[Stage 12 总计划](plans/stage12_master_plan.md) · [形式化目录](../research/stage12_math/) · [CI 证书](ci_certs/stage12_math/) |
| **Stage 13–15 · 开放电磁信号前端与 Phase 0（M3B 阴性收口）** | 阴性收口 | 建立 Stage 14B 92-token 近无损 QR 前端（P0 保真通过），对 M3B 开展完整法医审计并确立阴性收口，转入 vNext 分阶段实验蓝图。[Stage 14 总计划](plans/stage14_master_plan.md) · [Stage 14B 报告](../research/stage14_open_signal/results_stage14b/STAGE14B_REPORT.md) · [M3B Phase 0 阴性收口](../research/stage14_open_signal/results_stage15/M3B_PHASE0_NEGATIVE_CLOSURE.md) |
| **Phase 1 & Phase 1.5 · 冻结探针诊断与宿主 S/P/A 边界审计** | 诊断完成 | 定位“P0 可逆 ≠ P1 浅层可读”断点，并完成冻结 `Qwen3.5-4B` 宿主 S/P/A 与 dev-micro Attempt 3/4 阴性边界审计。[Phase 1 诊断表](../research/stage14_open_signal/results_phase1/phase1_diagnostic_table.md) · [Option A 报告](../research/stage14_open_signal/results_phase1_option_a/phase1_option_a_report.md) · [Phase 1.5 Attempt 4 裁决](../research/stage14_open_signal/results_phase1_5_dev_micro_att4/astra_phase1_5_devmicro_att4_verdict_reply.md) |
| **Phase 2B & V2-A ~ V2-E · 116 独立关系槽位突破与四端点统一** | 零 GPU 诊断 | 打破旧 92-token 约束，验证 `92 + 24 = 116` 正交追加槽位与 `v2e_unified` 四端点基线（`ba9d18f` → `bce246e` → `02d892c`）。[CPU 取证裁决](../research/stage14_open_signal/results_phase2/astra_phase2_cpu_forensics_verdict.md) · [V2 突破审计](../research/stage14_open_signal/results_phase2_v2/astra_v2_breakthrough_audit.md) · [V2-E 审计](../research/stage14_open_signal/results_phase2_v2/astra_v2e_4ep_audit.md) |
| **Phase 2 V2-F / V2-G / V2-H · 混合 RF、Design A 角色对称性与 `S1/S2` 全 116 审计** | 零 GPU 诊断 | 引入严格 Design A 正反序角色评估、混合 RF 强扰动（Q/U/R）基准、`Fresh1/Fresh2` `M=12` 预注册设计与 Stage A CPU 烟测（`43b7e57` → `752cc0fb`），同时暴露 `2242900` 种子 `Design A` 塌缩问题。[V2-F/V2-G 审计](../research/stage14_open_signal/results_phase2_v2/astra_v2f_v2g_zero_gpu_audit.md) · [V2-H 审计](../research/stage14_open_signal/results_phase2_v2/astra_v2h_zero_gpu_audit.md) |
| **Phase 2 V2-I · `S_absorb` 鞍点逃逸与正交 `S3/S4` 五种子 CPU 审计**（2026-12-13） | 零 GPU 收官（`NO_GO`） | **发现 A（探针优化突破）**：训练标定后将 `α` 吸收至 `coord_proj.weight`（`S_absorb`，架构/参数量/超参零改动）在 `{v2i_s3, C25} × {AMP, C5} × 5 种子` 共 **20/20** 次拟合中 100% 脱离旧式崩溃。<br>**发现 B（编码器裁决）**：`v2i_s4` 止于筛选，`v2i_s3` 虽胜筛选且 5-seed `AMP` 全满 `512/512`，仍触发 **11 个失败单元**（`C5` 两片、`onset_and_offset` 八格、`mixed_rf/edge/clean/band/R` 一格），裁决 `NO_GO`。同期 `C25 + S_absorb` 五种子角色四片均过 461 下限（`AMP P/H = 512/488`，`C5 P/H = 512/470`，`L=0/0/0/1`），但未重拟同协议定时/频率，暂不晋级（`1619bded`）。[V2-I 终审报告](../research/stage14_open_signal/results_phase2_v2/astra_v2i_zero_gpu_audit.md) · [V2-I 快速取证 JSON](forensics/v2i/v2i_fast_forensics.json) |

---

## 二、2026-12-13 → 2026-12-16 全仓库四大主线进展地图

### 1. Stage 14 `V2-J`（`Qwen3.5-4B` / `116-token` 线）

- **主分支 `research/stage10-obs-to-operator-v2`（推进至 [`f28fdab1`](https://github.com/20171806011/EM-FloatFormer/commit/f28fdab1)）**：
  - 归档 Linux `C25 + S_absorb` `TIMING/full116` 五个单臂拟合（`arm01..arm05`，零 GPU / `0 CU`）。以第 5 臂 [v2j_a4_linux_arm05/README.md](../research/stage14_open_signal/v2j_a4_linux_arm05/README.md) 为例：P 切片 `511/512`（FP32/BF16）、ID 切片 `512/512`、H 切片 `507/512`，H 切片有符号半宽均值误差仍负偏 **`-42.557` / `-42.563` samples**（`994/1,024` 低于目标、`30/1,024` 高于目标）；Linux 基底与 Windows 历史基底 `U` 不兼容问题未解除，维持 `DIAGNOSTIC_HISTORY_ONLY` / `NO_GO`。
  - 同期五臂联合审计归档于 [`origin/research/v2j-e5-timing-trace-f28fdab1`](https://github.com/20171806011/EM-FloatFormer/tree/2c8f7872)（`2c8f7872`）。
- **独立诊断分支链（`v2j-c4b-ready` → `v2j-c-stagea-live-audit` → `v2j-c-g2-linux-text-review` → `v2j-c-same-rho-audit`）**：
  - [`v2j-c4b-ready-f28fdab1-e4`](https://github.com/20171806011/EM-FloatFormer/tree/a2b82752)（`a2b82752`）→ [`v2j-c-stagea-live-audit-a2b82752`](https://github.com/20171806011/EM-FloatFormer/tree/969b7fff)（`969b7fff`）→ [`v2j-c-g2-linux-text-review-969b7fff`](https://github.com/20171806011/EM-FloatFormer/tree/46d21a26)（`46d21a26`）：在 `Qwen3.5-4B` 官方固定 revision 权重上完成 3 个独立 CPU BF16 算子叶子（第 0 层卷积、门投影与第 3 层 K 投影，合计 **`5,472,256 B` ≈ `5.47 MB`**）；完整真实解码层仍为 `0`、端到端文本为 `0`、GPU 消耗 `0 CU`。
  - 经 [`v2j-c-sealed-iq-late-queries-46d21a26`](https://github.com/20171806011/EM-FloatFormer/tree/65e88c86)（`65e88c86`）与 [`v2j-c-late-physical-pilot-blind-65e88c86`](https://github.com/20171806011/EM-FloatFormer/tree/e3061538)（`e3061538`）推进至 [`v2j-c-same-rho-audit-e3061538`](https://github.com/20171806011/EM-FloatFormer/tree/ec138e98)（`ec138e98`）：证伪旧 `lag-128` 单标量投影在等 `rho = +1` 物理导频下的碰撞退化（**`0/60`** 回答、60/60 弃权）；新建有界 `256×2560` BF16 晚参考库在 5 对独立盲测孪生（10 条波形、同一字面 `593,920 B` full116 前缀）上实现 **`60/60` 精确起止**、`20/20` `A→A′` 保持、`20/20` `A→B` 切换及 **`30/30` 孪生区分**。

### 2. Native I/Q × `Qwen2.5-0.5B` 晚参考绑定诊断线（`V37 → V50`）

- **V37–V41 表征过关与冻结 0.5B 纯文本门禁归档**：
  - [`origin/research/emf-v37-signal-rebuild-dec15`](https://github.com/20171806011/EM-FloatFormer/tree/13c721c7)（`13c721c7`）与 [`origin/research/emf-native-iq-verified-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/00c7d0ce)（`00c7d0ce`，含 V38 [`e01727a0`](https://github.com/20171806011/EM-FloatFormer/commit/e01727a0) / V39 [`06be6178`](https://github.com/20171806011/EM-FloatFormer/commit/06be6178) / V40 [`8b04483c`](https://github.com/20171806011/EM-FloatFormer/commit/8b04483c) / V41 [`00c7d0ce`](https://github.com/20171806011/EM-FloatFormer/commit/00c7d0ce)）：V37–V39 `R_CLOCKMIX`（14,024 B）在 9 个主条件 × 64 独立母根（共 640 独立 held 母根）上 **100% 严格通过**（每主条件 `64/64`、真区 `512/512`、缺席全拒 `512/512`），但条件冻结 0.5B 宿主 `0/72` 严格通过；V40–V41 证实冻结 `Qwen2.5-0.5B` Base 在纯文本 6 字母 Edit-1 开放集门禁同样为 **`0/64`**（A1 全部 2,048 次查询均答 `YES`、1,024 次近邻误放行，A2 `0/2,048` 合法结构元组）。
- **V42–V43 全参微调、解析逆算子与 Codex I/Q 源码归档**：
  - [`origin/research/emf-v42-v43-codex-dec15`](https://github.com/20171806011/EM-FloatFormer/tree/3f92f6c5)（`3f92f6c5`）：V42 完成 L4 Native BF16 345 步全参微调（全部 27 个参数块更新；兼容性重评下纯文本 A1 拉至 **`2,046/2,048`**、严格 A1 `6/64`、A2 `1,806/2,048`，但合成 I/Q 仍 **`0/32`** 严格母根，且 **576 个全零输入查询全部输出 `PRESENT R26`**）；V43 证实单激活子集（29/144 布局）解析逆算子在 FP32 与直接 BF16 舍入下均达 **`58/58`** 正例满分与 `232/232` 负例全拒（原生宿主仅 `10/116`）；同分支完整归档 **9 组共 188 个**原始 Codex I/Q 证明与复现源码（含独立验证的 `(7,4)` 与 `(10,6)` 词典序边界，一般 `(11,5)` 保持开放）。
- **V44–V50 晚参考绑定分层诊断与小比较器负结果**：
  - [`origin/research/emf-v44-v50-dec16`](https://github.com/20171806011/EM-FloatFormer/tree/81475836)（`81475836`）：
    - **V44–V45（投影信息保真确认）**：冻结投影后外部解析逆算子均 100% 满分（V44 主面板 `864/864`、交叉面板 `2,304/2,304`；V45 译移面板 `1,836/1,836` 与精确 13 格平移 `576/576`），而宿主分别仅 **`0/72`** 与 **`0/18`** 严格母根；
    - **V46–V48（排除距离、查表与联合格式瓶颈）**：V46 将证据搬近 88 token 仍为 `6/18`，强制槽 + 完整候选时钟表升至 `12/18`；V47 特权干净符号首根 `12/18` 卡单槽上限（P `6/6`、Q `0/6`、拒绝 `6/6`），强制全址双正交表 `8/8`，短码 `0/8`；V48 单槽独立 YES/NO `12/12` 全答 `NO`（真例双布局配对 `0/4`）；
    - **V49–V50（独立比较器双零收口）**：脱离宿主权重、独立拟合 59,569 参数比较器（288 训练母根 × 288 步 CPU 拟合）双双 **`0/18`** 严格母根——V49 开发集 `104/324` 且 **`0/108`** 拒假，V50 物理槽硬掩码全判 `ABSENT`（`108/108` 拒假、`0/216` 正例检出，`true_margin` 停留在 `[-5.67e-4, +5.51e-4]` 量级）。

### 3. LV5 因果记忆理论线与 Zenodo 预印本发布线

- **主干合入与 5 篇论文落盘**：[`origin/main`](https://github.com/20171806011/EM-FloatFormer/commit/a603b948)（`a603b948`）合入 67 个 commit-pinned LV5 研究快照，并在 [`papers/lv5-dec13/`](https://github.com/20171806011/EM-FloatFormer/tree/a603b948/papers/lv5-dec13) 落盘 `01-online-memory` 至 `05-safe-revision` 五篇论文草案及独立 HTML/SHA256SUMS。
- **Zenodo 预印本暂存与发布**：[`origin/publication/zenodo-reversible-clock-20261214`](https://github.com/20171806011/EM-FloatFormer/tree/ccd53774)（`ccd53774`）暂存 [`papers/reversible-clock/retention-recomputation.pdf`](https://github.com/20171806011/EM-FloatFormer/blob/ccd53774/papers/reversible-clock/retention-recomputation.pdf)；作者已于 **2026-12-16** 完成 Zenodo 预印本发布。
- **后续理论分支群**：`2026-12-14` 至 `2026-12-15` 新增 **22** 条 `origin/research/lv5-*-dec14/dec15` 理论分支（18 条 `dec14` + 4 条 `dec15`，详见 [报告与取证总索引](reports/INDEX.md)）。

### 4. Stage 15 Track C + 缩小的 A 落地与三项联跑盲测收官（2026-12-16，零 GPU / 零新训）

- **云端 Dot2API × 5 位 GPT-6.3 Astra `persistent` 联席复盘**：已于新分支 [`research/dec16-dot-v42-v50-0p5b-postmortem`](https://github.com/20171806011/EM-FloatFormer/tree/research/dec16-dot-v42-v50-0p5b-postmortem/research/dec16-dot-v42-v50-0p5b-postmortem)（`8ddcbbf5`）完成对 V42–V50 的第一性原理尸检，裁决现有实现 `NO_GO`（但不支持“0.5B 普遍不可能”），推荐**先落地 C（双试卷分级 + LV5 桥）+ 缩小的 A（零新增训练同输入诊断）**。
- **本地完整落地 [`research/stage15_track_ca/`](../research/stage15_track_ca/README.md)**（`0 CU`、零新训、零私有权重替代）并按与 Dot × 3 位 Astra 6.3 `persistent` 锁定的契约一次性跑完 1、2、3 全部三项实验：
  - **第 1 项 · 冻结 `Qwen/Qwen2.5-0.5B-Instruct` C5 逐字节等功率 32 根盲测**：[results/c5_first_round_0p5b_blind.json](../research/stage15_track_ca/results/c5_first_round_0p5b_blind.json)（官方 revision `7ae557604adf67be50417f59c2c2f167def9a775`，`model.safetensors` SHA-256 `fdf756fa...`，`weights_byte_unchanged = true`；公开 `ReversibleIQFrontend(hidden_size=896)`，32 独立根 × 128 查/臂）—— **Gate 0a 直接物理文本 `32/32`**（logit 差中位数 `+5.51`）、Gate 0b 数值 `Im` 文本 `0/32`（`55/64` 正方向微移但未跨偏置）、Gate 0c 无信息偏置 `0/32`；**Gate 1 原始 I/Q `32/32`**、全局旋转不变 `32/32`、**`power_only` 完整入模张量逐字节一致 `64/64` 且输出全同 `64/64` (`0/32`)**；**Gate 2 实入 `[32,92,896]` 向量解析逆见证 `32/32`**（`min Im = 484.12`），且预锁层 `{0,6,12,18,23}` 隐藏态 L2 差逐层存活至末层 **`L23 = 1.554`**（`power_only` 全层严格 `0.0`）；**Gate 3 冻结 0.5B 零样本主臂 `0/32`**（全塌缩至 `B`，方向 logit 均值 `+0.00031`，`33/64` 正）、**2-shot 连续 ICL 另列臂亦 `0/32`**（仅复读末演示标签，方向 logit 均值 `-0.00521`，`28/64` 正）。按预锁二项门禁（`p=0.80, n=32`）触发 **`GO_TO_4B_DIAGNOSTIC_RECOMMENDED`**（仅诊断建议，非自动启训许可）：前端洗清（信息直达末层），瓶颈定位于未对齐冻结 0.5B 宿主读出。
  - **第 2 项 · 同输入 8 dB 软符号 4 比较器对照**：[results/same_input_8db_comparison.json](../research/stage15_track_ca/results/same_input_8db_comparison.json)（32 独立 Edit-2 根 × 同批 SHA-256 锁定软符号）—— `8 dB` 采样信噪比 `sps=4`（等效 `14.02 dB` 符号信噪比，无论增益匹配或 `0.13 vs 0.21` 归一化）下，非贝叶斯 **Hard-Hamming (`32/32`, AUROC `1.0`)** 与 **Top-2 稀疏均方差 (AUROC `1.0`, 零重叠)** 与相干 C4 似然同为满分，`mean_mse` 跌至 `10–13/32` 仅因 `2/192` 全局平均稀释，因此**不能说 `sps=4` 下只有贝叶斯接收机能解**；仅当降至真 `8 dB` 符号信噪比（`sps=1`，4 倍符号噪声方差）时，相干 C4 软似然才以 **AUROC `0.9891`**（95% 召回拒假 `95.3%`）显著拉开 Top-2 稀疏均方差（`0.8751`）、全局均方差（`0.7230`）与硬判决汉明（`0.7080`）。
  - **第 3 项 · LV5 严格位封存 `2-bit` / `2-bit+1` / `3-bit` 与旧录音重放对照**：[results/lv5_sealed_bench.json](../research/stage15_track_ca/results/lv5_sealed_bench.json)（12,000 次/工况，先 SHA-256 封存硬比特再开第二采，原软样本 MRC 明确隔离标注为非严格 2 位外置档案参考，9/9 检验通过）—— `p_old = 0.10` 下，`q = 0.02` 时严格 `2b+1` 新采 **`J = 0.7983`** 反超严格 `3b` 旧存（`0.7288`）与 `2b R=0`（`0.3991`），同坐标纯硬比特重放 vs 新采 `0.9003 -> 0.9793`；`q = 0.10` 时 `2b+1` (`0.7285`) 紧贴精确值 `729/1000` 并超 `2b R=0` (`0.4043`) `+0.3242`；`q = 0.25` 时 `3b` (`0.7347`) 胜过噪声迟读 `2b+1` (`0.6005`)；阈后 `q = 0.495 > 89/180` 复现边际最优 `J = 0.0` vs 联合最优 `J = 0.4123`；共模干扰 `ρ = 0.95` 证实偷读旧录音（`0.7993`）与真正独立重发（`0.7549`）在统计上可区分。
  - **Track C 基础套件 & 缩小的 Track A 基线**：[results/track_c_summary.json](../research/stage15_track_ca/results/track_c_summary.json)（Exam 2 已同步升级为逐比特精确正交置换 `np.array_equal`）与 [results/track_a_summary.json](../research/stage15_track_ca/results/track_a_summary.json)（四臂校准、192-symbol 上游审计、`BLOCKED_NO_PRIVATE_CHECKPOINT` 护栏与 5 项 autograd/代数反例）。

### 5. Stage 16 三轨协同真实 BF16 GPU 实测与四进程 LV5 闭环（2026-12-16，总耗 `21.15 CU`）

完整实现与验证包归档于 [`research/stage16_three_tracks/`](../research/stage16_three_tracks/README.md)（共完成 `54/54` Stage 16 单元/契约测试 + `18/18` Stage 15 测试 + `13/13` CI 测试，零卫生违规）：

- **Track 1 · 冻结三列宿主 A100-SXM4-40GB BF16 对照（`A=0.5B`, `B=3B`, `C=Qwen3.5-4B`）**：[track1_3col_bf16.json](../research/stage16_three_tracks/results/colab_bf16/track1_3col_bf16.json) · [gpu_env.json](../research/stage16_three_tracks/results/colab_bf16/gpu_env.json)（新盲测 `n=32` 独立根 `SEED=1663000`，全三列 `weights_byte_unchanged=true`、`0` thinking 泄漏、`raw/proj` 解析逆 `32/32`、`power_only` `64/64` 逐字节一致）：
  - **文本与数值门禁彻底被规模化打通**：`Gate 0b` 数值 `Im` 与 `Gate 0d_numeric` 从 `0.5B` 的 `0/32` 跃升至 `3B`（`32/32`，delta `+38.8/+39.2`）与 `Qwen3.5-4B`（`32/32`，delta `+5.50/+6.43`，全门准入 `text_and_interface_admitted = true`）；
  - **未对齐连续 I/Q 零样本读出全零**：即便相位差分直达末层（`L23 = 10.82`, `L35 = 4.21`, `L31 = 11.57`，`power_only` 严格 `0.0`），三列零样本主臂均 **`0/32`**（独立 2-shot ICL 亦为 `0/32, 0/32, 2/32` 且 forced `0/32`，`beta_sensitivity` 亦全 `0/32`），联合统计裁决 **`TEXT_OR_DIAGNOSTIC_CONTRAST_ONLY`**（Holm McNemar `p = 1.0`）。
- **Track 2 · Stage 3B 严格 `raw-only` 68-token 前端 + 冻结宿主 `307D` Rank-32 残差桥接（L4 BF16，三列完整实测）**：[gpu_env_track2.json](../research/stage16_three_tracks/results/colab_bf16/gpu_env_track2.json) · [Col A (`0.5B`)](../research/stage16_three_tracks/results/colab_bf16/track2_stage3b_colA_bf16.json) · [Col B (`3B`)](../research/stage16_three_tracks/results/colab_bf16/track2_stage3b_colB_bf16.json) · [Col C (`Qwen3.5-4B`)](../research/stage16_three_tracks/results/colab_bf16/track2_stage3b_colC_bf16.json)（先期法医审校及时拦截 `_build_batch_inputs` `no_grad()` 视图断链与 `canon_zero_f32` 零点导数截断两处 Bug 并加入 fail-closed 梯度/位移硬断言后于 `890df64c` 重跑；`384×2` 配对双生训练 `4` 轮 = `768` 步，全部 `768/768` 步非零梯度、`param_delta = 2.19–3.22`、`weights_byte_unchanged = true`、纯文本零退化旁路 `max_abs_diff = 0.0`、`isolated_nonlocal_oracle = 64/64 (100%)`、`power_only = 0/64 (64/64` 逐字节一致`)`）：
  - 三列冻结宿主上，有验证梯度的 `19,648` 参数严格逐词元桥接仅将 `calib_loss` 压至二元随机熵底线 `ln 2 ≈ 0.693`（`0.5B`: `0.795 → 0.716`；`3B`: `3.180 → 0.819`；`Qwen3.5-4B`: `0.724 → 0.699`），**固定间距诊断全为 `0/16`（`64–66/128`）、盲测全为 `0/64`（`318–322/640 = 49.7%–50.3%`，`FAIL`）、真实相位翻转率仅 `1.17%–4.69%`，与无数据依赖的 `StaticSoftTokens307`（`2,456` 参数，全 `0/64`）无法区分**。
  - **关键阴性收口结论**：冻结文本大模型的注意力/GatedDeltaNet 层缺乏跨突发反对称复内积电路，仅靠逐词元线性输入桥接无法在 `0.5B / 3B / Qwen3.5-4B` 上唤醒原生相位比较；按总门禁停止在冻结宿主逐词元路线下向 Exam 1 码字/混合 RF 扩张，后续架构应明确转向 **(a) 放开跨词元注意力/DeltaNet LoRA 微调**（保留 `power_only` 与因果置换硬门）或 **(b) 上游显式跨突发物理相干算子 + `3B/4B` 推理宿主**。
- **Track 3 · LV5 四进程 OS 隔离基准（`N = 4,000`/工况）**：[track3_lv5_isolated_bench.json](../research/stage16_three_tracks/results/track3_lv5_isolated_bench.json)（`all_track3_gates_passed = true`、`is_hardware_rf = false`、Pluto/USRP 驱动探针诚实回报 `NO_HARDWARE_SDR_ATTACHED`）—— 6/6 故障注入 fail-closed 全过；`p_old = 0.10` 下 `q = 0.02` 时 `2b+1` (`0.8030`) 显著胜 `3b` (`0.7370`, `p_holm = 7.29e-45`)，`q = 0.10` 时双单侧 TOST 等效成立（`0.73325 vs 0.73525`, `max_p = 0.00141 < 0.05`），`q = 0.25` 时 `3b` (`0.72125`) 显著胜 `2b+1` (`0.5995`, `p_holm = 2.53e-57`)，软档案 MRC 严格隔离，已就绪待真实有线 SDR 硬件接入。

### 6. Stage 17 Route B（无问题 $U(1)$ 物理算子）vs Route A（全注意力门控 LoRA）真机 BF16 闭环（2026-12-17，单机实测 `8.50 CU` / 含中断重跑总耗 `9.88 CU`）

完整契约代码、离线预检与单机 L4 BF16 产物归档于 [`research/stage17_route_ab/`](../research/stage17_route_ab/README.md)（与云端 Dot2API Astra 6.3 `persistent` 联席锁定 24-slot Bonferroni 门禁 $\alpha = 0.05/24 = 0.0020833$、`n = 64` 独立新母根 `>=60 PASS / <=40 FAIL`、`enable_thinking = False`、共享父缓存只读 fork 隔离与 `POWER_68`/`NULL_68` 双负控）：

- **离线 CPU 预检 & 真机 BF16 Smoke**：[stage17_cpu_precheck.json](../research/stage17_route_ab/results/stage17_cpu_precheck.json)（`all_cpu_prechecks_passed = true`；全顶点旋转不破坏三角全纯 `max_diff = 1.02e-19`、单槽共轭破坏 $U(1)$ 不变性 `diff = 1.4142`、`B2` 五页半窗 $\pi$-跳变星唯一可辨）· [gpu_env_stage17.json](../research/stage17_route_ab/results/colab_bf16/gpu_env_stage17.json) · [stage17_bf16_smoke.json](../research/stage17_route_ab/results/colab_bf16/stage17_bf16_smoke.json)（`NVIDIA L4 22.03 GB`、`torch 2.14.1+cu130`、`transformers 5.24.1`、`50.6s` 全项通过：缓存 fork 一致性 `0.125 / 0.0 / 0.125`、全 8 层 `q_proj` 输出门控隔离、纯文本旁路 `max_abs_diff = 0.0`）。
- **主线 Route B（无问题 `B0` 物理相干算子 + 冻结 `Qwen/Qwen3.5-4B`）**：[stage17_route_b_bf16.json](../research/stage17_route_ab/results/colab_bf16/stage17_route_b_bf16.json)（`6,124.8s`、`weights_byte_unchanged = true`、6,528 次子查询 `0` thinking 泄漏、父缓存 100% 字节不变、`POWER_68` / `NULL_68` 全 `0/64`）—— 同份量化物理状态表上**透明规则程序三盘全满 `64/64`**；但 100% 冻结且关思维链的 4B 宿主：`B-Struct` 符号表零样本仅 `B1 = 2/64`（`55.7%` 逐题）、`B_ABST = 4/64`（`39.8%`）、`B2 = 0/64`（`20.3%`），`B-Cont-Frozen` `0/64, 1/64, 0/64`，训练 `1,344` 步的 `4,912` 参行局部桥 `B-Cont-Bridge`（`grad1 = 1.599`, `delta = 2.574`, `best_cal = 0.7035`）亦为 `0/64, 0/64, 0/64`（`B1` 逐题微升至 `224/384 = 58.3%` vs `POWER_68` `49.2%`）。按预注册分类表定位为 **`STRUCT_SEMANTIC_OR_REASONING_FAIL`**。
- **有界机制诊断 Route A（解锁 4B 8 层全注意力 `q/k/v/o` 前缀门控 LoRA，3,145,728 可训练参数）**：[stage17_route_a_bf16.json](../research/stage17_route_ab/results/colab_bf16/stage17_route_a_bf16.json)（`4,957.8s`、`768/768` 非零梯度步、`delta_A = 5.634`, `delta_B = 5.007`、纯文本旁路 `max_abs_diff = 0.0`）—— 校准选优 `CE (0.6961)` vs `Twin-Margin λ=0.25 (0.6930)`（`mean_fit_loss ≈ 0.946 ≈ ln 2 + 0.25` 甚至未能过拟合训练集）；一次性 `A1` 64 盲根得 **`13 / 64`（`20.3%`，FAIL）**（`tied_pilot` `8/32` 严格 / `36/64` 逐题，`distributed_agg` `5/32` 严格 / `30/64` 逐题，合并逐题 `66/128 = 51.56%`），`POWER_68` 与 `NULL_68` 均 `0/64`（`64/64` 逐字节一致）；严格按门禁止损 **`A2 = NOT_RUN`**。
- **关键机制拆解与下一步 $2\times 2$ 指向**：对 `A1` 64 对等功率孪生做精确代数分解（$N_2 - N_0 = q_{\text{ok}} - N$）得到 **双对 $N_2 = 13$、双反 $N_0 = 11$、未翻转 $N_1 = 40$**（翻转正反比 `13 : 11`, $p = 0.8388$）—— 说明解锁全注意力 LoRA 确实产生了对原始 I/Q 一阶向量翻转 $v \to -v$ 的真实因果响应（也是 `A1_vs_POWER68` McNemar `13:0` 的根源），但 384 根标准梯度仍无法从原始 I/Q 自发学会跨突发双线性复内积 $\operatorname{Im}(u^\dagger v)$。结合 Route B 与 Route A 的 $2\times 2$ 矩阵，唯一尚未测试的象限清晰浮现：**将无问题物理相干算子前端 `B0` 与解锁宿主能力（`B-Struct` 开思维链，或 `B0` 10-token 算子态直接接入 8 层全注意力 LoRA 联合适配）结合**。

---

## 三、历史未决决策边界（V2-I 节点参考）

截至 `1619bded`（V2-I 收官节点）：GPU 支出仍为 `$0.00`，`phase2_fresh1` / `phase2_fresh2` 未启用，[V2-I 终审报告 Part 4](../research/stage14_open_signal/results_phase2_v2/astra_v2i_zero_gpu_audit.md#options) 列出三条候选路线（后续已在 `V2-J` 零 GPU 线与 `V37–V50` 诊断线分别推进）：

1. **选项 A（继续零 GPU，补齐 `C25 + S_absorb` 同协议证据）**：在固定容差与协议下补跑 `C25` 的 `TIMING`/`FREQ`，确认四端点达标后再决定是否封存唯一候选并启封 `phase2_fresh1`/`phase2_fresh2` 独立母组确证。
2. **选项 B（继续零 GPU，编码器机理诊断）**：针对 `v2i_s3` 全包定时半宽负偏（`H` 平均 `-78.5` 样点）、`C5 s2243900` 跌至 `320` 与 `edge/clean/band/R` 第 `35` 页弱峰丢失做因果排查。
3. **选项 C（工程线独立烟测，需单独批准 Colab L4 Stage A `≤ 15 CU`）**：区分“冻结 116-slot 接口形状”与“冻结科学候选”，先在真实 `Qwen3.5-4B` 上验原生 BF16、文本零退化旁路、KV Cache/游标与显存边界。

---

## 四、定期同步机制

所有本地研究总计划、云端 Dot 理论推导报告、Astra 联席咨询记录、取证 JSON 及 CI 证书通过 [scripts/sync_research_to_github.py](../scripts/sync_research_to_github.py) 执行卫生与密钥门禁检查后定期同步至 `docs/`，同步文件及 SHA-256 记录于 [docs/SYNC_MANIFEST.json](SYNC_MANIFEST.json)。密封私有盲测真值、私有代理脚本及大于 25 MB 的临时权重/日志均由硬规则自动排除。

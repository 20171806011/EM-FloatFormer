# EM-FloatFormer 研究计划、理论报告与取证归档索引

本索引汇总同步至 `docs/` 的全部研究总计划、Dot 理论推导报告、Astra 联席咨询报告、取证脚本/回执与 CI 证书，以及此前已推送至独立远端分支的 `dec08-*` Dot 理论专题。

---

## 1. 总计划与阶段蓝图（`docs/plans/`）

| 文件 | 主题 |
| :--- | :--- |
| [em_llm_true_experimental_plan.md](../plans/em_llm_true_experimental_plan.md) | 让大模型真正理解电磁信号：瓶颈总诊与 `Phase 0 → Phase 6` 真正实验总计划（vNext，2026-12-07） |
| [stage14_master_plan.md](../plans/stage14_master_plan.md) | Stage 14B–16 开放电磁信号总计划（2026-12-05） |
| [stage12_master_plan.md](../plans/stage12_master_plan.md) | Stage 12 理论形式化与先导实验总计划（2026-12-03） |
| [stage10_master_plan.md](../plans/stage10_master_plan.md) | Stage 10 观测到算子总计划（2026-12-02） |

---

## 2. Phase 2 V2 云端 Dot 理论推导报告（`docs/reports/dot_phase2_v2/`）

| 报告 | 专题 |
| :--- | :--- |
| [V2-A.md](dot_phase2_v2/V2-A.md) | 保护原 QR 的零初始化残差接口 |
| [V2-B.md](dot_phase2_v2/V2-B.md) | V2-B 表征设计、CPU 原型与合成契约测试 |
| [V2-C.md](dot_phase2_v2/V2-C.md) | V2-C 中文预注册与离线检查器 |
| [V2-D1.md](dot_phase2_v2/V2-D1.md) | 116-token 独立关系槽位协议与合成 C5/旧逆复核 |
| [V2-D2.md](dot_phase2_v2/V2-D2.md) | 可训练 V2-B 原型与 D1×D2 BF16 合成旁路 |
| [V2-E1.md](dot_phase2_v2/V2-E1.md) | 可见相干解调与带方向的相对相位 |
| [V2-E2.md](dot_phase2_v2/V2-E2.md) | 有符号能量变差：可恢复性与外推边界 |
| [V2-F1.md](dot_phase2_v2/V2-F1.md) | 捷径边界证明与混合 RF 协议 |
| [V2-G1.md](dot_phase2_v2/V2-G1.md) | 统计与角色对称协议冻结草案 |
| [V2-G2.md](dot_phase2_v2/V2-G2.md) | G2 宿主边界与 `amp32` 预注册分析 |
| [V2-H1.md](dot_phase2_v2/V2-H1.md) | 可逆载波—包络分解与角色偶偏置 |
| [V2-H2.md](dot_phase2_v2/V2-H2.md) | `Fresh1/Fresh2` 独立母组预注册边界 |
| [V2-I1.md](dot_phase2_v2/V2-I1.md) | 区分「已见塌缩」与「已证明鞍点」及 `S_absorb` 重参数化推导 |
| [V2-I2.md](dot_phase2_v2/V2-I2.md) | `v2i_s3`/`v2i_s4` 正交增益编码、双精度逆与量化边界 |

同步备份的 Task A / Task B 完整稿：[TaskA.md](dot_tasks_ab/TaskA.md) · [TaskB.md](dot_tasks_ab/TaskB.md)。

### 已推送至独立远端分支的早期 Dot 专题（`origin/research/dec08-*`）

以下 12 项报告此前已推送到各自独立远端分支：

- **P1–P5**：`research/dec08-p1-m3-window-lower` (`8f06b014`)、`research/dec08-p2-m8-rand-batches` (`97cf4383`)、`research/dec08-p3-m9-adaptive-tree` (`830b0609`)、`research/dec08-p4-m2-kappa-band` (`9d08ff19`)、`research/dec08-p5-stage15-phase1-probe` (`f448fb57`)
- **Task A / Task B**：`research/dec08-dot-task-a-phase2-encoder-csi-audit` (`1cf93ea9`)、`research/dec08-dot-task-b-host-boundary-loss-stitch` (`5a73777a`)
- **5-Pack (Q1–Q5)**：`research/dec08-dot-task-c-m8-m9-lean4` (`d45508be`)、`research/dec08-dot-task-d-m2-m3-frontier` (`d6d22b46`)、`research/dec08-dot-q3-p1-legibility-theory` (`885bf2fc`)、`research/dec08-dot-q4-c6-constructive-theorem` (`1ccfef7f`)、`research/dec08-dot-q5-em-foundation-scaling` (`7e5eb855`)

---

## 3. V2-I 取证代码、实证 JSON 与 CI 证书

- **V2-I 鞍点消融取证（`docs/forensics/v2i/`）**：
  - [v2i_fast_forensics.json](../forensics/v2i/v2i_fast_forensics.json)（SHA-256 `84574327ce411d024b2f2c9104db93ca13d4ffb7244feec337917ad3937aa01b`，原字节保留，供 [astra_v2i_zero_gpu_audit.md](../../research/stage14_open_signal/results_phase2_v2/astra_v2i_zero_gpu_audit.md) 引用核验）
  - [v2i_fast_forensics.py](../forensics/v2i/v2i_fast_forensics.py) · [v2i_saddle_forensics.py](../forensics/v2i/v2i_saddle_forensics.py)
- **Stage 12 Math Lean 4 CI 证书与 Colab 扫描（`docs/ci_certs/`）**：
  - [stage12_math_C1.json](../ci_certs/stage12_math/stage12_math_C1.json) · [C2](../ci_certs/stage12_math/stage12_math_C2.json) · [C3](../ci_certs/stage12_math/stage12_math_C3.json) · [C4](../ci_certs/stage12_math/stage12_math_C4.json) · [C5](../ci_certs/stage12_math/stage12_math_C5.json)
  - [colab_card_scan.json](../ci_certs/colab_card_scan.json)

---

## 4. Astra 联席推演与阶段审计记录（`docs/reports/astra_consultations/`）

- **总蓝图与核心架构**：[astra_true_plan_reply.md](astra_consultations/astra_true_plan_reply.md) · [astra_m3b_freehand_reply.md](astra_consultations/astra_m3b_freehand_reply.md) · [astra_stage14_routes_reply.md](astra_consultations/astra_stage14_routes_reply.md) · [astra_stage15_unbounded_reply.md](astra_consultations/astra_stage15_unbounded_reply.md)
- **Stage 10–12 与 C1–C5 数学推导**：[astra_stage10_reply.md](astra_consultations/astra_stage10_reply.md) · [astra_stage11_reply.md](astra_consultations/astra_stage11_reply.md) · [astra_stage12_reply.md](astra_consultations/astra_stage12_reply.md) · [C1](astra_consultations/astra_c1_reply.md) · [C2](astra_consultations/astra_c2_reply.md) · [C3](astra_consultations/astra_c3_reply.md) · [C4](astra_consultations/astra_c4_reply.md) · [C5](astra_consultations/astra_c5_reply.md)
- **Phase 2 V2 各轮 FreeHand 实施与复盘**：[forensics](astra_consultations/freehand_phase2_forensics_reply.md) · [breakthrough](astra_consultations/freehand_phase2_v2_breakthrough_reply.md) · [v2a](astra_consultations/freehand_phase2_v2a_reply.md) · [v2e_4ep](astra_consultations/freehand_phase2_v2e_4ep_reply.md) · [v2f_v2g](astra_consultations/freehand_phase2_v2f_v2g_reply.md) · [v2h_report](astra_consultations/freehand_phase2_v2h_report_reply.md) · [v2i_impl](astra_consultations/freehand_v2i_impl_reply.md)

---

## 5. 2026-12-13 → 2026-12-16 全仓库远端分支研究地图

以下进展均来自对应 GitHub 远端分支的已审计提交（均使用完整 GitHub URL，避免相对链接断链）：

### 5.1 Stage 14 `V2-J`（`Qwen3.5-4B` / `116-token` 线）

| 分支 / 锚点 | 最新提交 | 核心内容 |
| :--- | :--- | :--- |
| `research/stage10-obs-to-operator-v2` | [`f28fdab1`](https://github.com/20171806011/EM-FloatFormer/commit/f28fdab1) | Linux `C25 + S_absorb` TIMING/full116 五臂归档（`arm01..05`；Arm05 H 切片 `507/512`，半宽均值误差 `-42.557` / `-42.563` samples；Linux vs Windows 基底 `U` 不兼容维持 `NO_GO`） |
| `research/v2j-e5-timing-trace-f28fdab1` | [`2c8f7872`](https://github.com/20171806011/EM-FloatFormer/tree/2c8f7872) | 五臂公开 timing 轨迹联合审计与 Z/R/Y 合并测试 |
| `research/v2j-c4b-ready-f28fdab1-e4` | [`a2b82752`](https://github.com/20171806011/EM-FloatFormer/tree/a2b82752) | `Qwen3.5-4B` 官方分片流摘要与限定 CPU 转换取证（无宿主宣称） |
| `research/v2j-c-stagea-live-audit-a2b82752` | [`969b7fff`](https://github.com/20171806011/EM-FloatFormer/tree/969b7fff) | 独立 B/缓存与 C/控制 CPU 复现（真实 Stage A 保持关闭） |
| `research/v2j-c-g2-linux-text-review-969b7fff` | [`46d21a26`](https://github.com/20171806011/EM-FloatFormer/tree/46d21a26) | 4B 官方固定权重 3 个独立 CPU BF16 算子叶子（`5,472,256 B` ≈ `5.47 MB`；完整解码层 `0`、端到端文本 `0`、`0 CU`） |
| `research/v2j-c-sealed-iq-late-queries-46d21a26` | [`65e88c86`](https://github.com/20171806011/EM-FloatFormer/tree/65e88c86) | 密封 Linux G2 IQ 读出与两个诊断切面的精确碰撞记录 |
| `research/v2j-c-late-physical-pilot-blind-65e88c86` | [`e3061538`](https://github.com/20171806011/EM-FloatFormer/tree/e3061538) | 公开晚参考精确解码器与合成 ABI 复现 |
| `research/v2j-c-same-rho-audit-e3061538` | [`ec138e98`](https://github.com/20171806011/EM-FloatFormer/tree/ec138e98) | 证伪旧 `lag-128` 单标量等 `rho` 碰撞（`0/60`）；`256×2560` BF16 晚参考库 5 对孪生盲测 `60/60` 精确起止、`30/30` 孪生区分 |

### 5.2 Native I/Q × `Qwen2.5-0.5B` 晚参考绑定诊断线（`V37 → V50`）

| 分支 / 锚点 | 最新提交 | 核心内容 |
| :--- | :--- | :--- |
| `research/emf-v37-signal-rebuild-dec15` | [`13c721c7`](https://github.com/20171806011/EM-FloatFormer/tree/13c721c7) | V37 独立 PSK 对照与联合重构 |
| `research/emf-native-iq-verified-dec14` | [`00c7d0ce`](https://github.com/20171806011/EM-FloatFormer/tree/00c7d0ce) | V37–V39 `R_CLOCKMIX` 640 独立母根 9 主条件 100% 严格通过（冻结宿主 `0/72`）；V40–V41 冻结 0.5B Base 纯文本 6 字母 Edit-1 开放集门禁亦 `0/64` |
| `research/emf-v42-v43-codex-dec15` | [`3f92f6c5`](https://github.com/20171806011/EM-FloatFormer/tree/3f92f6c5) | V42 L4 Native BF16 345 步全参微调（纯文本 A1 `2,046/2,048`、I/Q `0/32` 根、576 全零输入全答 `PRESENT R26`）；V43 单激活子集解析逆算子 `58/58` 满分；9 组共 188 个原始 Codex I/Q 证明与源码 |
| `research/emf-v44-v50-dec16` | [`81475836`](https://github.com/20171806011/EM-FloatFormer/tree/81475836) | V44–V45 投影后解析逆算子 100% 满分（`864/864`, `2,304/2,304`, `1,836/1,836`, `576/576`）而宿主 `0/72` 与 `0/18`；V46–V48 排除距离/查表/联合格式瓶颈；V49–V50 59,569 参数独立比较器 288 步 CPU 拟合双双 `0/18`（V49 `104/324` 零拒假，V50 硬掩码全判 `ABSENT`、`true_margin` 停留在 `±5e-4`） |

### 5.3 LV5 因果记忆理论线与 Zenodo 预印本发布线

- **主干合入**：[`origin/main`](https://github.com/20171806011/EM-FloatFormer/commit/a603b948)（`a603b948`）合入 67 个 LV5 快照并落盘 5 篇论文草案（[`papers/lv5-dec13/`](https://github.com/20171806011/EM-FloatFormer/tree/a603b948/papers/lv5-dec13)：`01-online-memory` 至 `05-safe-revision`）。
- **Zenodo 预印本**：[`origin/publication/zenodo-reversible-clock-20261214`](https://github.com/20171806011/EM-FloatFormer/tree/ccd53774)（`ccd53774`）暂存 [`papers/reversible-clock/retention-recomputation.pdf`](https://github.com/20171806011/EM-FloatFormer/blob/ccd53774/papers/reversible-clock/retention-recomputation.pdf)；作者已于 **2026-12-16** 完成 Zenodo 预印本发布。
- **2026-12-14 ~ 12-15 新增 22 条 `lv5-*-dec14/dec15` 理论分支**：
  - `dec14`（18 条）：[`lv5-causal-memory-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/de921085) · [`lv5-reverse-frontier-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/83e20cbf) · [`lv5-calibration-robustness-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/6ba57aef) · [`lv5-falsification-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/68f8f363) · [`lv5-iq-edge-certificates-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/0f23573f) · [`lv5-memory-measurement-exchange-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/0a4c7cef) · [`lv5-shared-noise-audit-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/d00a2cba) · [`lv5-pair-reset-robust-switch-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/9c4a810d) · [`lv5-recursive-reversible-handoff-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/4c2d3e7a) · [`lv5-online-workspace-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/8d885976) · [`lv5-resource-realization-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/0e8ada64) · [`lv5-resource-extensions-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/6d44858b) · [`lv5-access-topology-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/f1ade387) · [`lv5-observation-and-revision-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/56be52e7) · [`lv5-uncertain-support-revision-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/c344d8d2) · [`lv5-positive-realization-calibration-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/2d6c6560) · [`lv5-serial-pulse-transport-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/eb308b05) · [`lv5-mode-conditioned-budget-dec14`](https://github.com/20171806011/EM-FloatFormer/tree/8edf5ead)
  - `dec15`（4 条）：[`lv5-adaptive-observers-selected-nulls-dec15`](https://github.com/20171806011/EM-FloatFormer/tree/8f84d138) · [`lv5-terminal-posterior-stability-dec15`](https://github.com/20171806011/EM-FloatFormer/tree/d83708a2) · [`lv5-late-loss-retained-labels-dec15`](https://github.com/20171806011/EM-FloatFormer/tree/329c7ed6) · [`lv5-public-seed-two-labels-dec15`](https://github.com/20171806011/EM-FloatFormer/tree/6620cb4e)

### 5.4 V42–V50 联席尸检与 Stage 15 Track C + 缩小的 A + 三项联跑盲测（2026-12-16）

- **云端 Dot × 5 位 GPT-6.3 Astra `persistent` 联席复盘**：[`research/dec16-dot-v42-v50-0p5b-postmortem`](https://github.com/20171806011/EM-FloatFormer/tree/8ddcbbf5/research/dec16-dot-v42-v50-0p5b-postmortem)（`8ddcbbf5`）—— 裁决 V42–V50 现有实现 `NO_GO`（不支持 0.5B 普遍不可能），给出 `CPU-DESIGN.md`、`toy_diagnostic.py`、`check_grad.py` 与先 `C + 缩小的 A` 路线。
- **Stage 15 Track C + 缩小的 A + 三项联跑零 GPU 实测归档**：[research/stage15_track_ca/README.md](../../research/stage15_track_ca/README.md) · [c5_first_round_0p5b_blind.json](../../research/stage15_track_ca/results/c5_first_round_0p5b_blind.json)（冻结 `Qwen2.5-0.5B-Instruct` C5 32 根逐字节等功率盲测：Gate 0a 文本 `32/32`、Gate 1/2 原始与入模解析逆 `32/32`、`power_only` `64/64` 逐字节一致、末层 `L23` 差 `1.554`、零样本与 2-shot ICL 均 `0/32`，经 M0 修正门禁裁决 `UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE`）· [same_input_8db_comparison.json](../../research/stage15_track_ca/results/same_input_8db_comparison.json)（同输入 8 dB 4 比较器对照：`sps=4` 下非贝叶斯硬汉明与 Top-2 均达 AUROC `1.0`，仅 `sps=1` 真 8 dB 符号信噪比下相干 C4 以 `0.9891` 显著领先）· [lv5_sealed_bench.json](../../research/stage15_track_ca/results/lv5_sealed_bench.json)（先 SHA-256 封存硬比特再开新采的严格 `2b` vs `2b+1` vs `3b` 与旧录音重放对照，9/9 通过）· [track_c_summary.json](../../research/stage15_track_ca/results/track_c_summary.json) · [track_a_summary.json](../../research/stage15_track_ca/results/track_a_summary.json)。

### 5.5 Stage 16 三轨协同实测归档（A100/L4 BF16 + 四进程 LV5，2026-12-16）

- **Stage 16 总目录与复现契约**：[research/stage16_three_tracks/README.md](../../research/stage16_three_tracks/README.md) · [SHA256SUMS](../../research/stage16_three_tracks/SHA256SUMS) · [stage16_three_tracks_colab.ipynb](../../research/stage16_three_tracks/ops_models/stage16_three_tracks_colab.ipynb)
- **Track 1 · 冻结三列宿主 A100 BF16 实测**：[gpu_env.json](../../research/stage16_three_tracks/results/colab_bf16/gpu_env.json) · [track1_3col_bf16.json](../../research/stage16_three_tracks/results/colab_bf16/track1_3col_bf16.json)（`0.5B / 3B / Qwen3.5-4B`：`Gate 0b/0d` 文本数值由 `0/32` 升至 `32/32`，`Qwen3.5-4B` 全门准入，但零样本未对齐 I/Q 三列均 `0/32`，裁决 `TEXT_OR_DIAGNOSTIC_CONTRAST_ONLY`）· [track1_colA_0p5b_cpu.json](../../research/stage16_three_tracks/results/track1_colA_0p5b_cpu.json)
- **Track 2 · Stage 3B 严格 `raw-only` `307D` 残差桥接 L4 BF16 实测**：[gpu_env_track2.json](../../research/stage16_three_tracks/results/colab_bf16/gpu_env_track2.json) · [track2_stage3b_colA_bf16.json](../../research/stage16_three_tracks/results/colab_bf16/track2_stage3b_colA_bf16.json) · [track2_stage3b_colB_bf16.json](../../research/stage16_three_tracks/results/colab_bf16/track2_stage3b_colB_bf16.json) · [track2_stage3b_colC_bf16.json](../../research/stage16_three_tracks/results/colab_bf16/track2_stage3b_colC_bf16.json)（全三列 `768/768` 非零梯度步、`oracle=64/64`、纯文本旁路 `max_abs_diff=0.0`、`power_only=0/64`；`bridge` 与 `soft_tokens` 均收敛至 `ln 2` 随机熵底线且固定间距 `0/16`、盲测 `0/64`，证实冻结宿主逐词元桥接阴性边界）
- **Track 3 · LV5 四进程 OS 隔离基准**：[track3_lv5_isolated_bench.json](../../research/stage16_three_tracks/results/track3_lv5_isolated_bench.json)（`N=4,000`/工况、6/6 故障注入 fail-closed 全过、`q=0.02/0.10/0.25` 方向性 Holm 与 TOST 全过、`NO_HARDWARE_SDR_ATTACHED` 诚实标注）

### 5.6 Stage 17 Route B（无问题 $U(1)$ 物理算子）vs Route A（全注意力门控 LoRA）L4 BF16 实测归档（2026-12-17）

- **总目录与校验清单**：[research/stage17_route_ab/README.md](../../research/stage17_route_ab/README.md) · [SHA256SUMS](../../research/stage17_route_ab/SHA256SUMS) · [stage17_cpu_precheck.json](../../research/stage17_route_ab/results/stage17_cpu_precheck.json)
- **单机 L4 BF16 实测产物（`Qwen/Qwen3.5-4B`, `8.50 CU` 干净单机实跑 / 含重跑总计 `9.88 CU`）**：[gpu_env_stage17.json](../../research/stage17_route_ab/results/colab_bf16/gpu_env_stage17.json) · [stage17_bf16_smoke.json](../../research/stage17_route_ab/results/colab_bf16/stage17_bf16_smoke.json)（`all_smoke_checks_passed = true`、缓存 fork 一致、8 层 `q_proj` 门控隔离、纯文本旁路 `0.0`）· [stage17_route_b_bf16.json](../../research/stage17_route_ab/results/colab_bf16/stage17_route_b_bf16.json)（`B0` 规则程序三盘 `64/64`，冻结无思考 4B `B-Struct` `2/64, 4/64, 0/64`，`B-Cont-Frozen` `0/64, 1/64, 0/64`，`B-Cont-Bridge` `0/64, 0/64, 0/64`，双负控全 `0/64`，定位 `STRUCT_SEMANTIC_OR_REASONING_FAIL`）· [stage17_route_a_bf16.json](../../research/stage17_route_ab/results/colab_bf16/stage17_route_a_bf16.json)（`3.15M` 全注意力门控 LoRA `A1` `13/64` FAIL，精确分解为双对 `13` vs 双反 `11` vs 未翻转 `40` `p=0.8388`、`mean_fit_loss ≈ 0.946 ≈ ln 2 + 0.25`，双负控 `0/64`，严格止损 `A2 = NOT_RUN`）

### 5.7 Stage 18 `B0` 物理相干算子 × 解锁宿主能力 L4 BF16 实测与因果机制探针（2026-12-17）

- **总目录与校验清单**：[research/stage18_operator_host/README.md](../../research/stage18_operator_host/README.md) · [SHA256SUMS](../../research/stage18_operator_host/SHA256SUMS) · [stage18_cpu_precheck.json](../../research/stage18_operator_host/results/stage18_cpu_precheck.json)
- **预注册 L4 BF16 实测产物（`Qwen/Qwen3.5-4B`，净耗 `5.00 CU`，`Active assignments: 0`）**：[gpu_env_stage18.json](../../research/stage18_operator_host/results/colab_bf16/gpu_env_stage18.json) · [stage18_bf16_smoke.json](../../research/stage18_operator_host/results/colab_bf16/stage18_bf16_smoke.json) · [stage18_bf16_smoke_fla.json](../../research/stage18_operator_host/results/colab_bf16/stage18_bf16_smoke_fla.json)（`all_smoke_checks_passed = true`，`deceptive_text_native_bypass = 0.0`，Triton FLA 0.6.1 fork 误差 `0.0 / 0.0625`）· [stage18_route_b_early_bf16.json](../../research/stage18_operator_host/results/colab_bf16/stage18_route_b_early_bf16.json)（`B-Diag-1` `3/16` / `63/96`，`loss = 0.3375`，触发 `NOT_RUN_EARLY_GATE`）· [stage18_route_a_smoke_bf16.json](../../research/stage18_operator_host/results/colab_bf16/stage18_route_a_smoke_bf16.json)（`nothink` `0/8, 0/8, 0/8` 且 `SINGLE_ROW = 4/4`；`think <=128` `136/136` 全截断，触发 `NOT_RUN_THINK_TRUNCATION_STOP`）· [stage18_summary.json](../../research/stage18_operator_host/results/colab_bf16/stage18_summary.json)
- **严格隔离的事后探索性因果机制探针（非确证性）**：[stage18_posthoc_diag_probes.json](../../research/stage18_operator_host/results/colab_bf16/stage18_posthoc_diag_probes.json)（`1,536` token 放宽思考证得 `B1` 反事实翻转可解但需 `938–1536+` token；`B-Cont` 即使 10.5× 范数对齐 + `30.47M` 全 32 层 LoRA 仍 `fit 3/16, dev 0/16`；决定性对照 **Test X `B-Struct + 3.15M` 8 层 Full-Attn Prefix-Latched LoRA** 非思考直出仅 16 根训练即达 `loss = 0.0001`、`fit16 = 16/16`、**未见 `dev16 = 16/16 (96/96 = 100%)`**、`POWER_68 = 0/16`，确立 Stage 19 确证主线 Route C）

---

## 6. 明确保留在本地、禁止同步至公开仓库的文件类别

- 密封私有盲测真值与私有种子（如 `stage10_private_truth/`、`SEEDS_PRIVATE.json`、`phase2_fresh*`）
- 私有代理派发脚本、会话原始日志、编译错误转储与临时克隆目录（`dispatch_dot_*.py`、`*_events.jsonl`、`*_stderr.log`、`dot_push_work/`）
- `.pyc` / `__pycache__` / `*.log` / 大型二进制权重（`.pt`/`.ckpt`）

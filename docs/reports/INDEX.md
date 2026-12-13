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

## 5. 明确保留在本地、禁止同步至公开仓库的文件类别

- 密封私有盲测真值与私有种子（如 `stage10_private_truth/`、`SEEDS_PRIVATE.json`、`phase2_fresh*`）
- 私有代理派发脚本、会话原始日志、编译错误转储与临时克隆目录（`dispatch_dot_*.py`、`*_events.jsonl`、`*_stderr.log`、`dot_push_work/`）
- `.pyc` / `__pycache__` / `*.log` / 大型二进制权重（`.pt`/`.ckpt`）

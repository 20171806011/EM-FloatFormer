# EM-FloatFormer 研究进展

更新于 2026 年 12 月 13 日（分支 `research/stage10-obs-to-operator-v2`，最新审计基线提交 `1619bded`）。

**当前处于 [vNext 总实验蓝图](plans/em_llm_true_experimental_plan.md) 的 Phase 2（关系前端与可读性表征诊断）`V2-I` 收官与下一阶段拍板节点。** 当前所有 Phase 2 V2-A 至 V2-I 均在本地零 GPU 条件下完成（`$0.00` 额外 GPU 支出，未启封 `phase2_fresh1` / `phase2_fresh2`）；顶层状态为 **`DIAGNOSTIC_HISTORY_ONLY` · `NO_GO` · `selected_arm: null` · `phase3a_admitted: false`**。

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

## 二、当前未决的下一阶段决策边界（等待拍板）

截至 `1619bded`：GPU 支出仍为 `$0.00`，`phase2_fresh1` / `phase2_fresh2` 未启用，[V2-I 终审报告 Part 4](../research/stage14_open_signal/results_phase2_v2/astra_v2i_zero_gpu_audit.md#options) 列出三条候选路线：

1. **选项 A（继续零 GPU，补齐 `C25 + S_absorb` 同协议证据）**：在固定容差与协议下补跑 `C25` 的 `TIMING`/`FREQ`，确认四端点达标后再决定是否封存唯一候选并启封 `phase2_fresh1`/`phase2_fresh2` 独立母组确证。
2. **选项 B（继续零 GPU，编码器机理诊断）**：针对 `v2i_s3` 全包定时半宽负偏（`H` 平均 `-78.5` 样点）、`C5 s2243900` 跌至 `320` 与 `edge/clean/band/R` 第 `35` 页弱峰丢失做因果排查。
3. **选项 C（工程线独立烟测，需单独批准 Colab L4 Stage A `≤ 15 CU`）**：区分“冻结 116-slot 接口形状”与“冻结科学候选”，先在真实 `Qwen3.5-4B` 上验原生 BF16、文本零退化旁路、KV Cache/游标与显存边界。

---

## 三、定期同步机制

所有本地研究总计划、云端 Dot 理论推导报告、Astra 联席咨询记录、取证 JSON 及 CI 证书通过 [scripts/sync_research_to_github.py](../scripts/sync_research_to_github.py) 执行卫生与密钥门禁检查后定期同步至 `docs/`，同步文件及 SHA-256 记录于 [docs/SYNC_MANIFEST.json](SYNC_MANIFEST.json)。密封私有盲测真值、私有代理脚本及大于 25 MB 的临时权重/日志均由硬规则自动排除。

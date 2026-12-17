**V2-A 已集成并通过真实检查点契约测试。决策：保留零门 QR 作为默认路径，不晋级 Phase 3A。** 加性接口保护了原始波形逆算，但没有保护锁定浅探针的频率成绩，也没有救回幅度浅层读出。以下均为 **`DIAGNOSTIC_HISTORY_ONLY`**，未使用新确认切分。

### 八臂实测

每格为 **512 对中两个成员均正确的对数**。两种探针读取相同的 `24×2560` 谱槽；FP32 拟合、BF16 输入评估。每端点 2,048 训练对、40 epochs、batch 128、fit seed `2241900`。

| 实验臂 | 频率 shallow | 频率 linear | 幅度 shallow | 幅度 linear |
|---|---:|---:|---:|---:|
| `qr_baseline` | 407 | 153 | 0 | 287 |
| `a_qr_no_u` | 365 | 153 | 0 | 289 |
| `old_mix_rho05_const` | 321 | 129 | 0 | 319 |
| `old_mix_rho05_recon` | 315 | 122 | 1 | 478 |
| `v2a_add_cap0125_centered_const` | 345 | 142 | 0 | 291 |
| `v2a_add_cap0125_centered_recon` | 384 | 148 | 0 | **486** |
| `v2a_add_cap0125_uncentered_recon` | 347 | 146 | 0 | 339 |
| `v2a_add_cap025_uncentered_recon` | 266 | 130 | 0 | 439 |

**(a) 衰减与注入。** `407 → 365 → 321`：纯 QR 缩放损失 **42 对，−8.20 pp**；在同一缩放上加入旧常量模板再损失 **44 对，−8.59 pp**，合计 **−16.80 pp**。这是包含逐臂校准和重拟合的顺序对照，不是能量比例。固定同一套 QR 探针权重时，三者为 `407 → 406 → 160`，说明不能把重拟合后的全部损失解释为输入信息消失。

**(b) 频率回退没有消除。** 历史 −3 pp 点差线要求至少 **392/512**；最接近的居中 recon 为 **384/512，−4.49 pp**（配对 LCB90 **−7.42 pp**）。同一批居中 recon 嵌入交给**冻结的 QR 探针**却得到 **410/512**。正交性保护的是已知的 \(Q_s^\top\) 逆投影，不是学习到的 64 维投影、LN 和池化；实测还表明校准与重拟合会影响结果，不能单独归咎于 LN。指定八臂中没有居中 `cap=0.25`，不对它外推。

**(c) 居中确实删除 `h` 的页均值，但没有删光幅度信息。** 幅度孪生对的 \(\Delta h\) 平方能量有 **91.43%** 位于页均值分量；这不是标签信息的百分比。同为 `cap=0.125`，居中反而把线性成绩从 **339 提到 486**，浅探针却仍是 **0 对、零跨阈值率**。旧 `const_nuisance` 只对样本恒定，24 个槽位的向量不同；另用真实检查点验证了**真正跨槽恒定**的 `h` 经居中逐位回退 QR。与 V2-B 配合时，仍需证明通用残差能被同一浅探针利用，而不只是能被线性探针或解析逆读出。

### 验证与资源

- **契约与 P0：**真实 C5 的 16 对完整 `92×2560` BF16 `power_only` 包逐位相等，关系编码器调用 **0 次**。零门 eval 精确回退、train 门梯度非零，四种模式的 raw/meta 均通过逐位检查。1,000 页压力测试中，**875/875** 非零页 NRMSE <2%，**125/125** 静默页精确为零；两个端点的 BF16 逆算 DSP 降幅均为 **0.00 pp**。八臂全部逐槽谱误差界检查通过。
- **历史复现与资源：**旧 JSON 中可比的 **9/9 份完整探针记录逐项完全一致**。成功进程退出 **0**，墙钟 **1,605.570 s**，Windows `PeakPagefileUsage` **2,052,763,648 bytes**，低于十进制 3 GB；GPU **$0.00**。首次进程在拟合完成后的 P0 NumPy 范数处遇到 OpenMP 冲突，退出 3；改用 Torch FP64 范数后按原协议重放，**32/32 个 BF16 计数吻合**。两次进程墙钟合计 **3,164.762 s**，不算独立复验。
- **最终 pytest 原样末段**（退出 0，0 失败、0 跳过）：

```text
research\stage14_open_signal\tests\test_phase2_v2_interface.py ......... [ 50%]
.........                                                                [100%]

============================= 18 passed in 34.57s =============================
```

**仓库新增 5 个文件：**[生产接口](../../../research/stage14_open_signal/phase2_v2_interface.py)、[契约测试](../../../research/stage14_open_signal/tests/test_phase2_v2_interface.py)、[可复现 CPU 驱动](../../../research/stage14_open_signal/phase2_v2a_cpu_ablation.py)、[清洗后的完整 JSON](../../../research/stage14_open_signal/results_phase2_v2/phase2_v2a_interface_cpu_ablation.json)、[定量审计与决策说明](../../../research/stage14_open_signal/results_phase2_v2/astra_v2a_interface_audit.md)。`check_hygiene` 实扫 **5 个文件、0 hits**。旧 `results_phase2/` 和受保护路径未写入；HEAD 仍为 `ba9d18f`，未 commit、push 或运行 Lean。

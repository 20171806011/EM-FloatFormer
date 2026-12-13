**116-token 独立关系槽在两个指定端点上同时奏效；Dot V2-B 尚未解决推广集上的相位和时序定位。** 两项全量 CPU 实验均已完成，GPU 花费 **$0.00**，两次进程的私有内存峰值都低于 3 GB。[统一审计报告](research/stage14_open_signal/results_phase2_v2/astra_v2_breakthrough_audit.md)

以下均为 **BF16 导出后，512 对双胞胎中两名成员都答对的对数**，不是单样本准确率。两项实验分别完成 18 和 24 次固定读出拟合，每次 2,048 对训练样本、40 轮、1,280 步；编码器更新次数为零。结果仅属 `DIAGNOSTIC_HISTORY_ONLY`。

### 116-token 七臂结果

| 臂 | 频率·浅层 | 幅度·浅层 | 频率·展平线性 | 幅度·展平线性 |
|---|---:|---:|---:|---:|
| `spec24_qr` | 407 | 0 | — | — |
| `rel24_uh_only_beta_s` | 0 | 509 | 3 | 462 |
| `rel24_uh_only_unit` | 0 | 509 | 3 | 472 |
| `split48_qr_plus_const` | 434 | 0 | — | — |
| `split48_qr_plus_recon` | 429 | 488 | — | — |
| `full116_qr_plus_const` | 370 | 0 | — | — |
| `full116_qr_plus_recon` | **473** | **478** | — | — |

- **H1 比 H2 更符合结果。** 直接读 192 维 `h` 的历史幅度成绩是 **510/512**；纯 `U h` 投到 2,560 维后，两个比例的浅层读出都是 **509/512**。因此，`2560→64` 本身不足以解释旧共享槽里的幅度崩溃。纯关系槽也不能取代 QR：其浅层频率是 **0/512**。
- **分槽恢复了两项能力，但对照的含义不同。** split48 recon 的频率高于 QR，却比同布局常量对照少 5 对；不能把全部频率收益归给 `h`。full116 recon 则比自己的常量对照多答对 **103 对频率、478 对幅度**。
- **恢复没有以反演为代价。** 真实 C5 `power_only` 和时序 `metadata_only` 双胞胎的完整 `(116,2560)` BF16 包逐位相等，两种旁路均为 **0 次关系编码器调用**。1,000 页 P0 压力测试中新旧反演最大差 **0.0**；875/875 个合格非零页通过 NRMSE 门槛，125 个静默页精确为零。17 维坐标读出为 **232,193 / 232,322** 参数（单／双输出），均低于 250,000。

### Dot V2-B 四端点结果

时序列为 **答对对数（边界误差中位数，样本）**；C5 列为 **答对对数（环绕相位误差中位数，弧度）**。时序 ID 和 OOD 使用同一套拟合权重。

| 表征 | 读出 | 幅度 | 频率 | 时序 ID | 时序 OOD | C5 OOD |
|---|---|---:|---:|---:|---:|---:|
| raw | 线性 | 252 | 0 | 0（1785.6） | 0（2236.3） | 0（1.57073） |
| raw | 浅层＋坐标 | 217 | 166 | 5（633.1） | 0（1293.8） | 0（1.57080） |
| raw | 浅层无坐标 | 39 | 249 | 0（1888.3） | 0（2047.7） | 0（1.57079） |
| RMS | 线性 | 315 | 18 | 119（147.9） | 0（1931.4） | **1（1.58205）** |
| RMS | 浅层＋坐标 | **486** | **512** | **362（66.3）** | **2（942.3）** | 0（1.57079） |
| RMS | 浅层无坐标 | 132 | **512** | 0（1888.4） | 0（2010.4） | 0（1.57080） |

**相位信息可区分，不等于相位可读。** 两种表征在 BF16 下都区分了全部 512 对 C5 双胞胎和全部 512 个共轭对照。双胞胎／共轭的平均 `‖Δh‖₂`，raw 为 **0.52833 / 419.23498**，RMS 为 **0.33386 / 51.89358**。然而四个浅层 C5 读出全为零；RMS 线性的 **1/512** 是字面上的非零，不是可靠突破。每个变体检查了 **101,449,728** 个特征标量，均无 BF16 非有限值；归一化把最大 BF16 幅值从 **20,864** 降到 **14.1875**。

**不建议据此直接上 Colab Pro+ 做大规模 SSL。** RMS 是值得保留的零编码器训练频率／幅度基线，但最佳时序 OOD 只有 **2/512（0.39%）**，低于历史 **17/512（3.32%）**。下一步值得在 CPU 上分别检验：跨区复积中的载波相位 `2πνΔt` 是否妨碍相对相位读出，以及固定区域聚合是否妨碍边界跨尺度泛化。两者是待验证解释，不是本轮已证实的原因。**不晋级 Phase 3A。**

### 验收与文件

| CPU 实验 | 驱动墙钟时间 | 完整进程墙钟时间 | Windows `PeakPagefileUsage` | 退出码 |
|---|---:|---:|---:|---:|
| 116-token | 3,121.700 s | 3,126.812 s | **1,965,395,968 B** | 0 |
| V2-B | 847.464 s | 853.281 s | **1,401,876,480 B** | 0 |

116-token 测试 **10 passed**；V2-B 测试 **20 passed**；最终联合回归 **30 passed，0 failed，0 skipped**。九个新增仓库文件经 `check_hygiene` 检查为 **0 hits**。V2-A、旧 Phase 2 结果及受保护路径未修改；未运行 Lean、commit 或 push。

| 新增文件组 | 文件 |
|---|---|
| 116-token | [模块](research/stage14_open_signal/phase2_v2_116tok.py) · [测试](research/stage14_open_signal/tests/test_phase2_v2_116tok.py) · [CPU 实验驱动](research/stage14_open_signal/phase2_v2_116tok_cpu_ablation.py) · [完整 JSON](research/stage14_open_signal/results_phase2_v2/phase2_v2_116tok_cpu_ablation.json) |
| V2-B | [编码器](research/stage14_open_signal/phase2_v2b_encoder.py) · [测试](research/stage14_open_signal/tests/test_phase2_v2b_encoder.py) · [CPU 审计驱动](research/stage14_open_signal/phase2_v2b_baseline_cpu_audit.py) · [完整 JSON](research/stage14_open_signal/results_phase2_v2/phase2_v2b_baseline_cpu_audit.json) |
| 汇总 | [统一报告，含 FP32/BF16 对照、误差及复现说明](research/stage14_open_signal/results_phase2_v2/astra_v2_breakthrough_audit.md) |

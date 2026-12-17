**本轮四端点零 GPU CPU 实证闭环已完成。** 共完成 34 次冻结探针拟合、43,520 次优化更新，两个正式计算子进程均以退出码 `0` 结束。原始输出已独立复算，新增 11 个文件，既有 HEAD 文件零修改。

最重要的结果是：**统一表征首次在本轮实测中将 116-token 全包的频率、正序幅度、正反序 C5 全部打到 512/512，时域两个 OOD 均达到 449/512。** 但反序幅度仍是明确短板，不能宣布四端点全部攻克。

## 一、最终四端点成绩

以下均为原版 `CalibratedPhase1ShallowProbe`，2048 训练对、512 测试对、40 epoch、1280 steps，BF16 导出后成对计分。没有训练角色交换。

| 端点 | 原始 E1+E2 | 统一 H 直读 | 纯 U 投影 | 116 常数对照 | **116 V2E** |
|---|---:|---:|---:|---:|---:|
| 开放有符号频率 OOD | 512 | 512 | 482 | 370 | **512** |
| 幅度排序 OOD | 512 | 512 | 462 | 0 | **512** |
| 时域 ID | 512 | 512 | 512 | 0 | **512** |
| 时域 OOD | 22 | 412 | 512 | 0 | **449** |
| C5 正序 OOD | 512 | 512 | 512 | 0 | **512** |
| 幅度反序 OOD2 | 0 | 512 | 291 | 0 | **242** |
| 时域长沿 OOD2 | 13 | 399 | 512 | 0 | **449** |
| C5 反序 OOD2 | 125 | 512 | 507 | 0 | **512** |

每格分母均为 512。116 V2E 上述八个切片的 FP32 与 BF16 正确对数完全相同。

### 116-token 全包误差

| 端点 | BF16 中位误差 | 最大误差 |
|---|---:|---:|
| 频率 OOD | 0.001162 cycles/sample | 0.004392 |
| 时域 ID | 20.06 样点 | 58.26 |
| 时域 OOD | 63.01 样点 | 206.61 |
| 时域 OOD2 | 88.18 样点 | 170.19 |
| C5 正序 | 0.01830 rad | 0.11499 |
| C5 反序 | 0.05203 rad | 0.57507 |

## 二、两项联合干扰悬疑

### 悬疑 A：时域崩塌的主要干扰来源

默认仓库种子下，五个预声明变体的正式 BF16 实测：

| 24×192 变体 | 时域 ID | 时域 OOD | OOD 中位误差 |
|---|---:|---:|---:|
| `e2_only` | 512 | 360 | 87.49 |
| `e1_e2_full` | 512 | 22 | 374.34 |
| `without_cdf` | 474 | 0 | 505.85 |
| `without_chron` | 512 | 22 | 374.34 |
| **`v2e_unified`** | **512** | **412** | **77.02** |

冻结完整联合臂权重，另外进行了同噪声、同位置的载频 × 脉宽反事实：

| 物理干预 | 平均最大边界误差 |
|---|---:|
| 基准 | 22.31 样点 |
| 只换载频 | 229.89 |
| 只换脉宽 | 78.18 |
| 同时换载频与脉宽 | 406.13 |

载频主效应 `+207.57`、脉宽主效应 `+55.87`、非加性交互 `+120.37` 样点。

仅改变载频时，冻结读者输出变化的路径积分归因为：

- `144:192` 短滞后：**41.34%**
- `136:138` 全页 lag-1：**32.94%**
- `126:128` 区域 lag-1：**16.06%**
- `0:8` 原始 FIR 功率：6.36%

**证据主要指向载频敏感的相关特征群，而不是绝对电平或 FIR 零点单独导致。** 上述百分比是固定权重的输出变化归因，不是逐组删除重训的独立因果效应。

另用云端第一轮数据种子复核，得到 E2 单用 `204/512`、联合 `30/512`。复现了崩塌方向，**没有精确复现云端的 `274→24`**，该差异已原样保留。

### 悬疑 B：反序幅度与 C5 的快捷方式不同

| 变体 | 幅度反序 | C5 反序 |
|---|---:|---:|
| E1+E2 完整 | 0 | 125 |
| 仅删除 CDF | 297 | 127 |
| 仅删除时间序 C | 0 | 191 |
| **统一 H** | **512** | **512** |

完整臂的双胞胎输出变化归因显示：

- 幅度：CDF 贡献 **99.02% / 99.31%**（正序 / 反序）。
- C5：时间序 C 贡献 **87.08% / 85.26%**。

统一 H 在幅度与 C5 的正序、反序以及各自仅交换测试角色的全部八格均达到 `512/512`。

但是，**116 槽集成后，幅度反序下降到 242/512**；仅交换公开角色后变为 `510/512`。这项退化尚未解决。

## 三、不可违反契约的实测结果

| 检查项 | 实测 |
|---|---:|
| C5 `power_only` 整包 BF16 逐位相同 | **16/16** |
| Timing `metadata_only` 整包 BF16 逐位相同 | **16/16** |
| 两类旁路 V2E 编码器调用 | **0 / 0** |
| P0 逆重建相对 Stage 14B 最大差 | **0.0** |
| 合法非零页 NRMSE < 0.02 | **875/875** |
| 最大合法页 NRMSE | 0.0028565963 |
| 静默页精确为零 | **125/125** |
| Timing / Frequency 坐标 10:14 | 精确为零 |
| U 等距谱范数缺陷 | 6.155×10⁻⁷ |
| U 与旧子空间最大交叉谱范数 | 4.896×10⁻⁷ |
| `beta_r` | 0.6570129990577698 |
| 全包读者参数量 | 232,193 / 232,322 |
| GPU 支出 | **$0.00** |

另外，直接调用经过 SHA-256 核验的 Dot 原始 E1、E2 实现进行独立比对，四端点共 256 个成员与遮挡条件的联合 FP32 特征整数位视图一致，最大差 `0.0`。

## 四、执行、内存和回归审计

Windows Job Object 私有提交硬限：`2,999,984,128 bytes`。

| 独立子进程 | 完整墙钟时间 | PeakPagefileUsage | 退出码 |
|---|---:|---:|---:|
| 联合干扰实测 | 1,035.628 s | 1,539,895,296 bytes | 0 |
| 116-token 全量实测 | 3,712.586 s | 2,120,458,240 bytes | 0 |
| 最终五模块回归 | 78.787 s | 1,286,905,856 bytes | 0 |

最大环境维瞬态文件映射为 `4,865,392,640 bytes`，不是私有训练集张量。

最终独立回归命令：

```bash
python -m research.stage14_open_signal.phase2_v2e_runtime pytest \
  research/stage14_open_signal/tests/test_phase2_v2e_*.py \
  research/stage14_open_signal/tests/test_phase2_v2_interface.py \
  research/stage14_open_signal/tests/test_phase2_v2_116tok.py \
  research/stage14_open_signal/tests/test_phase2_v2b_encoder.py
```

实际输出：

```text
76 passed in 77.20s (0:01:17)
```

独立原始数据复算输出：

```text
independent raw score, provenance and cross-layout checks passed
```

最终仓库检查：

```text
{'hygiene_hits': 0, 'files_scanned': 11, 'hits': []}
partial and temporary results: 0
```

- `git diff --name-only HEAD`：空输出。
- HEAD 保持 `bce246e686afffb4ff794a6b4fa086ef4a509d3e`。
- 初始已有的未跟踪 `research/stage11_pilot/` 未操作。
- 未 commit、push、运行 Lean、Modal、Colab 或 GPU。

## 五、交付文件

全部位于 `research/stage14_open_signal/`。

**核心报告及全量原始数据：**

- [统一实证报告 astra_v2e_4ep_audit.md](../../../research/stage14_open_signal/results_phase2_v2/astra_v2e_4ep_audit.md)
- [联合干扰完整 JSON](../../../research/stage14_open_signal/results_phase2_v2/phase2_v2e_interference_cpu_audit.json) — 4,791,560 bytes
- [116-token 四端点完整 JSON](../../../research/stage14_open_signal/results_phase2_v2/phase2_v2e_116tok_4ep_cpu_audit.json) — 2,652,328 bytes

两份 JSON 均保存逐成员原始预测、测试真值、逐对通过位、训练统计、输入摘要、种子和内存审计。

**新增源码与测试：**

- [phase2_v2e_encoder.py](../../../research/stage14_open_signal/phase2_v2e_encoder.py)
- [phase2_v2e_116tok.py](../../../research/stage14_open_signal/phase2_v2e_116tok.py)
- [phase2_v2e_interference_cpu_audit.py](../../../research/stage14_open_signal/phase2_v2e_interference_cpu_audit.py)
- [phase2_v2e_116tok_cpu_audit.py](../../../research/stage14_open_signal/phase2_v2e_116tok_cpu_audit.py)
- [phase2_v2e_runtime.py](../../../research/stage14_open_signal/phase2_v2e_runtime.py)
- [phase2_v2e_verify.py](../../../research/stage14_open_signal/phase2_v2e_verify.py)
- [test_phase2_v2e_encoder.py](../../../research/stage14_open_signal/tests/test_phase2_v2e_encoder.py)
- [test_phase2_v2e_116tok.py](../../../research/stage14_open_signal/tests/test_phase2_v2e_116tok.py)

## 六、架构裁决

**保留统一岛图表征与独立 116 槽路线，继续零 GPU，暂不进入 Colab Pro+ SSL。**

频率、正序幅度、正反序 C5 已有本轮满分证据；时域外推仍各失去 63 对，反序幅度仍失去 270 对。尤其直接 H 的满分不能替代全包实测结果。

本轮证明了受保护接口可以同时承载四端点的有效信息，但尚未证明 Masked I/Q SSL 可以解决剩余的角色绑定与外推问题，也没有获得独立种子确认。

```yaml
classification: DIAGNOSTIC_HISTORY_ONLY
selected_arm: null
phase3a_admitted: false
gpu_spend_usd: 0.0
```

**本轮到此冻结，所有正负结果均已保留。**

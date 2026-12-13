# 核验范围与恢复记录

## 1. 哪部分是恢复，哪部分是新增

本目录是一次独立恢复，不是对旧包就地修改。早期目录只有 341 份 Lean 片段，没有相应的最终封存记录。后续迁移工作树登记的 783 份片段与之同名 330 份，其中 327 份相同，3 份有变更；另有 453 份仅见于迁移树。早期另 11 份没有被迁移清单登记，**没有**混入这次证明。目录名、时间戳和计划文件能说明项目沿革，不足以将每条定理都归为某一次会话新写的结果。

恢复冻结输入为 824 件、2,424,632 字节：迁移树 783 个 Lean 片段、26 个 Python 文件、7 篇原文、原验证脚本、工具链标记、原精确计算记录、两份来源查找索引，另有 3 个合并工具和配置。该输入清单 SHA-256 为 `0e2c3c498368e0a229112a2a60517f1bdc8dd5a6279195ad3779071e8babb6ea`，是恢复时的本地记录，不是远端签名。验证与发布采用下面**同一份**合并证明树，不需要旧目录。

| 阶段 | 证明组（另有 Replay） | 源码节 | 具名定理 | 证据 |
|---|---:|---:|---:|---|
| pack34 | 106 | 742 | 3,592 | 早期完整重放记录 |
| pack35 | 110 | 764 | 3,692 | 旧后台检查结束后取得完整记录，非仅凭启动命令 |
| 恢复全案 | 115 | 783 | 3,773 | 独立空目录重放，见 [records/lean.txt](records/lean.txt) |

前两阶段的分组源码与最终对应前缀逐字节相同；它们的入口、节映射和完整验证记录各自的 SHA-256 见 [records/prefixes.tsv](records/prefixes.tsv)。[check_recovery.py](check_recovery.py) 从全案记录截取对应模块，接上公共入口检查记录和**该阶段**的合计行，再核对历史摘要。它不会把合成前缀伪装成新跑了两次 Lean。相对 pack35 的最后五组共 19 节、81 个具名定理：

| 组 | 节 | 定理 | 核心内容 |
|---|---:|---:|---|
| [TwoStreamUpper](TwoStreamUpper.lean) | 7 | 32 | 以两种精度制作联合分隔和闭合轨道 |
| [TwoUniformRates](TwoUniformRates.lean) | 3 | 13 | 一致上界及固定困难参数的极限 |
| [TwoTypicalRates](TwoTypicalRates.lean) | 2 | 8 | 体积尾界、几乎处处极限 |
| [TwoIntegerCommands](TwoIntegerCommands.lean) | 6 | 24 | 整数命令与校准精度 |
| [TwoDigitalMinimax](TwoDigitalMinimax.lean) | 1 | 4 | 统一有限校准的最坏情形极限 |

合并只改导入关系、节外壳与公理查询的位置。[records/sources.tsv](records/sources.tsv) 保存各片段的原始导入与原始字节摘要；[sections.tsv](sections.tsv) 标出正文范围。`check_recovery.py` 会在内存中逐一逆构 783 份原始 Lean 文本并验摘要，重建每组、核对 [theorems.tsv](theorems.tsv) 的定理名、行号、归属及记录顺序。**编译和内核回放对象是合并源码**，并非声称又按 783 条孤立的导入链重编译。原有 36 项非 Lean 复跑材料逐字节照录，见 [records/original.sha256](records/original.sha256)。不分发来源查找索引、私有工作记录、临时构建或缓存。

恢复新增的是 README、FOG、STREAM、本审计说明、恢复核查工具、附加算术入口、独立切点与轨道核对及相应记录。原有 Lean 证明与原 CPU 结果并未为匹配测试而修改。

## 2. 如何复跑

已用本地 Linux x86-64、Python 3.12.16、Lean 4.36.0 正式版（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）及对应已构建 Mathlib。核验时的本地材料摘要如下，未在此包内附二进制依赖：

| 对象 | SHA-256 |
|---|---|
| `lean-4.36.0-linux.tar.zst` | `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` |
| `mathlib4.tar.gz` | `0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f` |
| `mathlib4/lake-manifest.json` | `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5` |

在清洁的本目录执行，不用 Python `-O`，避免修改换行符。`check.sh` 还核查清单无遗漏、无符号链接；用户生成的临时输出请放在目录外。保留脚本原貌，调用时写 `bash` 即可。

```bash
bash check.sh --cpu
M2_TOOLS=/path/to/m2-tools bash check.sh
# 或者：lean 和 leanchecker 已经在 PATH 上，指定已构建的依赖树
MATHLIB_ROOT=/path/to/mathlib4 bash check.sh
```

后两条是二选一。已有工具根目录应包含 `lean-4.36.0-linux/bin` 和 `mathlib4/.lake/build/lib/lean` 及各依赖的构建产物；也可以自行提供 `LEAN_PATH`。本包不自动下载工具。完整模式先验清单及算术，再运行原 [kernel.py](kernel.py)。生成首份全案记录时使用的等价分步命令如下；为防止覆盖，示例将输出放在目录外。

```bash
M2_TOOLS=/path/to/m2-tools bash verify.sh --emit-lean > ../replayed-lean.txt
cmp records/lean.txt ../replayed-lean.txt
bash check.sh --cpu
```

`--emit-lean` 专供生成公理记录，跳过档案和算术核对。正式复现宜直接用 `bash check.sh`。每一组与入口在空临时目录执行：

```text
lean -j2 --trust=0 -DwarningAsError=true -o GROUP.olean GROUP.lean
leanchecker -v GROUP
```

最后 `leanchecker --fresh -v Replay`。记录逐个查询 `#print axioms`，白名单只有 `propext`、`Classical.choice` 和 `Quot.sound`，并检查源码没有 `sorry`、`admit`、新增公理、`unsafe`、`extern` 或 `native_decide`。`--trust=0` 是内核信任设置，不等于不使用数学公理，也不代表机械地验证了中文表述与现实设备之间的对应。

## 3. 精确计算和边界

* [exact.py](exact.py) 重新生成[原九组记录](records/exact.json)，按字节比较；[window_check.py](window_check.py) 独立核对已存的窗口证书与表。
* [recovery_exact.py](recovery_exact.py) 另行接入迁移树中已有但没有列入 `exact.py` 的四组计算，见 [records/extended.json](records/extended.json)。包括方向错用、四张整数表的 10,784 条转移、三点装置的 683 种关联模式、与有限价格求解器的独立原始风险核对。这是有理算术验证，不是神经网络训练。
* [joint_recheck.py](joint_recheck.py) 为恒等参数独立编写有限控制器与负对照，直接从整数模运算复核 `orbitBill`。方向核的交叉核对调用旧的 `wedge.run`，不是两份完全独立的概率引擎。检查明细在 [records/joint.json](records/joint.json) 与 [STREAM](STREAM.md) 末节。

**证明边界。** 以 [theorems.tsv](theorems.tsv) 及对应 Lean 语句的假设、量词为准。尤其 `streaming_ae` 和 `packed_limit` 的极限本身已进入 Lean，不只验证有限网格。一般解析收缩到短词条件的 Noether/Baire 步骤、固定倍半径转为位数的推论、对数展开及上整、把单行中心界合成为两点中点的公式，以及对实验与部署的解释，有书面内容。Python 实现与 Lean 定义之间没有整体程序精化证明。没有以有限样例代替连续全域的证明，也没有据此宣称所有装置、任意测量次数或整套普适理论均已解决。

### CPU 记录索引

[records/exact.json](records/exact.json) 没有为新增测试改版。下列记录均为精确有限计算，范围由脚本内的参数决定：

| 键 | 检查入口 | 可核查的内容 |
|---|---|---|
| `signed_measurement` | [signature.py](signature.py) | 两组有理取向、70 个满秩子式及六对同分对照 |
| `integer_controller` | [check_wheel.py](check_wheel.py) | 有限表、角度与原始潜变量风险 |
| `noisy_stamp` | [visible.py](visible.py) | 方法记录受噪时的整数写回及有效核对照 |
| `direct_quadratic` | [check_plateau.py](check_plateau.py) | 边界网格、重叠区间链与反向收紧检查 |
| `six_answers` | [six.py](six.py) | 六个末名情形的代数数判号与闭端点接触 |
| `late_windows` | [window_check.py](window_check.py) | 10 份窗口证书、8 份在线表 |
| `binary_four_worlds` | [finite_binary.py](finite_binary.py) | 四种可达历史，连续动作下的共享名结构，上下界分开计算 |
| `periodic_controller` | [period.py](period.py) | 周期二分界的有理表、两种参数中的转移与收据路径 |
| `auxiliary_arithmetic` | [arithmetic.py](arithmetic.py) | $1/\sqrt2$ 轨道的两种整数算法、4,512 组终端块形状 |

[records/extended.json](records/extended.json) 的四个入口分别为 [wedge.py](wedge.py)、[check_bank.py](check_bank.py)、[triad.py](triad.py) 与 [check_training.py](check_training.py)。`upper`、`lower` 等包围值按有理数比较，除脚本明确核对相等的实例外，不把狭窄区间当作精确等式。

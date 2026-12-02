# 复现与形式化覆盖

在 Linux x86-64 上用 Lean 4.24.0（提交 `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`）与 Python 3.12.14 实际运行。Lean 文件仅导入随工具链分发的 Std 或本目录源码。官方 Linux 发行压缩包 `lean-4.24.0-linux.tar.zst` 的 SHA-256 为 `b14f5e5159219dd1a1956c3b806813319f5e94ccd5bdfd56f54520609a5bb5ec`，与 release 元数据一致。[工具链](https://github.com/leanprover/lean4/releases/tag/v4.24.0)

从仓库根目录执行。使用 elan 时，本目录的 `lean-toolchain` 指定了版本；已解压官方包时，可令环境变量 `LEAN` 指向其 `bin/lean`。构建每次创建一个空的临时 olean 目录，按依赖顺序逐个编译，以警告为失败，最后删除临时文件。

```bash
bash research/dec02_m6_math/check_lean.sh
python3 research/dec02_m6_math/check_thresholds.py
```

9 个 Lean 模块的最终构建命令、全部 40 条 `#print axioms` 的输出和退出结果已保存。可用下面的命令复核提交中的输出。在本任务环境中，`LEAN` 实际设为 `/tmp/m6-toolchain/lean-4.24.0-linux/bin/lean`。公开定理的公理依赖最多为 Lean 标准的 `propext`、`Classical.choice`、`Quot.sound`；算例中另有零公理输出。证明源没有占位证明、自设公理或 `native_decide`。此处已运行的是本地内核。[Lean 完整输出](evidence/lean-axioms.txt) · [枚举完整输出](evidence/exhaustive.txt)

```bash
set -e
part=research/dec02_m6_math
bash "$part/check_lean.sh" > /tmp/m6-lean-recheck.txt
diff -u "$part/evidence/lean-axioms.txt" /tmp/m6-lean-recheck.txt
python3 "$part/check_thresholds.py" > /tmp/m6-enum-recheck.txt
diff -u "$part/evidence/exhaustive.txt" /tmp/m6-enum-recheck.txt
```

| 报告主张 | 已通过内核的入口 | 覆盖边界 |
|---|---|---|
| 单观察值驱动的语义和阈值个数 | [ThresholdLower](ThresholdLower.lean) 的 `cuts_length`、`read_eq`、`grid_jumps_le`、`ordered_capacity` | 含早停、重复阈值、状态合并、可不连续的可达集。对任意有序测试点，只要求每个阈值的响应单调。 |
| 区间数闭式、时间反解与末拍 | [Capacity](Capacity.lean) 的 `closedForm`、`inverse`、`noSlowdown`、`eightBitExamples`、`zeroState`、`finitePort` | 整数恒等式和界，包括零位状态、零拍、八位算例。阈值字母表上限用实际不同阈值的个数表示。 |
| 可执行最优读出 | [ThresholdUpper](ThresholdUpper.lean) 的 `Machine.latency`、`scan_correct`、`bisect_correct`、`converter_correct`、`attain`、`toReader_correct`、`reader_attain` | 构造的每条路径至多运行 $T$ 次比较，并证明编译为下界同一 Reader 类型后结果相等。 |
| 充要条件和物理 ADC 表 | [OrderedADC](OrderedADC.lean) 的 `exactRanks`、`exactLatency`、`read_physical`、`physicalAttainment` | 任意数据类型、任意可能重复的输出标签。物理比较必须符合该表内部阈值的秩语义；秩没有作为输入送进状态机。 |
| 任意共享编码的必要条件 | [PairCacheLower](PairCacheLower.lean) 的 `pair_lower`、`two_messages` | 有限双坐标题逐点正确，允许稀疏或不连续的消息单元。两个消息的分离从同一输入的两个可能问题推出。 |
| 匹配编码 | [PairCacheUpper](PairCacheUpper.lean) 的 `selected_encode`、`shared_exact` | 源对共享一个 `Fin (g*g)` 缓存。按问题选块后只比较保持样值；阈值和最终物理输出都在 `Fin (2^w)` 内。 |
| 四预算充要式 | [PairFrontier](PairFrontier.lean) 的 `finite_lower`、`exact`、`dyadic` | 在同一 `Feasible` 谓词中既给任意编码的下界又给匹配程序。一般 $D,N$ 的面积界、整除族及偶数持久位的精确前沿各有独立量词。 |
| 四码三消息的小反例 | [FourCodes](FourCodes.lean) 的 `threeMessages`、`notTwoMessages` | 同一有限 `Feasible` 谓词中 3 条消息可行、2 条不可行。可行性证书逐个检查全部输入与两个问题。 |
| 全局标量输出字 | [OutputWord](OutputWord.lean) 的 `nearest_le_left`、`nearest_le_right`、`interval_cost_identity`、`cube_tangent`、`cell_tangent`、`sum_tangent`、`partition_lower`、`midpoint_layout`、`midpoint_attains` | 已证任意有序域上两点最近邻比较、每格误差的三次原函数差、任意有限分区的代数下界和中点构造的等号。实码本的 Voronoi 分区、勒贝格积分等于原函数差、由此对均匀 $z$ 的 MSE 解释为书面桥接。 |

**与原高斯模型的连接。** `physicalAttainment` 对已标定表给出逐输入输出相等。对任意输入分布传递该相等性、从临界点个数套用 Stage 8 的高斯平滑符号变化界、风险主界及其端点匹配均为书面推论。本次未形式化连续风险、噪声/保持误差或 ROM 访存物理时序。有限双题定理的证明独立于这些前提。

**穷举怎样独立检查。** Python 动态规划枚举小机器中各状态的所有阈值切法，列出后继块的所有分派与合并，允许同一状态携带不连续码集。各码所需标签互异时，单点分支总可提前输出。搜索只用二叉深度的粗上界剪枝，外部断言才与已证公式比较。覆盖 15 个 $(s,T)$ 组合，对每个组合从 1 箱一直查到首个不可行的箱数。另穷查构造在 1,682 张表上的 49,044 个整数输入，含不等宽分箱、阈值相等、标签重排、非二次幂。在双题检查中对 $D=2,3,4$ 及每个 $1\le k\le D$，枚举非连续投影矩形的最小覆盖，并把实得的覆盖编译为一份消息和两个迟到问题的读出后逐点验证。这些有限检查没有使用随机采样或技术实验数据。[检查源码](check_thresholds.py)

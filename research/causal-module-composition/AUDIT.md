# 核验、复算与证明索引

[总览](README.md) · [模型](MODEL.md) · [来源与边界](LIMITS.md)

本目录包含证明源码、两类独立核对程序和可比较的输出。依赖已安装的 Lean、mathlib 与 Python，目录中没有可执行二进制或预编译的本包证明。普通复跑不访问网络，不修改本包源码或数据。

## 快速复跑

从本目录运行以下命令。完整复跑已包括两份短程序和两种单独核验模式。

```bash
sha256sum -c SHA256SUMS
python3 -B spotcheck.py
python3 -B crosscheck.py
bash verify.sh --cpu
bash verify.sh --lean
bash verify.sh
```

* `--cpu` 需要 Bash 和 Python 3.12 标准库。全部概率和风险用整数或 `fractions.Fraction`，禁止 `python -O`。`records/exact.json` 中分数以字符串保留，超大整数请用支持任意精度的 JSON 读取器。
* `--lean` 使用 Lean 4.36.0 的 `lean` 与 `leanchecker`，需要已建好所用模块的 mathlib 及其依赖。若工具树在同级的 `m2-tools/`，直接运行即可。其他位置用下面任一种设置。脚本无安装、下载或缓存填充操作。
* 普通模式先匹配清单及其覆盖范围，再将新输出与 [精确结果](records/exact.json) 和 [Lean 日志](records/lean.txt) 按字节比较。请在干净的子目录运行，临时添加的文件也会触发覆盖错误。清单用于发现变化，若需验证来源，应另核对交付者给出的外部散列。

```bash
M2_TOOLS=/absolute/path/to/m2-tools bash verify.sh
PATH="/absolute/path/to/lean/bin:$PATH" MATHLIB_ROOT=/absolute/path/to/mathlib4 bash verify.sh
```

第一种布局下，工具树中应有 `lean-4.36.0-linux/bin/` 与 `mathlib4/`。第二种布局下，脚本读取 mathlib 及其 `.lake/packages/*` 下的 `.lake/build/lib/lean`。若均不存在，直接沿用所给的 `PATH` 和 `LEAN_PATH`。其他平台的 Lean 版本行可能不同。若需查明差异，可用以下命令另存临时输出。`--emit-lean` 仍编译、回放和核对公理，`--emit-cpu` 运行 `check.py` 并打印结果，独立的存档证书核对由正常 `--cpu` 模式调用。这两个模式跳过交付清单和旧输出比较。

```bash
tmp=$(mktemp -d)
bash verify.sh --emit-lean > "$tmp/lean.txt"
bash verify.sh --emit-cpu > "$tmp/exact.json"
diff -u records/lean.txt "$tmp/lean.txt"
diff -u records/exact.json "$tmp/exact.json"
```

若只想复算开头的小例子，并试一次从给定宽度反推最小误差，可运行以下片段。

```bash
python3 -B - <<'PY'
from engine import compile_chain, optimum
from fixtures import gate
from tiers import optimal
for aligned in (True, False):
    tables, _ = compile_chain(gate(aligned), prune=True)
    print([str(optimum(tables, (b,))) for b in (0, 1, 2)])
price, starts, ends, lower = optimal([1, 1, 1, 1], 2)
print(str(price), starts, ends, lower)
PY
```

实际输出如下。`None` 表示硬约束不可行。最后一行给出误差、各组起点、终点和下降一个质量单位后的互斥窗口证书，位置从 0 算起。

```text
['None', '1/4', '0']
['None', '0', '0']
1/4 [0, 2] [1, 3] [0, 1, 2, 3]
```

## 形式化的核验步骤

[verify.py](verify.py) 从 [SeamAll](SeamAll.lean) 递归读取本包依赖，拒绝孤立文件、同名定理和缺少对应 `#print axioms` 的定理。每轮另建空临时目录，按依赖顺序只复制 `.lean` 源文件。对每个模块 `M` 执行

```bash
lean -j2 --trust=0 -DwarningAsError=true -o M.olean M.lean
leanchecker -v M
```

核对每次退出码和回放提示。全部完成后再执行 `leanchecker --fresh -v SeamAll`。外部库使用已有的构建。本包 54 个模块含汇总入口，共 538 个具名 `theorem`，534 项报告 `[propext, Classical.choice, Quot.sound]`，4 项报告 `[propext, Quot.sound]`。没有附加公理、占位证明或 `native_decide`。脚本同时检查这些源码限制、编译输出及逐声明的公理子集。回放使用随 Lean 分发的检查器，不能据此声称有第二种独立内核实现，也未从源码重建整个 mathlib。

实跑平台为 Linux x86_64，Python 3.12.16，Lean 4.36.0 发布版 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。已有 mathlib 源归档顶层目录标成 [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。以下是本次环境的 SHA-256 指纹，供定位工具版本。重放脚本不要求本机二进制逐字节相同。

```text
db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00  lean
2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798  leanchecker
11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5  mathlib4/lake-manifest.json
0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f  mathlib.tar.gz
```

## 按声明复核

所有定理都在命名空间 `Seam`。表中只列关键入口，全部名称可在 `records/lean.txt` 搜索，每个声明的假设以相应文件为准。

| 问题 | 主要声明 | 对照书面步骤 |
|---|---|---|
| 二出口反例及最小性条件 | [single_exit_unique、same_alone_strict_after_join](SeamWitness.lean) | [最小反例](README.md) |
| 实概率投币和非凸边界 | [randomized_separation、blind_curve、carried_region、absent_midpoint](SeamRandom.lean) | [开篇](README.md) 和 [非凸例子](MODEL.md) |
| 物理路径与摘要相容 | [summarize_execute](SeamPath.lean)、[serial_assoc](SeamKernel.lean) | [定理 1](MODEL.md) |
| 从逐行合法世界核到整程序，剪枝和实现 | [exact_program](SeamProgram.lean)、[refines_serial、replace_chain](SeamOrder.lean) | [定理 2](MODEL.md) |
| 允许接口变换的后缀替换判据 | [contextual_iff、cut_exact](SeamContext.lean) | [定理 3](MODEL.md) |
| 归一化列与费用、写入权限、确定性读出限制 | [causal_cells、causal_width、causal_permissions、causal_deterministic](SeamBridge.lean)、[compression_iff](SeamCompression.lean) | [记忆](MEMORY.md) |
| 有限二选一测试，后验与收费下界 | [finite_test_basis](SeamTests.lean)、[contextual_overlap](SeamRegret.lean)、[contextual_jump](SeamJump.lean)、[rare_charge_exact](SeamBarrier.lean) | [记忆](MEMORY.md) |
| 通用误差与固定写入线性规划 | [margin_iff](SeamVariation.lean)、[price_iff](SeamPrice.lean)、[contextual_lp](SeamLinear.lean)、[certified_price](SeamDual.lean) | [误差](MEMORY.md) 和 [证书](BAYES.md) |
| 单标量任务的必要充分性与确定性应答 | [minimax_decoder](SeamMinimax.lean)、[bayes_complete](SeamBayes.lean)、[pure_bayes](SeamSelector.lean) | [定理 5](BAYES.md) |
| 单一入口的流、菜单、联合设计 | [weighted_hall](SeamHall.lean)、[cut_shortage](SeamShortage.lean)、[menus_complete](SeamMenu.lean)、[finite_joint](SeamFactor.lean) | [定理 6 和 7](ROUTING.md) |
| 两项硬费用下随机写入严格改善 | [fork_deterministic_lower](SeamFork.lean)、[menu_split](SeamSplit.lean) | [七条记录](ROUTING.md) |
| 有序等级的定价、最小宽度与多入口反例 | [tier_formula](SeamChain.lean)、[tier_width](SeamGreedy.lean)、[flat_price](SeamUniform.lean)、[prices_complete](SeamProbe.lean)、[prices_incomplete](SeamShared.lean) | [有序费用](CHAIN.md) |
| 晚揭问题、探测与每行输出熵 | [public_lists](SeamLate.lean)、[active_context](SeamActive.lean)、[at_threshold](SeamCapacity.lean)、[entropy_curve](SeamCurve.lean)、[packing_size](SeamPacking.lean) | [晚到的问题](LATE.md) |
| 二元记录下同时改进各入口，有限求解 | [ray_witness](SeamPivot.lean)、[binary_sweep、ramp_sparse](SeamBinary.lean)、[finite_binary](SeamSlopes.lean) | [定理 13 和 14](BINARY.md) |
| 从通用误差到有限探测任务及反向 | [panel_exact](SeamPanel.lean)、[sensors_exact](SeamSensors.lean)、[two_exact](SeamChord.lean)、[knots_control](SeamKnots.lean)、[finite_probes、binary_duality](SeamSensorBasis.lean) | [定理 15](BINARY.md) |
| 非对称测试、精确阈值及共同读出唯一性 | [skew_exact、symmetric_price、weighted_price、skew_unique](SeamSkew.lean) | [一位校准](BINARY.md) |

## 精确计算的分工

[check.py](check.py) 汇总下列结果。整数和分数直接比较，无浮点容差。独立性指不同推导或计算路径。它们共享有限输入、标准库有理数和部分数据结构，没有独立人员或第二套物理数据的含义。

* [engine.py](engine.py) 给出逐行合并、表乘积、支配和可回溯方案。[fixtures.py](fixtures.py) 指定实验。[oracle.py](oracle.py) 独立展开短程序的物理路径。36 个小模型检查 6,912 个完整规则、252 组入口要求，未剪枝共 5,964 张不同表，其中 2,418 张只在部分入口合法。顺序和分治乘积分别 7,880、7,784 次，得到相同的原表集。剪枝后 3,919 次乘积、2,153 张表，所有可行上界保持，留下的回指逐个还原。完整程序枚举限于小规模对照。
* `hard_gate` 独立核对两个模块各 1,024 个规则，另遍历两个均匀出口上的二值费用配对。`active` 比较有无外部相关、一个和两个持久符号。`nonconvex` 用分母 8 的网格，连续投币的结论另有[书面证明](MODEL.md)和 [Lean 声明](SeamRandom.lean)。`size` 复算 96 步可聚合模型及 12 步指数增长模型。
* [pricing.py](pricing.py) 计算签名、允许写入和有理线性规划。[oracle.py](oracle.py) 从支撑和物理扣费重建允许边，直接验证读出、对偶不等式和同值的标量服务任务。992 组二元模型中，150 组服务不可行，842 组得到可行读出与匹配证书，其中 284 组零损。248 组另用单变量解核对，270 组正误差恰等于所测下界。7,936 次预测和 1,760 次收费测试中，按模型分组有 450 组两类均失败，150 组只在预测失败，108 组只在收费失败，284 组全通过。所有 4,096 张四行三列写入许可图都以直接赋值复核，1,153 张可行。
* [binary_price.py](binary_price.py) 在同一批 992 组模型上核对 3,170 组端点、7,152 个实际探测任务。另取 128 组固定种子样例，最多三个入口、四个外部标记、五个码和两项硬费用。23 组不可行，36 组零损，69 组正损。共核对 529 组端点和 4,433 个探测任务。构造的共同读出器中 34 组有非平凡随机行，30 组取到的最强测试秘密混合了两个情形。这里统计的是程序返回的见证，不对这些样本逐一声称唯一性。逐条核对联合出口律和线性规划对偶。探测任务按真实收费、探头噪声及四种布尔报告另算。
* [routing.py](routing.py) 用有理增广路求解，并用全部左侧子集检查割。七条记录四码时比较 35 组候选、715 种确定性分组及 17 个上闭失败菜单。另测 100 个小模型的 428 组候选与 400 个菜单。五条记录的合成上界例子有手算和精确脚本。该组数字没有另列 Lean 实例。
* [tiers.py](tiers.py) 用平移区间构造读出器，与通用线性规划、按真实传感器和布尔报告直接计算的答案交叉检查。小规模穷举 203 个写入器。另测 80 个固定种子的样本、321 个门槛和 1,430 个等权情形。100,003 级大例只做整数贪心、二分及上下界证书复核。
* [late.py](late.py) 核对五环和完全图、30 个有序问题上五组传感风险、20 组离散熵限制和 124 组定重构造。离散熵比较转成整数乘积，连续权重界另由 Lean 证明。等宽可无错和记录数超宽的分界单独回归。

[spotcheck.py](spotcheck.py) 只读取存档证书，不导入其余研究脚本。它直接重建 100,003 级实例的权重，核对 61 个端点与 62 个下界见证。对七条记录的例子，它计算随机读写器的真实输出律，检查所有四标签上界候选的质量缺口，再遍历保留字母编号的 $4^7=16,384$ 个确定性写入器，其中 1,680 个可行。对双入口例子另算两个标量最小损失，并验证共同读出器的两行 TV。对 [二元读出](BINARY.md) 的两个具体输入，程序从写明的概率和隐藏情形重建原始核，遍历全部出口事件、探头和布尔作答规则，用 16 个等权的目标与噪声结果直接计算实际损失。两次额外损失除以噪声差后，分别与共同读出的 $1/7$ 和 $110/2617$ 相等。

## 额外的边界核对

[交叉检查](crosscheck.py) 有两组固定种子复算。它会调用待测程序，再独立求解同一输入。汇总在 [记录](records/exact.json) 的 `crosscheck`。

* `paths` 的 24 个三段模型有三种费用，包含概率为零和 $1/1000003$ 的路径、隐藏入口、共用设计、不同可见投影、带符号的期望损失和部分非法分支。穷举 2,268 个规则作对照，688 张不同表至少有一个非法入口。逐个核对原表、实现回指和覆盖关系，另按两种括号次序和四种入口集核对 192 个上闭区域。
* `geometry` 先在小问题上逐项检查实际账单，枚举全部合法确定性读出，直接求给定隐藏状态下报 1 的联合质量变化。对每个入口逐状态任选正负号，所得带符号和的最大值恰是该入口的 TV。这里没有使用似然排序或门槛集筛选。160 组小模型共得到 700 个不同角点像，15 组无合法解，22 组零误差，123 组正误差。另核对 2,307 个含噪任务，交叉率从 0 增至 $1/2$ 或 $1/7919$。

第二组如何检验连续随机最优值？二元读出器的可行域是区间的积。把它投影到 [二元公式](BINARY.md) 的 $(u,v)$ 平面，像是上述确定性顶点像的凸包，且在非负象限内。任何内点可沿原点方向退到边界，所有入口的 TV 同比例下降或保持零。退化成线段时保留整条线段，退化成点时直接检查该点。因而只要检查每对角点的连线。候选包括两端和区间内全部事件直线的交点。程序先排除不可能改进的候选，再在其余候选上重取所有线的最大值。分段仿射函数在这些点之一取到最小值。这条检验路径只适宜很小的字母表。

还单列一个平坦最优区间样例，全部码合一，无硬费用差。两个入口的联合表分别是 $((3,3),(2,4))/12$ 和 $((8,5),(7,8))/28$。设读出 1 的概率为 $z$。第一个入口的误差是 $|z/2-1/4|+|z/2-1/3|$，在 $[1/2,2/3]$ 达到最小值 $1/12$。第二个入口在 $z=1/2$ 时只有 $1/14$，邻域内仍严格较小。归档的三种计算都给出 $1/12$。如果核对程序只接受一条严格上升线和一条严格下降线同时在交点取到最大值，就会漏掉此类平坦最优区间。

Lean 所验为数学声明，Python 所验为具体实现和样例，二者不通过调用对方给出结论。程序、分支筛选、文献比较与大规模运行数值均非经 Lean 抽取的认证代码。

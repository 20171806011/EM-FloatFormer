# Lean 4 内核验证

从项目根目录执行 `bash lean/check.sh`。所需程序为 Bash、Git、同一工具链的 `lean` 与 `leanchecker`，以及具有已编译依赖的 mathlib 工作树。脚本按工作目录解析环境变量 `MATHLIB_DIR`，检查 mathlib 的 Git 提交和 Lean 的版本、提交，为三个模块生成临时 `.olean`，以 `-DwarningAsError=true` 编译，然后对每个模块执行 `leanchecker -v`。`leanchecker` 使用 Lean 自带的内核，在已导入环境上重新验证该模块的声明。此项目使用现成依赖的编译缓存；没有在空环境中重新检查 mathlib 的全部传递依赖。

本次检查所用版本为 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，平台 `x86_64-unknown-linux-gnu`。mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。Lean 版本同时固定在项目根目录的 `lean-toolchain`。[Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) · [mathlib 固定提交及 Lake 锁文件](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

### 已缓存环境的命令

从项目根目录执行，并把占位路径换成实际安装位置。

```sh
export PATH="/path/to/lean-4.36.0/bin:$PATH"
export MATHLIB_DIR=/path/to/mathlib4
bash lean/check.sh
```

### 从固定版本准备依赖

已有 Git 和 Elan 的新机器可在项目外准备依赖。以下命令从项目根目录执行；当前机器直接使用了上面的本地缓存。新环境需要网络下载工具链、Git 依赖和编译缓存。[mathlib 缓存命令](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Cache/README.md)

```sh
elan toolchain install leanprover/lean4:v4.36.0
deps_root=$(mktemp -d)
git clone --filter=blob:none https://github.com/leanprover-community/mathlib4.git "$deps_root/mathlib4"
export MATHLIB_DIR="$deps_root/mathlib4"
git -C "$MATHLIB_DIR" checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(
  cd "$MATHLIB_DIR"
  lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Topology.Order.IntermediateValue \
    Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity \
    Mathlib.Tactic.Ring Mathlib.Tactic.NormNum
)
# Ensure leanchecker from the same release is on PATH even when Elan only proxies lean.
lean_prefix=$(lean --print-prefix)
export PATH="$lean_prefix/bin:$PATH"
bash lean/check.sh
```

### 定理与模型之间的桥梁

* **固定路径（M1）。** `Clock.lean` 在 mathlib 实数上以 `Fin n` 表示有限步骤，以 `a,b,p` 表示原模型的 `α,γm,λ`。`sqrt_stationary`、`scalar_gap`、`path_gap`、`complementary_time` 与 `clock_strict` 分别证明正根驻值关系、单步与有限和的精确能差、互补松弛的符号、任一坐标偏离时的严格次优性。在候选时钟可行时，这些结论给出唯一最优性。`price_exists_in_bracket` 在给定两端值包住截止时间、且左端各有效功率为正时，证明区间内存在价格根；`price_strict` 证明非空路径的总时长对价格严格递减。零保持功率、无穷端点极限以及如何找到有限括区由正文论证。Lean 中的实数除法含零除的总化定义，因此涉及卡在零功率端点的 `T(0)` 时，正文使用右极限；Lean 的区间定理仅接受正的有效功率。
* **统一时钟（M2）。** `uniform_tie_iff` 对任何可行的统一周期验证能量相等当且仅当每个坐标都等于自适应时钟。`scalar_price_bound`、`trial_price_bound` 验证任意非负价格给出的下界，容许零有效功率。`uniform_savings_bound` 用统一周期的驻值与互补条件证明正文的有限截止加性收益上界。其记号 $Q=\sum_i(b_i+x)=P+nx$。在定理中对比时钟 `t` 可以是任一可行时钟；代入 M1 的最优时钟即得正文的不等式。统一周期的显式选取、同质系数的锐乘性界和异质系数反例见书面证明。
* **九节点见证（M3）。** `Pebbles.lean` 的无擦除切换必须持有前驱，节点 1 例外。从空集到仅保留节点 9。`direct_trace`、`checkpoint_trace` 内核归约两条完整序列，验证步数、峰值和逐边两倍中点占用。`trace_difference` 对任意实权重证明两直方图的差。`nine_energy_identity` 取每步权重 $2\sqrt m$，`clocks_meet_deadline` 对正根给出有理上界，验证两个无约束时钟总时长均严格小于 12。`gap_negative_iff` 对所有自然数证明由给定根式定义的能差为负恰当且仅当 $N\ge9$。对一般 $N$ 的路径族对应与所有最短路径的结构见正文。
* **全图证书（M4）。** `Certificate.lean` 表示任意有限有向时钟行走，允许相同状态重复出现。`TimedWalk.total_add`、`total_scale` 处理逐边和，`potential_bound` 对任意合法行走归纳验证局部边不等式可以相消。`TimedWalk.deadline_bound` 在非负价格 $x$ 下给出全图下界 $h(u)-h(z)-xD$。`edge_price_lift` 从根式权重的局部不等式推出任意正时钟的局部不等式。取 $x=0$、除以证书整数缩放比例，即可将 CPU 在每条边上核实的势函数用于路径剪枝。这些定理是给定局部证书时的通用有效性证明。具体 512 个状态的边生成、整数平方根舍入、Dijkstra、候选枚举与截止交点仍由 Python 检查和书面论证承担。

`#print axioms` 为每个公开定理列印了传递依赖。记录中的每一定理均为 `[propext, Classical.choice, Quot.sound]`，即命题外延、经典选择、商类型相容性。具体的检查记录在 `lean/kernel.log`。本项目的证明使用内核可检查的证明项；具体路径检查用 `decide`。形式化范围不包括物理参数测量或文献优先权。

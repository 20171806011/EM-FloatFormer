# 二期 Lean 证明与内核重放

本目录的 6 个模块与同项目 `erasure/Erasure.lean` 共 7 个模块，经 Lean 4.36.0（提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Linux x86_64）编译，随后分别执行 `leanchecker -v`。34 个公开定理逐一输出公理依赖，见 [kernel.log](kernel.log)。脚本使用临时的全新编译输出，编译警告视为错误。内核在每个模块的已导入环境上重放它的声明。本次使用了预先构建的 mathlib 及依赖缓存。

## 复现

在研究目录根部运行以下命令。若已经安装过固定工具链和 mathlib，可直接使用本地的依赖位置。工具链的 `bin` 必须同时提供 `lean` 与 `leanchecker`。

```sh
export MATHLIB_DIR=/path/to/your/pinned/mathlib4
lean_prefix=$(cd "$MATHLIB_DIR" && lean --print-prefix)
export PATH="$lean_prefix/bin:$PATH"
bash lean/check.sh
```

首次准备依赖时，可使用已有的 Git、Bash 和 Elan。从研究目录根部运行以下命令。当前环境用上面的缓存命令实际重放。新环境的下载步骤需要访问 GitHub 以及 mathlib 的公共缓存服务。[Lean 发布版](https://github.com/leanprover/lean4/releases/tag/v4.36.0) · [mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) · [缓存说明](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Cache/README.md)

```sh
elan toolchain install leanprover/lean4:v4.36.0
deps_root=$(mktemp -d)
git clone --filter=blob:none https://github.com/leanprover-community/mathlib4.git "$deps_root/mathlib4"
export MATHLIB_DIR="$deps_root/mathlib4"
git -C "$MATHLIB_DIR" checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(
  cd "$MATHLIB_DIR"
  lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Algebra.BigOperators.Fin \
    Mathlib.Data.Finset.Card Mathlib.Tactic.FinCases Mathlib.Tactic.FieldSimp \
    Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
)
lean_prefix=$(cd "$MATHLIB_DIR" && lean --print-prefix)
export PATH="$lean_prefix/bin:$PATH"
bash lean/check.sh
```

## 数学覆盖

| 模块 | 公开定理 | 内核验证 | 书面或 CPU 衔接 |
|---|---:|---|---|
| [Recursion](Recursion.lean) | 8 | 含任意外部已驻留标记的清理递归，三子程序可独立选择。前进、逆行、拼接产生合法行走，给出精确逐步开关、两倍中点占用、峰值与净输出。平衡构造宽 \(2^h\)、长 \(3^h\)、额外峰值 \(h+1\)，生成函数为 \(z^{2c+1}(1+2z^2)^h\)。 | 系数读出占用直方图。全图搜索以及不受递归分割限制的比较由 CPU 与正文给出。 |
| [ShortTime](ShortTime.lean) | 9 | 任意非均匀正系数的能差恒等式、短截止能量下界、比例分配见证、相对误差界、候选淘汰、长期保持下界和全截止上界。 | 将有限路径界用于给定可用内存下的全图最优值、递归长度估计及渐近分类，需正文中的图结构论证。 |
| [Critical](Critical.lean) | 4 | 在任意 \(s>0\) 和 \(0\le p\le1\) 上，临界尺度约化表达式 \(g(p,s)\) 的唯一最小点为 \(\min(3s,1)\)。两个分支的比较都给出精确能差因式分解。 | 这里的 \(g\) 来自 \(D=c\sqrt N\) 下的松弛。有限图到 \(g\) 的下界、离散构造和误差控制由渐近章节推导；单凭内核定理不产生离散路径。 |
| [Hazards](Hazards.lean) | 4 | 对时间与累计风险两项上界验证平方间隙恒等式、严格最优性和正根解。两步实例验证联合最优能量 3，以及松开每个约束的两次具体改进。 | 真实器件的危险率、独立误差模型、把概率目标转成风险上限、一般实例的乘子存在性和求解见正文。 |
| [FeeEnvelope](FeeEnvelope.lean) | 4 | 按可行擦除次数 \(k\) 分层，计价 \(B_k+kL\) 的完整胜出区间、涨价时最优计数的单调性、零擦除阈值和无支撑层的算术反例。 | \(B_k\) 是已经优化好的该层基础能量。定理容许并列和缺失的计数层，确定具体 \(B_k\) 仍需路径及时间计算。 |
| [Erasure](../erasure/Erasure.lean) | 2 | 标准库内核直接归约三节点标号行走枚举，检查结局总数、计数表和三条明确程序见证。 | 从有限表到全体可行行走的去回路论证、根式阈值和物理重置计价见 `erasure/README.md`。 |
| [Compiler](Compiler.lean) | 3 | 在任意固定输入下，布尔 XOR 操作保持活跃线为源 DAG 真值、非活跃线为零；此不变量经任意长合法程序保持，单输出终态干净。 | 形式化动作为复制到零目标或同一函数值的逆向清零。Python 从 JSON 解析拓扑、生成时钟计划、计算最小能耗并复查生成的程序。这些实现与 Lean 的表示对应由下文说明。 |

### 非均匀能界

给第 \(i\) 步写 \(w_i=\sqrt{\alpha_i}>0\)，\(b_i=\gamma m_i\ge0\)，\(W=\sum_iw_i\)，\(\bar b=\sum_i b_iw_i/W\)。若 \(T=\sum_i t_i\le D\)，展开平方即得内核验证的恒等式

\[
  E(t)-W^2/D = \sum_i b_i t_i +
  \sum_i (w_i-(W/D)t_i)^2/t_i + (W/D)^2(D-T).
\]

对于 \(t_i=D w_i/W\)，耗时恰为 \(D\)，能耗等于 \(W^2/D+D\bar b\)。于是 \(\frac{E(t^\mathrm{prop})}{V(D)}\le1+D^2\bar b/W^2\)。比较两路径时，若对手的 \(W'^2>W^2+D^2\bar b\)，则对手任意可行时钟都更贵。再取任意 \(r\ge0\) 且 \(\bar b\le r^2\)，令 \(d=DW/(W+Dr)\)，时钟 \(d w_i/W\) 在每个 \(D>0\) 均可行，能耗至多 \(W^2/D+2Wr\)。对单位切换系数、长度 \(L\) 的路径，\(W=L\)。保持项满足 \(b_i\ge r_0^2\) 时，能耗又至少为 \(2r_0W\)。

### 临界尺度松弛

写 \(u=\sqrt s,\ t=\sqrt{s+p}\)，约化表达式为 \(g(p,s)=\frac83(t^3-u^3)+8(1-p)u\)。在 \(3s\le1\) 时，相对 \(p=3s\) 的差恰是 \(\frac83(t-2u)^2(t+u)\)。在 \(3s\ge1\) 时，设 \(v=\sqrt{s+1}\le2u\)，相对 \(p=1\) 的差为
\[
 \frac83(v-t)\left[\frac32(2u-v)(t+v)+(v-t)(t+v/2)\right].
\]
`clipped_unique` 证明候选点属于允许区间且每个不同的可行点的目标值严格更高。

### 两预算最优性证书

若时间价格 \(x\ge0\)、风险价格 \(y\ge0\)、\(c_i=b_i+x+yh_i>0\)，取 \(s_i=\sqrt{\alpha_i/c_i}\)。时间与累计风险均可行，且各自乘子与对应松弛量乘积为零时，程序验证每个不同的可行 \(t\) 都有 \(E(t)>E(s)\)。这覆盖约束重复或某一危险率为零的实例。具体见证的两步 \(\alpha=(1,1)\)，\(b=(0,0)\)，\(h=(0,3)\)，\(D=H=3/2\)。\(x=y=1\) 给出 \(s=(1,1/2)\)，能耗为 3。只保留时间约束时，\((3/4,3/4)\) 能耗 \(8/3\)。只保留风险约束时，\((2,1/2)\) 能耗 \(5/2\)。

### 编译器的语义假设

主输入在一次运行中固定，可以成为每个布尔门求值函数的常量。源真值 `ideal` 是对 DAG 拓扑求值得到的所有派生线的真值，因此 `eval ideal = ideal target`。真值表仅依赖其声明的父节点，形成 `Gate.local_eval` 假设；Python 逐个检查指令的派生父节点已活跃，正是 `Legal.cons` 的前提。布尔计算不改写主输入。该证明适用于任意固定主输入，实例上 Python 另穷举主输入真值表并检查指令时间、内存与能耗。

### 公理与范围

`#print axioms` 的全集只有 `propext`、`Classical.choice`、`Quot.sound`；子集按定理逐项列在日志中。两个三节点归约定理、三个布尔编译定理的依赖均仅为 `propext`。递归生成函数、宽度和长度的依赖为 `propext, Quot.sound`。全图状态探索、浮点或有理数求解器的实现、渐近极限的整条推导，以及硬件能耗和危险率的真实性不在这些内核声明的覆盖内。

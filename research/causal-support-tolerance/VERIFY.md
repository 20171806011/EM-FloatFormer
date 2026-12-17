# 可复核范围

全部输入为公开有限矩阵、混合分布、读序表与预设损失。依赖的数学结果来自[固定版本的 Q 下界](https://github.com/20171806011/EM-FloatFormer/blob/a0642b5a7d0a7b07b8c7408c106662683c511ca3/research/causal-provenance-switch/BARRIER.md)和[16 列见证](https://github.com/20171806011/EM-FloatFormer/blob/a0642b5a7d0a7b07b8c7408c106662683c511ca3/research/causal-provenance-switch/WITNESS.md)。本包不导入那个模块，也不把它说成本次重编或重证。判据和例子是理论构造，不是未见实录的预注册。

## 命令

Python 3.10+，标准库。只核摘要、源码守卫、公理日志和整数重算：

~~~sh
python3 -B verify.py --cpu
~~~

完整离线复核则运行：

~~~sh
M2_TOOLS=/path/to/tools python3 -B verify.py
~~~

`M2_TOOLS` 中需要 `lean-4.36.0-linux/bin`（Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）和已有构建的 `mathlib4`，含依赖包。Mathlib 的 `lake-manifest.json` 摘要 `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5`，[直接导入源文件摘要](records/imports.sha256)。复用预编译依赖，未重新核查整个 Mathlib 的每个二进制。验证器只将项目模块 `Erasure.lean` 复制到临时目录，将该目录、依赖构建路径和 Mathlib 构建路径依次加入 `LEAN_PATH`，单线程执行：

~~~sh
lean -j1 -t0 -DwarningAsError=true -o Erasure.olean Erasure.lean
leanchecker -v Erasure
~~~

[实际公理输出](records/axioms.txt)和[检查器输出](records/checker.txt)逐字节比对。20 个定理仅用标准公理 `propext`、`Classical.choice`、`Quot.sound` 的子集。不使用外部求解器、模型、训练或远端资源。

## [Lean](Erasure.lean) 覆盖

- `honest_same`、`story_count`、`terminal_count`、`terminal_bits`：给出每个擦除集合下的行编码提升 `LocalLift` 后，允许每个标签、每行不同未知集合，构造单射并推出一般终端下界。`LocalLift` 来自缩短码的线性代数：已知外部作用，剩余行位于至多 $q$ 维核的一个陪集，在每个陪集内分别编号。该线性代数步骤和误差转成精确末值仍是书面推导。对不可达地址可另给任一无未知的报告，从而使 Lean 的全地址预算前提不增加物理要求。
- `short_enough`、`exact_mask`、`exact_known`、`report_combination`：早期预算算术、固定掩码上可读任意行组合；非穷举所有控制器。实际行空间选基、跨拍转移与物理时序在正文。
- `single_priority`、`demanded`：按整数单位定价时高权单格不可未知、同名的实值必须一致。实数阈值按向下取整转为整数；允许错误按不低于未知计价的强化是书面结论。
- `required_pair`、`too_few`：用真实 16 列异或表核对关键平面和所有可能的第三生成元。`two_remaining`、`third_direction`、`five_remaining`、`conditional_obstruction`：给定有效秩分叉和单拍容积前提，推出固定序严格超过 25 位，适用于任意配对位穿插。
- `profiles`、`caps`、`receipt_count`、`unweighted`：给定列秩拍表后的全部 20 拍计数与阈值、回放终端算术、等权差距的整数断点。具体秩、混合前缀半数因子、商空间形式、一般下界到物理协议的连接、反馈上界与归因解释仍依赖书面证明。**不是完整端到端形式化。**

## [独立精确 CPU](exact.py)

重算记录详见 [exact.json](records/exact.json)。`tables` 的普通行依次是总拍数、锚点数、配对包位数、$p=0$ 和 $p=1$ 的有效秩、总名字数；`*_shared` 是两侧固定目标计数的半和。`uniform` 每行依次给 $k$ 的两端、$q$、末名位数、固定峰值、共享双序峰值。最后一项结合书面下界和控制器，不是遍历所有可能反馈代码。

1. 对 16 列全部子集算秩，复算 $q(k)$ 和相应支撑；所有含 15 与 48 的五列集共有 364 个，86 个秩为 4，278 个秩为 5。另直接枚举所有 $2^{16}$ 个锚点赋值，两种优先规则下分别核算原始回放的终端计数。
2. 两种高权规则各跑 262,144 个固定切口、2,293,760 条前驱边。已读锚点子集与配对包位数 $j$ 决定有效秩；从所有合法最后一根锚点或最后一个配对包位中取最优先前峰值，再与本切口需求取大。配对包位在该成本中按已见数目对称；未忽略其穿插。这个枚举独立于正文的第 11、14 根双切口阻断，但仍使用书面切口公式。
3. 在另一个三列例 $G=(1,2,3),r=2,m=1$，真实首坐标指定第二或第三列优先。直接从混合源逐世界算后验和逐题受保护坐标翻转。对四个物理地址的 24 个固定顺序、120 个切口，逐份历史枚举全部共同后缀函数，与有效秩公式对照，也查 2,880 个逐位转移。该控制例包含优先地址仍未揭晓的前缀；不是 26 对 24 位差距的来源。

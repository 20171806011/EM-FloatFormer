# 可复核范围

本包独立核查重跑规则新引入的局部命题。最终优化界还依赖[主包](https://github.com/20171806011/EM-FloatFormer/blob/0803d4c8302f711f1c09ac5984c219a1f70cac6d/research/causal-optional-selector/README.md)的分数价格、整数余数与在线构造；其清单摘要见[说明](README.md)。两个验证器相互独立，各自检查自己的清单。要重放两包，请按各自封包和路径分别进入相应目录运行。未使用真实接收机、私有数据或任何训练。

## 重放

Python 3.10+，标准库。仅核文件、公理日志和 CPU 整数复算：

~~~sh
python3 -B verify.py --cpu
~~~

含实际项目模块重编及独立内核重放：

~~~sh
M2_TOOLS=/path/to/tools python3 -B verify.py
~~~

`M2_TOOLS` 中需要 `lean-4.36.0-linux/bin`（Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、配套构建好的 `mathlib4` 及包依赖。Mathlib 的 lake-manifest.json 摘要为 `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5`，另录[直接导入源码摘要](records/imports.sha256)。只在新临时目录编译本项目模块；复用依赖而非重编所有 Mathlib。验收命令：

~~~sh
lean -j1 -t0 -DwarningAsError=true -o Rerun.olean Rerun.lean
leanchecker -v Rerun
~~~

[公理输出](records/axioms.txt)与[检查器回执](records/checker.txt)逐字节比对。18 个定理只用 `propext`、`Classical.choice`、`Quot.sound` 的子集。

## 新的 [Lean](Rerun.lean) 声明

- `same_contract` 至 `skipped_ambiguity`：以 56 倍后验为输入，逐格验证支撑逻辑及不可见潜在读数的两个补全。
- `stable_from_post` 至 `moved_fibre`：由后验表推出两条提取式。若一名内两组测试答案相同，强制原作用相同或强制标记与移位作用相同。声明作用于单行；在三个单位题上逐行使用。
- `hidden_action`、`witness_cap`：两个移位答复一致但原作用不同的布尔例、具体掩码和保守名额算术。
- `two_columns`、`generic_joint`、`shifted_plane`：两列四个和互异、所有 64 个列和的联合排除、平面失配。
- `plane_protection`、`class_zero`、`exclude_zero`：对三个混合结果使用较松价格，重做第 0 类预算和严格排除。

**书面环节**：反事实实验的时序与耦合、两套参照的实际条件化、每一条可达路径上的诚实性、物理单坐标与整数表的对接、矩阵秩转化为纤维尺寸、见证控制器的逐拍实现和主包上下界的跨文档衔接。没有把任意控制器的反事实概率全过程编进 Lean，也没有把这 18 条称作独立形式化的完整全局定理。

## [exact.py](exact.py) 与 [整数输出](records/exact.json)

直接从 BSC 权重计算每边只基于其实收的后验，而非直接使用简化后的支撑公式。覆盖旧矩阵单行全部 64 种、两个候选位置、全部潜在三位串、两边的四种合同选择及题目偏移，共 32,768 项；再验 4,096 组提取式。对 64 个初始列和、两种多数状态和四种移位组合，独立枚举单行作用，按三行独立性检查容量。另核 32,766 条前缀更新边、65,536 个必读锚点串的反例判据和上界、三种反例的整数后验与作用冲突。只核有限组件，不是穷举所有读序与策略。

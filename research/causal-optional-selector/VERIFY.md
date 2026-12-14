# 验证与边界

父实验固定在 [bfe6960](https://github.com/20171806011/EM-FloatFormer/tree/bfe69604a9fea73eb2dd33f515c96d3609ae5485/research/causal-latent-priority)，沿用其物理源、强制全买与不买的端点；[本协议](MODEL.md)另行明确可选追加和固定测量合同下的归因。这里**不把重跑后选择不同测量数时的归因当作同一件事**。全部为有限人工模型，非仪器或大模型实测。独立重放不需父包构建产物。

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
lean -j1 -t0 -DwarningAsError=true -o Optional.olean Optional.lean
leanchecker -v Optional
~~~

[公理输出](records/axioms.txt)与[检查器回执](records/checker.txt)逐字节比对。32 个定理只用 `propext`、`Classical.choice`、`Quot.sound` 的子集。

## 哪些数学进入了 [Lean](Optional.lean)

- `name_budget`、`row_fibre`：在可解码名字上按收据分组、按空余作用的八种取值汇总容量。物理模型到这些纤维的识别仍需正文。
- `fractional_cell` 至 `lower_price`：有序域上的分数名字不等式、有限求和、普通和平面两种价格。并未假设旧矩阵入选后仍均匀填满格。
- `class_zero` 至 `remainder`：局部价格、跨键预算和具体余差。`no_zero` 至 `keep_sixtyfour`：排错触发的数值条件、单名若取等必须覆盖多数、同一矩阵子集不可能同时满足两项固定作用（以给定三元等作用纤维大小为前提），以及购买结果的最小名额。
- `refined_one` 至 `immediate`：不购买组的整数分箱、有符号总取整、额外名额结余的严格项、只看首位及旧校准的价格比较。汇合条件是已给出的质量与箱数不等式，不是 Lean 自动寻找策略。
- `toggle` 至 `before_purchase_machine`：在任意状态类型的固定步读取机中，未读单槽翻转的逐拍不可区分性，以及给定判据时 14 根都必读。把承诺后的行为改为吸收、把固定的独立种子并入机器、把正支撑转成全输入判据是正文的衔接。
- `recover_shift`：在交换群上，平面限制与已测偏移如何确定所需的选择器作用。`prefix_cap`、`occupancy`、`risk_order`：秩表给定后的资源算术、逐拍名额和分数比较。

**不声称端到端形式化。** 全历史后验、优先侧与支持集对应、条件分布、秩及物理作用格、样本筛选与末名拆分、反例路径的物理实现、跨类求和的组织、全部策略的上下界对接与负控仍含书面步骤。

## 整数与有理数复算

[exact.py](exact.py) 与 [输出](records/exact.json)：

1. 对 64 个可能的列和及多数改变的两种情况逐行枚举旧矩阵行，核对作用纤维大小。实算全部 32,766 条前缀更新边；在 1,024 个会买的 14 位前缀上验算可恢复的第 24 列作用；16 位全串有 4,096 个会买，逐根翻转共 65,536 次。复算每类分别给定首位的大小。
2. 穷举噪声串；做 56 次局部价格端点检验、对所有 262,144 种正质量逐一复核排除和唯一可能的并列规模，再对照共同作用纤维大小。另核验 73 种整数箱、相邻行嵌套、末名分配和精确风险比较。
3. 三锚点、一配对位的缩小物理包：令购买同时依赖旧校准和必读值。直接累加 16,384 项正质量、160 份实收数据、5,120 次晚题后验检验。未购买时对两份潜在读数求和消去。缩小包只核公式，不代表真实峰值或大实例最优控制器的穷举。

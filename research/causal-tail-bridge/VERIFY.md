# 复算说明与论证边界

[输入包](https://github.com/20171806011/EM-FloatFormer/tree/57447aa3ccb50856714c1e5eaea0bda37dd72849/research/causal-rank-order)固定于提交 `57447aa3ccb50856714c1e5eaea0bda37dd72849`。本篇只用它的基础价格、公共接口、形状与有限有理数声明，不用几何级差收费。两个目录独立，旧包不改动。外部引用是版本标识，不是脚本的联网依赖。

## 只查本包与整数证书

Python 3.10+，标准库。重算并逐字节比较 CPU 输出，核对源文件、公理日志和检查记录。这条命令不会重编：

~~~sh
python3 -B verify.py --cpu
~~~

## 重编与核检查

~~~sh
RANKED_DIR=/path/to/causal-rank-order M2_TOOLS=/path/to/tools python3 -B verify.py
~~~

可把父包放于同级目录 `causal-rank-order` 以省去 `RANKED_DIR`。父包 SHA256SUMS 摘要锁定为 `01e82ea98bcd4cf7527c9c7be7e519c4e0a1ae46522aefaa8eeaf2398abd3fdc`，脚本逐项校验，包含 `Ranked.lean` 源码摘要 `bb7f99b754894b86d4885081da1aced748572ce724bccde0a8c7f70d92029ff9`。工具目录需含 `lean-4.36.0-linux/bin`（提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）和已构建的 `mathlib4` 及其依赖。核对 Mathlib 的 lake-manifest 与父包的 12 项直接导入源码摘要，复用既有 Mathlib 构建，不重编整套库。

空临时目录中依次执行，检查公理逐字节回执与独立检查器的实际退出：

~~~sh
lean -j1 -t0 -DwarningAsError=true -o Ranked.olean Ranked.lean
leanchecker -v Ranked
lean -j1 -t0 -DwarningAsError=true -o Tails.olean Tails.lean
leanchecker -v Tails
~~~

## 形式化范围

[新增 28 条](Tails.lean)，[公理](records/axioms.txt)只取 `propext`、`Classical.choice`、`Quot.sound` 的子集；[检查器](records/checker.txt)。父层另有 47 条，不能算本轮新增。

- `tail_mono` 至 `missing_factor`：严格超支、前缀平移、有限零风险到每个支持种子的约束、硬上限路由及补行因子。
- `physical_price` 至 `coordinate_floor`：规范化的行条件给定后，不同实际地址下的价格、硬限、跃迁损失及网格逐行证书。`cap_event` 中超支只用活跃向上购买作下界，不把上移概率直接当成实际超支率。
- `price_mean` 至 `transition`：固定入口种子平均、允许零超支的有限有理数二阶不等式、整体的两道下界与折点常数。求和使用给定的展平概率和逐项假设；从入口和物理分支得到这些假设仍在正文。
- `row_dominance` 至 `upper_constants`：任意行转送给两种理想请求、单调支出、插值、向上跳与向下退的代价、给定取整关系后的常数。
- `tiny_support` 至 `swapped`：两名程序的物理分类给定后的支持不等式、门槛与混合算术、交换例数值。原价均费对偶约束也由父包及 CPU 检查。

并未形式化整机模型到所有 `Row` 条件的映射、全部实概率情形、不同策略的公开签耦合、按槽位选形状的全部实现、折线端点和整数网格设计的组合构造、完整最坏阶及全过程组装。它们是正文证明。未把 Lean 当作机表穷举或外部库全栈重验证。

## CPU 的独立检查

[脚本](exact.py)与[记录](records/exact.json)不用父包的 Python：

1. 每台设备从 32 个正概率联合原子独立积分。枚举 4 种入口写法、4 种地址表、16 种导引更新、每个第二拍名的 18 种动作与末名更新（2 个停、16 个买）、4 种解码，所以每台共 \(4·4·16·18^2·4=331776\) 套程序。保持四项记录（风险、均费及两个超支率），核对 88 种相同单行、1670 与 1490 种双行数组、三组支持价格的最小值及混合策略在 8 个容差值上的实算。全实数区间由证明而非采样得到。
2. 对调起始标签后，直接比较抹去入口和前缀的 42 种完整后缀轨迹原子与质量，分别核对每入口二元真值/输出、风险、均费与条件支出分布。
3. 9062 组离散分支（含近零名缺失）直接验证标量不等式。60 组宽度与测试阶数、518 套容差设计，含 72 套使用远跳；逐次检查循环补行次数及 29236 个可能漏选的地址改写。这些是构造与算术复核，不是大宽度机器的全穷举。

本包只对有限模型负责。这些核验记录不是现实服务的授权或收费凭证，也不含硬件实测。

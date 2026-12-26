# EM-FloatFormer 理论 B　复算说明

这份研究只用人工离散概率表。四相位是四个抽象字母。每个候选列只读一次，重复测量指条件表相同、编号不同的副本。所有收益和成本均以纳特计。对数损失的减少不自动提高分类准确率。

## 建议阅读顺序

| 想核对的内容 | 中文稿位置 |
|---|---|
| 只拿到先验、单通道表、条件总相关上限和在线增益 | 第 2 页速查，正文 03 至 05 |
| 固定集合、逐历史和自适应树的区别 | 正文 01 至 02、10、13 |
| 单个稀有历史、成本和联合读取 | 正文 08 至 11 |
| 独立时最坏比与预算的关系 | 正文 12 至 14、附录 E1 至 E9 |
| 先验、容差和通道分离度 | 附录 A1 至 A3、E10 至 E13 |
| 双向与单侧似然比、极弱通道、可容许的依赖误差 | 附录 B、C、D |
| 文献比对、未闭合问题和检验清单 | 附录 F1 至 F3 |

封面带页内链接，PDF 自带书签。数学结论以解析证明为依据，数值复算使用双精度。文稿是独立研究笔记，未经同行评审，未作首创性认证。

## 无需联网的复算

在解压目录使用 Python 3.10 或更新版本。以下命令只依赖 Python 标准库。

```sh
python3 -B verify_emff_b.py
python3 -B verify_emff_b.py --cases 1000 --seed 314159 --json
python3 -B local_certificate.py
python3 -B check_certificate.py
```

- `verify_emff_b.py` 生成所有基础例子和理论参数检查。第一条命令默认抽查 48 张小表，第二条命令按归档时的种子重做 1,000 张。完整输出存为 `emff_b_checks.json`。
- `local_certificate.py` 包含全局比例和局部停读公式，直接运行会输出四字母与稀有标记两组结果。
- `check_certificate.py` 用另一批人工表和完整小树递推交叉比较，输出对应 `certificate_checks.json`，其中包含局部函数的演示结果。
- 两个 JSON 文件是归档快照。不同平台末位浮点数可能稍有差异。脚本仅在输出重定向到文件时才由外壳保存新记录。

## 只用局部量的计算示例

以下代码应放在与三个脚本同一目录。通道索引和输出索引均从 0 开始。`budget` 表示当前剩余次数。

```python
from local_certificate import global_bounds, node_certificate

p = (0.25,) * 4
W = tuple(tuple(0.7 if t == z else 0.1 for z in range(4)) for t in range(4))
tables = (W,) * 5
print(global_bounds(p, tables, k=3, delta=0.0)["affine"])

for cost, r in [(0.08, 2), (0.09, 2), (0.09, 3)]:
    answer = node_certificate(
        p, tables, history=((0, 0), (1, 0)), budget=r,
        costs=(cost,) * 5, delta=0.0, lookahead=r-1)
    print(r, cost, answer["status"], answer["net_lower"], answer["net_upper"])
```

结果依次为盈利约 0.008704615、最优净值为零、盈利约 0.015461369。这个小例故意把前瞻开到剩余深度以复核最优值。`lookahead=0` 只使用当前节点及原始表，`lookahead=1` 额外展开一步，深度越大计算量越高。全局比例函数不需要枚举整棵树。

### 输入与输出的含义

- `global_bounds` 返回的 `affine` 中，每个数对 `(a, b)` 表示贪心信息至少为最优自适应信息的 a 倍，再扣 b 乘以给定的总相关上界。应对各完整下界取大。对数似然比是自然对数。
- `node_certificate` 的 `info_upper` 上界是继续读取的总信息。`net_lower` 与 `net_upper` 夹住允许随时停止的最优净值。已有盈利方案支持继续。净值上界为零支持停止。上下界还分不开时返回“现有证书不足”。
- 若 `delta=0`，按条件独立更新后验。若 `delta>0` 且历史非空，须传入 `gains`，它是由真实联合分布得到的未读列信息增益，可用按列编号索引的字典或数组。可选的 `posterior` 和 `event_probability` 也必须来自真实分布。程序不会用原始乘积表冒充这些条件统计量。
- `known_net` 仅接收另行核实的可行联合策略的净值下界。稀有标记的演示中，同一单列统计量不能区分两个世界，能补充联合下界时才得到继续读取的充分证据。
- `verify_emff_b.joint_scale(k, m, n, B, d, one_sided=False)` 实现 E1。`B` 是似然比上限的自然对数，`d` 是单列输出字母数上限。返回的 `alpha=k/Xi` 是定理中的阶，不能直接当作精确近似比。公式的保守常数和误差见正文。
- 程序按输入为有效概率模型、联合依赖上界确实成立来演算。它无法只凭边缘表认证该联合上界。极小概率、极高似然比和紧邻零的净值需另做高精度或区间复核。

## 归档检查摘要

| 检查 | 数量 |
|---|---:|
| 主抽查的人工模型 | 1,000 |
| 按已读坐标压缩后的历史 | 81,000 |
| 条件历史与剩余预算组合 | 108,000 |
| 路径阈值比较 | 12,000 |
| 附录 C 的阈值参数 | 1,566 |
| 联合维度网格 | 5,184 |
| 网格中核对构造整数尺寸的情形 | 790 |
| 独立含成本抽查的模型 | 120 |
| 净值区间比较 | 12,960 |
| 其中前瞻覆盖完整剩余深度 | 5,880 |
| 全局仿射界比较 | 4,080 |

列数或字母数非常大时，脚本核对可简化的求和、概率比、计数和取整关系。它没有展开那些指数规模的表。所有抽查均为诊断，不能取代证明。

## 可选的排版

`EM-FloatFormer-B.typ` 是完整中文源稿。通常可直接用 `typst compile EM-FloatFormer-B.typ`。另附 `compile.py` 供已安装 Python 版 Typst 的环境选用。归档时使用 Python Typst 0.15.2、Noto Serif CJK SC、Noto Sans CJK SC、Libertinus Serif、New Computer Modern Math 和 DejaVu Sans Mono。字体变化可能导致换行和页码不同。普通复算无需排版工具，归档包内已含 PDF。


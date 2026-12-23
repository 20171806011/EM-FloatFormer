# EM-FloatFormer R304 研究索引

[证明路线与复核要点](FRONTIER.md) · [统一复算入口](repro/frontier.py) · [逐行有理数表](repro/s79/bounds.txt.xz) · [回读与复算记录](records/frontier.txt)

**主猜想得到计算机辅助证明。** 两个库各有 n 个独立均匀位。一次写入容量为 n 位的档案，此后才揭示被毁库、目标位和能否补读。两库和下标都均匀。对无跨查询缓存、双向每条路径至多两读的完整模型，有

```math
\boxed{\Gamma_2=\gamma_*},\qquad
0.06665445259774145192403842<\gamma_*<0.06665445259774145192403843.
```

[增补 79](supplements/79.md) 的配分界覆盖任意块长、任意交叠、首答换址、双侧无上限复用及混合单向依赖。固定图在交点取等，当且仅当它由互不相交的复制对 P 与四位全与块 A 组成。两者共用一个码本能达到渐近值。每个有限 n 仍有严格差距。令 S∗ = −ln(q∗r∗)，有

```math
R_n=\gamma_*+\frac{\ln n}{4S_* n}+O(1/n),\qquad
\frac{1}{4S_*}=0.1217851762796899\ldots .
```

由[两项误差的定量估计](supplements/79.md)，任意渐近最优序列的零读与两读误码率都收敛，极限分别约为 17.66823% 和 6.66545%。

一读最优值约为 0.0667869787696100。原模型中第二读使最坏遗憾降低约 **0.01325261719 个百分点**。这里比较允许分别优化档案的两种预算。有限 n 的逐项精确最优值、余项是否收敛与带噪读取仍未确定。

| 要查的内容 | 仓库入口 |
|---|---|
| 精确定义与原始草案 | [提案技术部分](repro/original/EMF_R304_Codex.md) · [配套检查器](repro/original/r304_check.py) |
| 下界、构造及反例判据 | [独立研究主稿](MANUSCRIPT.md)第 1 至 6 节 · [固定读取次数的严格差距](repro/audit/FIXED_K.md) |
| 全局证明和数值见证 | [主定理](supplements/79.md) · [图结构](supplements/proof79/structure.md) · [熵估计](supplements/proof79/entropy.md) · [合并与尾项](supplements/proof79/bounds.md) · [八份见证及复算程序](repro/s79/) · [核验输出](repro/s79/run.txt) |
| 定量稳定性 | [最少固定位数与真实赋值](supplements/80.md) · [核验](repro/s80/stability.py) |
| 同一档案上换址值多少 | [最坏损失](supplements/81.md) · [全部位置真换址的构造](supplements/82.md) |
| 有限长度与换址收益 | [逐个 n 的下界](supplements/83.md) · [余项常数](supplements/84.md) · [高精度最优时的收益限制](supplements/85.md) |
| 双侧复用与单向依赖 | [复用率的必要下界](supplements/86.md) · [逐索引和平均上限的两条最优曲线](supplements/87.md) · [图](repro/s87/tradeoff.svg) · [全真换址与强连通](supplements/88.md) |
| 三项指标能否同时出现 | [真换址、单向首读与同档案收益](supplements/89.md) · [规定两种比例后的最优复用代价](supplements/90.md) · [构造核验](repro/s89-90/density.py) · [分方向的刚性与可达域](supplements/91.md) · [不对称复用代价](supplements/92.md) |
| 一侧整库放宽的严格反例 | [构造、读法和约束](repro/inequality/one_way.md) · [区间证书](repro/inequality/oneway.py) |
| 有限穷举 | [七位审计](search/seven.md) · [256 个分片](repro/search/seven-full.log) · [枚举内核](repro/search/seven.cpp) |
| 独立复查 | [前缀与三轮报告](repro/s79/chains.py) · [输出](repro/s79/chains.txt) · [两读改写与逐边转移](repro/s79/legality.py) · [输出](repro/s79/legality.txt) · [错误输入与删行对照](repro/negative_controls.py) · [局部情形和全表用法](REPRODUCE.md) |
| 复算入口 | [环境与命令](REPRODUCE.md) · [静态校验](verify_archive.py) · [文件摘要](SHA256SUMS) · [历史存档导览](repro/README.md) |

## 近期进展

- **[增补 92](supplements/92.md)　不对称复用代价。** 分别指定两侧的真换址比例和单向首读比例。复用上限下，两侧总请求密度相等时得到显式公式。不相等时把剩余项归约到每类一个不等长图的配分常数。常数有严格上下界，精确值未定。它们只涉及这个附加约束，原题的渐近值已在第 79 篇确定。

- **[增补 91](supplements/91.md)　两库分别计数的精确条件。** 渐近最优时，给定同一档案，两方向换址收益之差的绝对值期望趋零，即使读法高度不对称。给出四个读法比例和收益的联合可达域，以及每侧需要两个低概率辅助位时的有限余项下界。

- **[增补 89](supplements/89.md) 和 [90](supplements/90.md)　真换址比例、单向首读比例、同档案收益的联合边界。** 强连通且渐近最优时，即使收益趋零，真换址比例也至少为一半，单向首读真换址至少约占全部查询的 44.90%。所有可行三元组都能在距最优值 O(1/n) 内取得。若规定三项指标并限制复用量，逐索引代价有显式公式，平均代价只需在五种端点安排间优化。

- **[增补 88](supplements/88.md)　全真换址和强连通的精确复用代价。** 复用上限 B 趋于无穷且 B/n 趋零时，分别给出两类及交集的整条代价曲线。若只优化遗憾至该类最优值加 o(1/B)，保留同一档案、限制为预选地址带来的可读误码率增量必趋于正数。全真换址时约 1.78452 个百分点，要求强连通时约 1.55576 个百分点。

- **[增补 87](supplements/87.md)　地址复用上限与换址收益的精确渐近权衡。** 上限 B 增长且 B/n 趋零时，给出在同一档案上保留指定换址收益所需的最小额外遗憾首项。逐索引与平均限制对应两条曲线。保留最大收益时两条都为 0.06680217540969…/B。

- **[增补 86](supplements/86.md)　换址收益要求两侧同时出现线性复用。** 若 n(ℛₙ−Rₙ) 有界且换址收益趋向正数，在同一档案值上看两侧最大单向首读复用率、取小后再平均，结果仍有正下界。给出显式系数与主要选择位的数量界。

- **[增补 85](supplements/85.md)　换址收益与 1/n 尺度最优性的冲突。** 距最优值只有 o(1/n) 时，指定一个方向全真换址、双向全真换址、强连通这三类的渐近换址收益分别至多为 4.942733、3.932820、3.428650 个百分点。第 82 篇的两个构造都能达到最优首项，且必有正的 1/n 尺度损失。

- **[增补 84](supplements/84.md)　有限块长余项的两个常数。** 将 n(Rₙ−γ∗)−ln n/(4S∗) 的下极限与上极限夹在 −0.042217833592 与 0.060759895965 之间。允许未知的格距，未假定两个对数之比无理。

- **[增补 83](supplements/83.md)　每一个有限 n 的显式代价。** 把第 79 篇对每个 n 的严格性量化为至少 0.00250231194/n，再用均匀字集相对乘积律的散度得到保留最优对数首项的全长度下界。

- **[增补 82](supplements/82.md)　全部位置真换址、双侧线性复用及强连通构造。** 两种合法构造达到第 81 篇的两条界。每个目标都需要换址才能实现原预测。两侧都有被线性多名用户复用的地址和线性多条单向边。第二种图还强连通。

- **[增补 81](supplements/81.md)　同一档案上预选两地址的最坏损失。** 允许另选档案时，预选两地址已能达到渐近值。固定近优档案再重选解码器时，换址最多可节约约 5.24733 个百分点的可读误码率。原图强连通时最多约 4.57464 个百分点。

- **[增补 80](supplements/80.md)　任意图的定量稳定性与实际赋值。** 将全部预测化为复制对 P 和全与块 A 所需固定的最少位数 D，与配分损失 −ln Ω 相差至多常数倍。若档案达到有限块长展开的有界余项，平均只需固定 O(1) 位，代入真实值后，孤立 P、A 之外也平均只有 O(1) 位。

- **[增补 79](supplements/79.md) 证明一般等号。** 在交点直接核验严格负的局部上界，对多名单向用户的影响给出两端解析估计。两套算术对照 17,782 个局部情形。第 78 篇的配对首项成为全类首项。以下各条按当时的证明范围保留。

- **[增补 78](supplements/78.md) 给出有限块长代价。** 每个有限 n 都有 Rₙ > Γ₂。对任意交叠，n(Rₙ−Γ₂)/ln n 的下极限至少为 0.1186846。配对构造的相应极限为 0.12178517627969…，在满足交点配分界且包含配对的读法类中也是最优值。

- **[增补 77](supplements/77.md) 将通用下界从 0.066510 提高到 0.066584。** 先按轮次和目标位在本轮的秩分摊熵，再在各处选用可见信息，任意块长的未决区间缩小约 51.23%。

- **[增补 76](supplements/76.md) 排除了两种阈值反例前向族的全部合法反向两读。** 给定控制字，每个输出为零或复制不同的普通位，复制的开关至多依赖一个控制位。允许控制位的反向树任意交叠且普通位反向读整库。固定首答后的函数图给出每个控制位乘 0.999982 的配分上界。

- **[增补 75](supplements/75.md) 证明控制换址后复制的一类任意交叠定理。** 给定控制字后每个输出复制普通位，每位当次至多被复制两次，所有可能同源边的并图最大度至多二。控制位的反向两读可任意交叠，普通位反向可读整库，配分至多为每个控制位乘 0.99998。

- **[增补 74](supplements/74.md) 证明两侧都必须有线性多个高复用位。** 对规模最小、再最大化配分的严格反例，每一侧至少被三名输出使用的位数 H 满足 N < 38077 H。H 还可换成文中的反馈集大小。任一侧可以按无环顺序处理全部高复用位时，直接得到交点配分上界，低复用位的反向预测可跨分量。

- **[增补 73](supplements/73.md) 把单侧两次使用的稳定底数从 1.000000079 提高到 1.000007。** 对一个方向每位至多被两个输出使用的图，反向仍可读取整库。按改写实际改变的支撑计数，五个关键问题加入跨输出字比较，进一步给常量和原点取一的门更高的权。

- **[增补 72](supplements/72.md) 将通用下界从 0.066464 提高到 0.066510。** 把另一库的零位分三轮逐步标出，用先前观测计算条件熵。合并第 71 篇加强的同址计数后，任意块长的未决区间缩小约 24.15%。

- **[增补 71](supplements/71.md) 把共享一个外部输入的树状区域归约到十二张表。** 允许任意多位置反复读该输入并真换址，外部只使用一个内部输出。极值反例中这类区域至多四位。独立的三点改写还把第 70 篇的同址与门计数加强为按位置计数。

- **[增补 70](supplements/70.md) 将通用下界从 0.066352 提高到 0.066464。** 用实际的两读路径决定何时生成对库位，调整同址和打平时的提示概率，再用两条互读路径计数不等式。任意块长的未决区间缩小约 37.03%。

- **[增补 69](supplements/69.md) 证明反例中必须有一条互读边的两端都被复用。** 只要每条互读边有一端只被对方读取，就满足交点配分界。可按强连通分量检查。它推广了第 68 篇，允许私有位充当选择位或任意数据位，允许多个私有位共用一名使用者。去掉最后的互读限制会让逐列放宽在四位时越界，原图的 16 种反向读法都未越界。

- **[增补 68](supplements/68.md) 证明一类双侧高复用、真换址并含单向环的图满足交点配分界。** 指定配对可先消去只被搭档读取的主数据，剩余图无互读。未配对的位置可用任意合法两读树。8,277 列已通过整数检查。仍有互读边留在高复用位之间的情形尚未覆盖。

- **[增补 67](supplements/67.md) 将通用下界从 0.066100 提高到 0.066352。** 条件生成时，把一部分只有一名使用者的主数据放在最后，利用精确条件概率，并根据实际输入角色重新分配熵。18,436 个局部情形已通过整数检查，未决区间缩小约 45.45%。这项结果不要求入度上界或地址不重叠。

- **[增补 66](supplements/66.md) 将控制二环排除扩展到一批真换址配对。** 对侧搭档单向使用选择位时，在主数据所在库画控制边。若起点入度至多二、自身为复制或带负文字的与门、或对侧用取反备用数据，满足其一即可选中。两条选中边不能构成二环。相应的熵链权重可同时取 2/3，未选中边取 1/3。

- **[增补 65](supplements/65.md) 将 N < 345s 收紧到 N < 35s。** 这里 s 是使用至少一个单向地址的输出数。保留原门并按物理地址合并重复真值，91,495 项局部不等式通过整数检查。此式取代 [64](supplements/64.md) 的密度界，仍可与 [63](supplements/63.md) 联用。适用于最小规模再最大化配分的反例，未改变 [51](supplements/51.md) 的通用下界。

- **[增补 64](supplements/64.md) 将不含 h 的必要条件从 N < 34117s 收紧到 N < 345s。** 在最小规模再最大化配分的反例中，单向输出占比须大于 1/345。这个结果取代 [28](supplements/28.md) 的第一条数量界，可与 [63](supplements/63.md) 同时用。全局数值范围保持不变。

- **[增补 63](supplements/63.md) 进一步得到 N ≤ 10s+4h。** 三点链不能回到同一端点。两端不同时，87 种端点角色与外部地址组合只留下五种，均要求一端是正向换址门的主数据。这一结果取代 62 的三条合计数界，沿用其链长证明。

- **[增补 62](supplements/62.md) 把反例的规模限制收紧到 N ≤ min{10s+8h, 11s+6h, (23s+11h)/2}。** 在最小规模再最大化配分，s 计使用单向地址的输出，h 计有三名互读邻居的位置。无单向边出入的二度互读链至多保留三个内部位置。此项加强 [28](supplements/28.md) 的结构归约，[51](supplements/51.md) 的通用数值下界保持不变。

## 判据与限制

将每个零读预测移到零，F 由 Y 预测 X，G 由 X 预测 Y。交点参数下，记 E₀、E₂ 为相应总误位数，N 是两库总位数，c²=1+q²+2qr²。主稿说明何时 Ω=∑q^E₀ r^E₂/c^N 的严格越界能通过扰动配对构造给出合法严格改进。**两侧每个预测都必须能由深度至多二的决策树实现。** [79](supplements/79.md) 已证所有合法图都满足 Ω ≤ 1。证明中 17,782 个键描述局部用途和地址关系，尾项覆盖任意数量的单向用户。

- **已经推翻的放宽命题。** 每库 55 位的显式例子满足 Ω>1.0002169118，反向阈值门需要 54 个本质输入。它排除了普遍放宽反向预测的证明路线。没有由它得到合法两读改进。
- **已知任意长度的精确子类。** [两固定地址任意交叠](supplements/02.md)、[全部本质依赖都互读](supplements/27.md)、[一侧每个输入至多被两扇门使用](supplements/41.md)都得到 γ∗。最后一项允许另一侧读取整库。第 79 篇也涵盖有真换址、双侧高复用、单向依赖与[两端均被复用的互读边](supplements/69.md)同时出现的情形。另见[互读比例的必要条件](supplements/56.md)。
- **有限与一般结论分开。** 单侧整库放宽在每库至多七位的完整枚举尚无越界，七位共 507,185,296,824 个输入置换轨道，六个留存者全为 P/A。按等长库逐阶枚举，下一项为每侧八位。启发式搜索的存档与计数都不能代替全块长证明。
- **高复用位的条件。** [42](supplements/42.md)列出单读控制位的两类例外。[52 至 55](supplements/52.md)分情形处理一对和三个地址。[57](supplements/57.md)、[58](supplements/58.md)与 [59](supplements/59.md)分别处理私有负输入及部分换址共享。[60](supplements/60.md)、[61](supplements/61.md)给出双侧控制和条件边缘界。各篇的支撑、分组与剩余图假设仍需逐一检查。

## 版本次序

[主稿](MANUSCRIPT.md)第 7 节的 0.06378242965 是历史下界。下表按通用界的证明进度排列，后行取代前行的数值。早期结构不等式和反例仍各自适用。

| 来源 | Γ₂ 下界 | 来源 | Γ₂ 下界 |
|---|---:|---|---:|
| [1](supplements/01.md) | 0.06403 | [6](supplements/06.md) | 0.06470 |
| [9](supplements/09.md) | 0.06505 | [10](supplements/10.md) | 0.06525 |
| [14](supplements/14.md) | 0.065440 | [21](supplements/21.md) | 0.065700 |
| [30](supplements/30.md) | 0.065850 | [44](supplements/44.md) | 0.065900 |
| [45](supplements/45.md) | 0.065970 | [48](supplements/48.md) 与 [49](supplements/49.md) | 0.066000 |
| [51](supplements/51.md) | 0.066100 | [67](supplements/67.md) | 0.066352 |
| [70](supplements/70.md) | 0.066464 | [72](supplements/72.md) | 0.066510 |
| [77](supplements/77.md) | 0.066584 | [79](supplements/79.md) | **γ∗，与上界相等** |

第 79 篇有[独立的阅读次序](supplements/79.md)。复查历史下界 77 时先读 [72](supplements/72.md) 的三轮标记。复查增补 72 时先读 [70](supplements/70.md) 的联合顺序和 [71](supplements/71.md) 的同址计数。复查增补 70 时先读 [67](supplements/67.md)，再看 [36](supplements/36.md) 的入度限制与 [62](supplements/62.md) 的链比较。复查增补 67 时，结构限制见 [31](supplements/31.md) 至 [34](supplements/34.md)。熵展开和删位计算的推导可依次阅读 [30](supplements/30.md)、[44](supplements/44.md)、[45](supplements/45.md)、[48](supplements/48.md)、[49](supplements/49.md)、[51](supplements/51.md)。第 67 篇附有独立的整数检查器。第 52 至 66 篇的条件结论仍保留。增补 56 的附带端点比较已按[增补 57 第 7 节](supplements/57.md)修正。保留历史索引至 [47](history/through-47.md) 和 [55](history/through-55.md)，以及 [0.066000 恢复点](history/checkpoint-066000.md)。恢复点中的局部试算不承担新下界的证明。

## 档案覆盖范围

- **正文**　[主稿](MANUSCRIPT.md)与下方 92 篇增补保留推导、假设、反例判据与局限。原文中的长源码、分片已拆到对应目录，入口均指向本分支。另收[未编号工作稿](working/README.md)，含环形分段、小分量、共用负输入及第二扇门四项记录和八个程序。这些材料没有改变一般下界。
- **原始材料**　[恢复包清单](records/recovery.tsv)列有原包 207 项和 3 份配套材料。原包 206 项及 3 份配套材料保留原字节，任务书保留技术内容。历史搜索、数表、日志及恢复包独有的研究脚本在 [repro](repro/README.md)。早期失败结果按原有证据等级保留。
- **见证与复算**　[复算指南](REPRODUCE.md)第 12、15、17、22、24 节分别说明第 67、70、72、77、79 篇分片的复算。第 6 节直接还原 44、45、48、51 和 52 的五份大见证，原始 SHA-256 与原记录一致，五份均已通过相应的数值核验。另有 [12 套分片还原记录](records/unpack.txt)、[数值核验器输出](records/witnesses.txt)、[原程序与近期增补的复跑](records/replay.txt)、[工作稿复算](records/working.txt)。
- **未随档提供的内容**　增补 1 的 `chain.json` 未随原包保存，保留[生成、校验和原摘要](supplements/01.md)。未有完整留存的探索性试算不列作可验证证书。原始交接说明、私人信息、历史压缩包外壳和运行缓存不在研究目录内。

## 合法反例搜索与完整记录

[环形分块](search/panel.md) · [跨段共享控制位](search/hub.md) · [每侧三至五个共享位置](search/hubs3.md) · [分支结构和强连通图](search/scc-branch.md) · [首轮搜索索引](repro/search/INDEX.md) · [完整七位枚举](search/seven.md)

## 92 篇增补及其程序

| 编号 | 研究稿 | 程序与数据 |
|---:|---|---|
| 01 | [任意交叠的两读下界提高到 0.06403](supplements/01.md) | [check_chain.py](repro/audit/check_chain.py) · [generate_chain.py](repro/audit/generate_chain.py) |
| 02 | [两个固定地址任意交叠的精确前沿](supplements/02.md) | [binary_local.py](repro/s02/binary_local.py) · [binary_states.py](repro/s02/binary_states.py) · [binary_unpack.py](repro/s02/binary_unpack.py) |
| 03 | [任意变化的循环近邻两读树](supplements/03.md) | [ladder.py](repro/s03/ladder.py) |
| 04 | [任意三正则二分图上的全互读换址树](supplements/04.md) | [reciprocal.py](repro/s04/reciprocal.py) |
| 05 | [任意三入三出的有向换址图](supplements/05.md) | [regular3.py](repro/s05/regular3.py) |
| 06 | [联合生成与翻转证书把任意交叠下界提高到 0.06470](supplements/06.md) | [pair_verify.py](repro/s06/pair_verify.py) · [pair_unpack.py](repro/s06/pair_unpack.py) |
| 07 | [删去互读匹配后的长环定理与严格遗憾差距](supplements/07.md) | [external_cycles.py](repro/s07/external_cycles.py) |
| 08 | [任意方向的复制配对、多叶星与一读前沿](supplements/08.md) | [stars_verify.py](repro/s08/stars_verify.py) · [stars_unpack.py](repro/s08/stars_unpack.py) · [shell_check.py](repro/s08/shell_check.py) |
| 09 | [按槽位先后次序编码的通用下界](supplements/09.md) | [rank_verify.py](repro/s09/rank_verify.py) · 分片 [1](certificates/09-1.md) |
| 10 | [按输入角色分摊熵的通用下界 0.06525](supplements/10.md) | [role_verify.py](repro/s10/role_verify.py) · 分片 [1](certificates/10-1.md) [2](certificates/10-2.md) [3](certificates/10-3.md) |
| 11 | [备用分支任意时的主数据互读比例](supplements/11.md) | [primary.py](repro/s11/primary.py) |
| 12 | [主数据配对与高复用备用位](supplements/12.md) | [pins.py](repro/s12/pins.py) |
| 13 | [单向置换、备用位复用与反向整库放宽](supplements/13.md) | [reverse.py](repro/s13/reverse.py) |
| 14 | [按边缘概率排序的通用下界 0.065440](supplements/14.md) | [priority_verify.py](repro/s14/priority_verify.py) · 分片 [1](certificates/14-1.md) [2](certificates/14-2.md) [3](certificates/14-3.md) [4](certificates/14-4.md) [5](certificates/14-5.md) |
| 15 | [仙人掌图精确前沿与一般反例的六点链归约](supplements/15.md) | [cactus_verify.py](repro/s15-20/cactus_verify.py) · [cactus_unpack.py](repro/s15-20/cactus_unpack.py) |
| 16 | [两个分岔点与任意平行路径的精确前沿](supplements/16.md) | [parallel.py](repro/s15-20/parallel.py) · [parallel_unpack.py](repro/s15-20/parallel_unpack.py) |
| 17 | [分岔点沿任意长路径或环排列时的精确前沿](supplements/17.md) | [bundle.py](repro/s15-20/bundle.py) · [ring.py](repro/s15-20/ring.py) · [bundle_unpack.py](repro/s15-20/bundle_unpack.py) |
| 18 | [按二边割重建的任意分岔图](supplements/18.md) | [pendant.py](repro/s15-20/pendant.py) |
| 19 | [任意三正则图的细分与挂树](supplements/19.md) | [subdivide.py](repro/s15-20/subdivide.py) · [branch.py](repro/s15-20/branch.py) |
| 20 | [三度点允许直接配对的全长证明](supplements/20.md) | [matching.py](repro/s15-20/matching.py) · [matching_unpack.py](repro/s15-20/matching_unpack.py) |
| 21 | [单向读取的熵分摊与互读条件分布，通用下界 0.065700](supplements/21.md) | [joint_verify.py](repro/s21/joint_verify.py) · 分片 [1](certificates/21-1.md) [2](certificates/21-2.md) [3](certificates/21-3.md) [4](certificates/21-4.md) [5](certificates/21-5.md) [6](certificates/21-6.md) |
| 22 | [无四环的混合度数互读图](supplements/22.md) | [mixed_degree.py](repro/s22/mixed_degree.py) |
| 23 | [混合度数全互读图允许任意四环](supplements/23.md) | [mixed_cycles.py](repro/s23/mixed_cycles.py) |
| 24 | [全互读图允许二度点成对相邻](supplements/24.md) | [adjacent.py](repro/s24/adjacent.py) |
| 25 | [连续三个二度点和 Gibbs 条件修正](supplements/25.md) | [three.py](repro/s25/three.py) |
| 26 | [互读图的任意二度链与等号分类](supplements/26.md) | [mixed.py](repro/s26/mixed.py) |
| 27 | [所有互读树的最优前沿与等号分类](supplements/27.md) | [reciprocal.py](repro/s27/reciprocal.py) |
| 28 | [单向输出数和互读路径的必要条件](supplements/28.md) | [directed.py](repro/s28/directed.py) |
| 29 | [七类门的边缘概率与控制二环排除](supplements/29.md) | [controls.py](repro/s29/controls.py) |
| 30 | [任意交叠下界 0.065850 与提前可见的读取](supplements/30.md) | [early_verify.py](repro/s30/early_verify.py) · 分片 [1](certificates/30-1.md) [2](certificates/30-2.md) [3](certificates/30-3.md) [4](certificates/30-4.md) [5](certificates/30-5.md) [6](certificates/30-6.md) [7](certificates/30-7.md) |
| 31 | [极值实例中排除的 75 种读取关系](supplements/31.md) | [edges.py](repro/s31-36/edges.py) |
| 32 | [排除或门并限制异或门入度](supplements/32.md) | [xor.py](repro/s31-36/xor.py) |
| 33 | [两种与门及反向备用主数据的读取限制](supplements/33.md) | [ands.py](repro/s31-36/ands.py) |
| 34 | [反向备用门与唯一使用者的限制](supplements/34.md) | [negative.py](repro/s31-36/negative.py) |
| 35 | [只有一个使用者时的输入限制](supplements/35.md) | [sole.py](repro/s31-36/sole.py) |
| 36 | [入度一的位置与唯一使用者组成匹配](supplements/36.md) | [low_degree.py](repro/s31-36/low_degree.py) |
| 37 | [单侧输入至多复用两次的真换址门](supplements/37.md) | [occurrence.py](repro/s37/occurrence.py) |
| 38 | [单侧允许混用不同支撑大小的门](supplements/38.md) | [mixed_occurrence.py](repro/s38/mixed_occurrence.py) |
| 39 | [整库反向放宽下的两次使用与复制限制](supplements/39.md) | [unilateral.py](repro/s39/unilateral.py) |
| 40 | [整库反向放宽的三输出联合证书](supplements/40.md) | [unilateral_triples.py](repro/s40/unilateral_triples.py) |
| 41 | [单侧每位至多用两次的全长前沿、等号与稳定性](supplements/41.md) | [occurrence.py](repro/s41/occurrence.py) |
| 42 | [单读控制位和其余反向预测全放宽的交叠前沿](supplements/42.md) | [controlled.py](repro/s42/controlled.py) |
| 43 | [负输入只用一次时的局部替换与控制位前沿](supplements/43.md) | [private_input.py](repro/s43/private_input.py) |
| 44 | [任意交叠下界 0.065900 与独立复算程序](supplements/44.md) | [link_generate.py](repro/s44/link_generate.py) · [link_verify.py](repro/s44/link_verify.py) |
| 45 | [择时生成伙伴与任意交叠下界 0.065970](supplements/45.md) | [ready_generate.py](repro/s45/ready_generate.py) · [ready_verify.py](repro/s45/ready_verify.py) |
| 46 | [高复用位各读一对地址时的前沿和冲突损失](supplements/46.md) | [two_marked.py](repro/s46/two_marked.py) |
| 47 | [三地址控制位的严格损失和两两边缘证书](supplements/47.md) | [three_marked.py](repro/s47/three_marked.py) |
| 48 | [任意交叠下界 0.066000 与双位删除证书](supplements/48.md) | [distinct_generate.py](repro/s48-49/distinct_generate.py) · [distinct_verify.py](repro/s48-49/distinct_verify.py) |
| 49 | [0.066000 的整数核验与两次生成记录](supplements/49.md) | [distinct_integer.py](repro/s48-49/distinct_integer.py) |
| 50 | [带负文字的控制位与随机依赖环的严格损失](supplements/50.md) | [control_cycles.py](repro/s50/control_cycles.py) |
| 51 | [任意交叠下界 0.066100 与多位删除证书](supplements/51.md) | [joint_generate.py](repro/s51/joint_generate.py) · [joint_verify.py](repro/s51/joint_verify.py) |
| 52 | [任意剩余换址下的高复用或门和异或门](supplements/52.md) | [bivariate_generate.py](repro/s52-55/bivariate_generate.py) · [bivariate_verify.py](repro/s52-55/bivariate_verify.py) |
| 53 | [同一地址对任意复用与有限例外表](supplements/53.md) | [repeat.py](repro/s52-55/repeat.py) |
| 54 | [重复地址对的五位阈值与随机顺序熵界](supplements/54.md) | [typed_repeat.py](repro/s52-55/typed_repeat.py) |
| 55 | [高复用位共用三个地址的交叠定理](supplements/55.md) | [triple.py](repro/s52-55/triple.py) |
| 56 | [达到配对候选需要超过半数位置参与互读](supplements/56.md) | [return_rate.py](repro/s56/return_rate.py) |
| 57 | [任意重叠反向两读与私有负输入的九次矩界](supplements/57.md) | [private_moment.py](repro/s57/private_moment.py) |
| 58 | [私有负输入的反馈计数与 0.99710 严格收缩](supplements/58.md) | [private_feedback.py](repro/s58/private_feedback.py) |
| 59 | [换址门有一个私有输入及两门共用输入的界](supplements/59.md) | [switch_private.py](repro/s59/switch_private.py) |
| 60 | [双侧控制、条件一读与边缘的十六分之十五对偶界](supplements/60.md) | [two_sided.py](repro/s60/two_sided.py) |
| 61 | [三输出分量的双边缘界与全与块参照](supplements/61.md) | [three_outputs.py](repro/s61/three_outputs.py) |
| 62 | [最小反例中互读链的长度与单向输出数](supplements/62.md) | [ports.py](repro/s62/ports.py) · [search.py](repro/s62/search.py) |
| 63 | [三点互读链的接口定理](supplements/63.md) | [paths.py](repro/s63/paths.py) · [loops.py](repro/s63/loops.py) · [paths.json](repro/s63/paths.json) · [search.py](repro/s63/search.py) |
| 64 | [极值反例中单向输出的密度下界](supplements/64.md) | [verify.py](repro/s64/verify.py) · [charges.json](repro/s64/charges.json) · [fresh.json](repro/s64/fresh.json) · [fit.py](repro/s64/fit.py) · [run.txt](repro/s64/run.txt) |
| 65 | [保留原预测的条件熵分摊与单向密度](supplements/65.md) | [audit.py](repro/s65/audit.py) · [costs.json](repro/s65/costs.json) · [search.py](repro/s65/search.py) · [run.txt](repro/s65/run.txt) |
| 66 | [带换址主数据的控制二环](supplements/66.md) | [verify.py](repro/s66/verify.py) · [cycles.json](repro/s66/cycles.json) · [generate.py](repro/s66/generate.py) · [run.txt](repro/s66/run.txt) |
| 67 | [任意交叠下界 0.066352 与延后生成的条件熵](supplements/67.md) | [压缩分片](repro/s67/) · [verify.py](repro/s67/verify.py) · [master.json](repro/s67/master.json) · [generate.py](repro/s67/generate.py) · [run.txt](repro/s67/run.txt) |
| 68 | [配对的一端只用一次与剩余单向换址](supplements/68.md) | [verify.py](repro/s68/verify.py) · [prices.json](repro/s68/prices.json) · [generate.py](repro/s68/generate.py) · [run.txt](repro/s68/run.txt) |
| 69 | [反例必须有一条互读边的两端都被复用](supplements/69.md) | [verify.py](repro/s69/verify.py) · [prices.json](repro/s69/prices.json) · [generate.py](repro/s69/generate.py) · [run.txt](repro/s69/run.txt) |
| 70 | [自适应顺序、互读路径计数与通用下界 0.066464](supplements/70.md) | [压缩分片](repro/s70/) · [verify.py](repro/s70/verify.py) · [master.json](repro/s70/master.json) · [generate.py](repro/s70/generate.py) · [run.txt](repro/s70/run.txt) |
| 71 | [反复读取同一外部位的树状区域与同址与门计数](supplements/71.md) | [verify.py](repro/s71/verify.py) · [run.txt](repro/s71/run.txt) |
| 72 | [三轮条件熵估计与通用下界 0.066510](supplements/72.md) | [压缩分片](repro/s72/) · [verify.py](repro/s72/verify.py) · [master.json](repro/s72/master.json) · [generate.py](repro/s72/generate.py) · [run.txt](repro/s72/run.txt) |
| 73 | [单侧两次使用的加权稳定界](supplements/73.md) | [verify.py](repro/s73/verify.py) · [weights.json](repro/s73/weights.json) · [refit.py](repro/s73/refit.py) · [run.txt](repro/s73/run.txt) |
| 74 | [双侧高复用位的线性下界和反馈集归约](supplements/74.md) | [verify.py](repro/s74/verify.py) · [run.txt](repro/s74/run.txt) |
| 75 | [控制换址后的复制与任意交叠的反向两读](supplements/75.md) | [verify.py](repro/s75/verify.py) · [run.txt](repro/s75/run.txt) |
| 76 | [门控复制、任意换址和两读后剩下的函数图](supplements/76.md) | [verify.py](repro/s76/verify.py) · [run.txt](repro/s76/run.txt) |
| 77 | [按轮次和目标秩分配熵，通用下界 0.066584](supplements/77.md) | [压缩分片](repro/s77/) · [verify.py](repro/s77/verify.py) · [master.json](repro/s77/master.json) · [generate.py](repro/s77/generate.py) · [run.txt](repro/s77/run.txt) |
| 78 | [有限块长代价与配对构造的精确首项](supplements/78.md) | [常数核验](repro/s78/verify.py) · [记录](repro/s78/run.txt) |
| 79 | [任意交叠的双向自适应两读最优值](supplements/79.md) | [结构](supplements/proof79/structure.md) · [熵](supplements/proof79/entropy.md) · [合并](supplements/proof79/bounds.md) · [程序和见证](repro/s79/) · [运行记录](repro/s79/run.txt) |
| 80 | [任意图的定量稳定性与实际赋值](supplements/80.md) | [stability.py](repro/s80/stability.py) · [记录](repro/s80/run.txt) |
| 81 | [同一档案上预选两地址的最坏损失](supplements/81.md) | [verify.py](repro/s81/verify.py) · [记录](repro/s81/run.txt) |
| 82 | [全部位置真换址、双侧线性复用及强连通构造](supplements/82.md) | [check.py](repro/s82/check.py) · [记录](repro/s82/run.txt) |
| 83 | [每一个有限 n 的显式代价](supplements/83.md) | [finite.py](repro/s83/finite.py) · [记录](repro/s83/run.txt) |
| 84 | [有限块长余项的两个常数](supplements/84.md) | [precision.py](repro/s84/precision.py) · [记录](repro/s84/run.txt) |
| 85 | [换址收益与 1/n 尺度最优性的冲突](supplements/85.md) | [selectors.py](repro/s85/selectors.py) · [记录](repro/s85/run.txt) |
| 86 | [换址收益要求两侧同时出现线性复用](supplements/86.md) | [reuse.py](repro/s86/reuse.py) · [记录](repro/s86/run.txt) |
| 87 | [地址复用上限与换址收益的精确渐近权衡](supplements/87.md) | [cap.py](repro/s87/cap.py) · [记录](repro/s87/run.txt) |
| 88 | [强连通或全真换址时的最优复用代价](supplements/88.md) | [switches.py](repro/s88/switches.py) · [记录](repro/s88/run.txt) |
| 89 | [真换址、单向首读与同档案收益的联合可达域](supplements/89.md) | [density.py](repro/s89-90/density.py) · [记录](repro/s89-90/run.txt) |
| 90 | [规定两种比例时的精确复用代价](supplements/90.md) | [density.py](repro/s89-90/density.py) · [记录](repro/s89-90/run.txt) |
| 91 | [两库的收益与单向首读比例](supplements/91.md) | [directions.py](repro/s91/directions.py) · [记录](repro/s91/run.txt) |
| 92 | [不对称复用代价与不等长图的配分](supplements/92.md) | [imbalance.py](repro/s92/imbalance.py) · [记录](repro/s92/run.txt) |

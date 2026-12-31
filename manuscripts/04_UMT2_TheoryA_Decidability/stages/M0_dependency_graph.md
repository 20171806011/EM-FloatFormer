# M0 · Logical dependency atlas of the four pinned manuscripts

This is a **proof-unit graph**, not a citation graph or a formal proof. An input is available for the local derivation, including setup and auxiliary claims; the lists are conservative, not minimal proof cores. All 218 numbered sections and four front matters are included.

Each row covers every definition, assertion, calculation and subheading in its inclusive physical-line interval, including unnumbered ones. In `M0_dependency_graph.json`, `lines` gives each nonempty line a unique address, digest, local predecessor, explicit §/number mentions and its owning unit. The first slice sees the listed inputs and local definitions; later slices inherit earlier local context. Definition cues are search hints, not a Chinese semantic parser. The proof edges (`dag`) are the curated unit inputs, not the raw mentions, which may point ahead or to a different paper. The explicit labels locate named statements and selected proof continuations. The `scope` arrays give local prefix edges and `anchors` assign each label its statement and earned-result handles. A multi-line display is read with the surrounding proof.

`@J01` means the notation of J01. `J01` is its local output; `!J01` adds completion units in the last column. An announced theorem is not assumed as an input to the sections proving it. Thus J02 uses J01 vocabulary, but the J01 operational assertion is earned through J02 and J55. Unit 00 is the cover/synopsis, a sink. M jumps from theorem 34 to 37. See `M1_{U,E,M,J}_referee.md` for each range.

## Premises and interfaces

- **BASE** — Elementary finite probability, convexity/minimax, linear algebra, effective rational arithmetic, analysis and coding.
- **TEST** — Definition of finite permutation action, fix tests, value; no hardness assumption.
- **S** — External effective gap for TEST (same premise in U and E; monograph §2.1).
- **HALT** — Computability, halting, effective program self-reference where used.
- **QE** — Effective real closed field decision for finite semialgebraic formulas (source route).
- **DGK** — Four-uniform hypergraph promise, only M15 (M:445–457,1986).
- **ZUCK** — Fractional coloring gap, only M52 (M:1285–1301).
- **CHEN** — Conditional entropy-face hypothesis, only M35–36 (M:892–931).
- **A1** — A §§1–2: feasibility, weak coloring, per-position product covers.
- **A6** — A §§3–6: timing definitions, minimax, causal inequality, finite type construction.
- **A8** — A §§8–10: three-group edge and micro-questions, one- and two-site certificates.
- **AUX49** — A §§12–16: four-phase and 49-point packing/cover examples; not lower bounds for average J.
- **ADUAL** — A §§18–19: directed bounds and dual expression, for comparison.
- **ZIP** — Finite archived calculations and receipts; evidence only, not an infinite theorem.
- **BIB** — Prior-work and scope context only, not a blanket premise.

## EMFA_U.typ

| Unit | Lines | Local topic / printed statement | Inputs | Also needed to close |
|---|---:|---|---|---|
| U00 | 1–113 | Cover, abstract, macro definitions, roadmap · 结论 (L91) | U18, U19, U20, U23, U29, U34, U35, !U36, U37, U38, U39, U40, U41, !U24, U30, U31, +U:327 | — |
| U01 | 114–139 | 一个标签要同时应付所有问题串 | BASE | — |
| U02 | 140–157 | 有限置换测试的值 · 外部定理 S (L147) | TEST, S, BASE, @U01 | — |
| U03 | 158–182 | 只需多张对称二元整数表 · 引理 1 (L167) | TEST, BASE, @U02 | U04, U05, U06, U07, U08, U09, U10 |
| U04 | 183–203 | 把检查写成允许重复选词的对称表 | U03 | — |
| U05 | 204–223 | 真作用给出下界，大词族必须留下近满的两列 · 引理 1 下界。 (L207) | U04 | — |
| U06 | 224–245 | 保距只需在均匀边缘的耦合下近似成立 · 引理 2 (L230) | U05 | — |
| U07 | 246–266 | 多数输出位必须由单个输入位决定 | U06 | — |
| U08 | 267–288 | 消除重复坐标、符号和两个副本之间的差异 | U04, U06, U07 | — |
| U09 | 289–314 | 固定点既不能虚报，也不能漏报 | U04, U05, U08 | — |
| U10 | 315–337 | 所有维数都能在看到词族之前算出 | U05, U06, U07, U08, U09 | — |
| U11 | 338–355 | 只用一份循环群和坏对罚分 · 引理 3 (L346) | !U03 | — |
| U12 | 356–377 | 每个问题只询问两个不同端点 · 引理 4 (L360) | U01, U11 | U13, U14, U15, U16, U17 |
| U13 | 378–398 | 平均分裂中，高峰必须对应同一对记录 | U12 | U14 |
| U14 | 399–421 | 坏位置上的高罚必须单独处理 | U12, U13 | — |
| U15 | 422–446 | 用少量固定位置恢复预算 · 中间结果 (L436) | U01, !U13, U14 | — |
| U16 | 447–468 | 附加字母重合的代价由熵亏损支付 · 引理 5 (L454) | BASE, @U12, U01 | — |
| U17 | 469–492 | 任一合格族都不能超过压力给出的指数 | U01, U12, U16, U15 | — |
| U18 | 493–515 | 知道完整矩阵，仍然没有统一下半计算 · 定理 A (L497) | U02, U10, U11, U15, U17, HALT, U18.q | — |
| U19 | 516–532 | 固定预算、二值损失也不能统一逼近 · 定理 B (L519) | U01, U18 | — |
| U20 | 533–548 | 不能从矩阵算出一个保准足够好的块长 · 结论 (L543) | U01, U18, U19, QE, U20.eff, U20.tail | — |
| U21 | 549–568 | 每一对输入恰好一个问题，仍不可计算 · 定理 C (L553) | !U12, !U13, U14, @U18 | U22, U23 |
| U22 | 569–590 | 一个没有目标颜色的矩形必须足够小 | U21 | — |
| U23 | 591–610 | 只在零分的原始见证上增加自由标记 | U05, U10, U11, !U13, U14, U15, U16, U17, U18, U21, U22 | — |
| U24 | 611–631 | 只需两种偏离等权的比例 · 定理 D (L615) | !U03, U04, U05, @U21, @U12 | U25, U26, U27, U28, U29 |
| U25 | 632–651 | 一次项和交叉项的组合 | U05, U06, U24 | — |
| U26 | 652–672 | 为什么较小项不会干扰保距推断 | U07, U25 | — |
| U27 | 673–697 | 任一输入位都必须收到规定的总权重 | U26 | — |
| U28 | 698–717 | 加权交叉项很小，错误的行数也很小 | U08, U09, U25, U27 | — |
| U29 | 718–741 | 先定权重，再放大重复数 | U11, !U21, U22, U23, U25, U26, U27, U28 | — |
| U30 | 742–767 | 一个最优值恰为一半的测试 | U04, U09, U10, @U18, U18.q | — |
| U31 | 768–790 | 哪些计算问题已经分开 | U01, U02, U18, U19, U20, U23, U29, E28, M49, J28, M08, M39, M54 | — |
| U32 | 791–810 | 外部定理、本文推导和计算检查 | U02, U18, U29, BIB, ZIP | — |
| U33 | 811–832 | 从完整矩阵选块，误差能有多大 | U01, E03, E04, E21, E22, U20.eff, @U02 | — |
| U34 | 833–854 | 即使算法能任意读取整张表，也能给出反例 · 定理 H (L839) | U33, HALT | — |
| U35 | 855–876 | 每个足够大的二次幂规模都有反例 · 定理 I (L859) | U33, U34, HALT | — |
| U36 | 877–901 | 第一个好块和整个尾部都超过任何可计算函数 · 定理 J (L885) | U35, HALT, U20.limit | U37 |
| U37 | 902–924 | 有穷、一致和有效的差别 · 定理 J 的有限性。 (L905) | U01, U33, HALT, U20.eff, @U36 | — |
| U38 | 925–945 | 用最大可输出整数夹住最坏块长 · 定理 K (L933) | U33, U34, HALT, U20.tail, @U36 | — |
| U39 | 946–967 | 如果按生成表的程序长度计，偏移仅为常数 · 定理 L (L954) | U33, U34, E28, HALT, U20.eff, @U36, @U38 | — |
| U40 | 968–989 | 一个可靠但不完备的系统会遗漏哪些表 | U39, E28, HALT, U35, !U36, U38, U31 | — |
| U41 | 990–1011 | 长度二先合格，长度三却又失准 | U01, U20.limit, @U36 | — |

## EMFA_E.typ

| Unit | Lines | Local topic / printed statement | Inputs | Also needed to close |
|---|---:|---|---|---|
| E00 | 1–114 | Cover, abstract, macro definitions, roadmap · 定理 E (L93) | E21, E22, E23, E28, E29, E22.full, +E:582, +E:768 | E21, E22, E28 |
| E01 | 115–140 | 一个标签要同时应付所有问题串 | BASE | — |
| E02 | 141–158 | 有限置换测试的值 · 外部定理 S (L148) | TEST, S, BASE, @E01 | — |
| E03 | 159–176 | 把一张表的词族装入同价端点问题 | E01, @E00 | — |
| E04 | 177–195 | 用循环群装下一张任意对称表 | E03 | — |
| E05 | 196–218 | 一个位置装三列原串和若干候选像 | TEST, BASE, @E02 | — |
| E06 | 219–244 | 一个方向的约束如何承载多项检验 | E05, @E03 | — |
| E07 | 245–265 | 大词族必然逐对通过唯一的约束 · 要证的估计 (L251) | E05, E06, E04 | E08, E09, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20 |
| E08 | 266–287 | 一对向量常常近乎互补，就能找出一个有用的比特 · 引理 1 (L274) | BASE, @E05 | — |
| E09 | 288–311 | 在原串相同时迭代压低组内分歧 | E06, E07, E08 | — |
| E10 | 312–331 | 让各组的协方差小，同时保住原串的高熵 | E07, E08, E09 | — |
| E11 | 332–355 | 强制各列换号，排除集中在一个顶点的输出 | E06, E09, E10 | — |
| E12 | 356–378 | 所需的立方体估计可以直接证明 · 引理 2 (L362) | BASE | — |
| E13 | 379–403 | 在每组内均匀抽少量比特来检验 | E10, E11, E12 | — |
| E14 | 404–423 | 输出的绝大多数行接近带符号坐标 | E11, E12, E13 | — |
| E15 | 424–447 | 翻转任一列中超额输入位的一半 | E06, E10, E14 | — |
| E16 | 448–470 | 从最大权重开始消除多余选择 | E14, E15 | — |
| E17 | 471–491 | 对任意方向独立稀疏抽样 | E06, E10, E14, E16 | — |
| E18 | 492–514 | 用互补的矩形恢复双向界 | E06, E16, E17 | — |
| E19 | 515–537 | 正确处理求逆、漏标和虚报 | E05, E06, E16, E17, E18 | — |
| E20 | 538–563 | 全部误差可以在生成矩阵之前算定 | E07, E09, E10, E11, E13, E14, E15, E16, E17, E18, E19 | — |
| E21 | 564–584 | 一张有限有理度量表包含的判定问题 | E01, E02, E03, E04, E20, HALT, !E07 | — |
| E22 | 585–608 | 只给一个循环群上的距离向量也足够 · 推论 1 (L591); 推论 2 (L603) | E01, E03, E04, E21, !E07 | — |
| E23 | 609–629 | 价格随字母表规模趋近常数，哪里仍然困难 · 定理 F (L615) | E03, E04, E20, E21, E22 | — |
| E24 | 630–651 | 一条只支付比例误差的缩放引理 · 引理 3 (L638) | E01, E03, E04, @E22 | E25, E26, E27 |
| E25 | 652–674 | 接近最优时，碰撞率只能接近零或一 · 引理 4 (L659) | BASE | — |
| E26 | 675–700 | 大纤维之间必须在约定比例的位置上相撞 | E24, E25 | — |
| E27 | 701–728 | 一根参考纤维足以比较其他所有原词 | E03, E24, E26 | — |
| E28 | 729–753 | 即便事先指定每段一位，严格小于仍可枚举完全 · 定理 G (L733) | E01, E02, E04, E20, E22, E23, !E24, E25, E26, E27, HALT, !E07 | — |
| E29 | 754–773 | 零阈值、正阈值和随规模缩小的误差 | E01, E28, E29.zero | — |
| E30 | 774–791 | 从四点作用到单方向约束 | E05, E06, !E07 | — |
| E31 | 792–816 | 对同一个四点测试直接核算误差 | E05, E06, !E07, E20, E30, E04 | — |
| E32 | 817–837 | 哪些部分要独立审查 | E02, E21, E22, E23, E28, E29, BIB, ZIP | — |

## EMFA_M.typ

| Unit | Lines | Local topic / printed statement | Inputs | Also needed to close |
|---|---:|---|---|---|
| M00 | 1–115 | Cover, abstract, macro definitions, roadmap | M81, M82, M86, M51 | — |
| M01 | 116–139 | 码率要对每一条词和每一串问题负责 · 基本事实 (L134) | BASE | — |
| M02 | 140–157 | 从策略表到一个有限指数博弈 | M01 | — |
| M03 | 158–180 | 一条有用的等式把分裂换成有限词族 · 引理 1 (L166) | M01, M02 | — |
| M04 | 181–201 | 为什么可以用词族压力计算整串极限 · 引理 2 (L188) | M01, M02, M03 | — |
| M05 | 202–226 | 从下半可计算到有效收敛 · 引理 3 (L208) | M01, M02, M03, M04, !J26, J27, J28, M05.calc | — |
| M06 | 227–250 | 让问题边缘相同，动作面对混合后的后验 · 定理 4 (L238) | M01, M02, M03 | — |
| M07 | 251–274 | 至多需要问题数那么多行 · 定理 5 (L260) | M06 | — |
| M08 | 275–298 | 只检查凹上包络的接触顶点 · 定理 6 (L283) | M01, M02, M06, M07, QE, M05.calc, M08.causal | — |
| M09 | 299–324 | 两个独立行号可以共享怎样的后验 · 定理 7 (L309) | M08 | — |
| M10 | 325–347 | 一个非凹的后验风险也能逐段算准 | M02, M08, M09, M04 | — |
| M11 | 348–369 | 扩大分裂的块长也有固定缺口 | M06, M07, M39 | — |
| M12 | 370–393 | 每个子集只保留两项数据 · 定理 8 (L380) | M01, M06, @M08 | — |
| M13 | 394–414 | 从截短质量到标签下界 · 定理 9 (L404) | M06, M12 | — |
| M14 | 415–438 | 所有子集的下凸包怎样包含超图证书 · 推论 10 (L425) | M12, M13, M05.calc | — |
| M15 | 439–459 | 固定正预算和二值损失已经足够困难 · 定理 11 (L443) | M01, M14, DGK | — |
| M16 | 460–480 | 把一个指定斜率固定在最优点 · 引理 12 (L466) | M01, M02, M04 | — |
| M17 | 481–503 | 用至多相交一点的平移副本恢复无权压力 · 引理 13 (L493) | M03, M04, M16 | — |
| M18 | 504–528 | 补上每行有零的要求，不丢掉压力 · 引理 14 (L516) | M03, M04, M17 | — |
| M19 | 529–553 | 用循环区间逼近，表内不留小数 · 定理 15 (L540) | M01, M02, M04, M18, QE | — |
| M20 | 554–577 | 固定预算、二值损失、传递对称已经通用 · 定理 16 (L558) | M02, M03, M04, M16, M17, M18, M19, QE, M05.calc | — |
| M21 | 578–604 | 剩下一个有限词族的极值问题 · 定理 17 (L588) | M03, M04, M20 | M22, M23, M24, M25 |
| M22 | 605–624 | 用有限次抽样消除后验，再给元组各位置编号 | M20, M21 | — |
| M23 | 625–646 | 保留同一个混合权重，不能逐位任意换表 · 合并引理 (L638) | M21, M22 | — |
| M24 | 647–669 | 用两个分离的阈值管住额外标记 · 引理 18 (L657) | M21, M22, M23 | — |
| M25 | 670–690 | 额外的标记最多能偷带多少信息 · 引理 19 (L674) | M21, M22, M23, M24 | — |
| M26 | 691–714 | 从有序二元打分到任意有限组函数依赖 · 定理 20 (L703) | !M21 | — |
| M27 | 715–740 | 为什么函数依赖已经包含一般熵支撑函数 · 定理 21 (L723) | M26 | M28, M29, M30, M31 |
| M28 | 741–761 | 加一个总容量限制，支撑函数变成一个增长率 · 精确等式 (L754) | M26, M27 | — |
| M29 | 762–781 | 从支撑函数得到整个紧截面 | M27, M28 | — |
| M30 | 782–800 | 平衡一个任意有理目标，保持可量化的差距 | M27, M28 | — |
| M31 | 801–821 | 一条恢复链可以给出带保证的数值近似 | M27, M28, M29, M30 | — |
| M32 | 822–845 | 可以指定任意多种短块作为比较基准 · 定理 22 (L828) | M03, M05, !M21 | M33, M34 |
| M33 | 846–868 | 为什么不同类别不能各自额外携带信息 | !M21, M32 | — |
| M34 | 869–888 | 原字母和标记要分开计费 | M02, M16, M17, M18, M19, M22, M23, M24, M25, M32, M33 | — |
| M35 | 889–910 | 可以证明哪一种收敛没有可计算模 · 定理 23 (L899) | M20, !M21, M25, M26, !M27, M28, M31, M34, CHEN, !M32 | — |
| M36 | 911–933 | 不能把跨表收敛和同表收敛互换 | M05, M28, M30, M31, M34, M35, E21, E22, U18, U20, BIB | — |
| M37 | 934–956 | 用若干条词同时约束一张表 · 定理 24 (L946) | M01, M02, M03, M04 | — |
| M38 | 957–977 | 一组有理权重是否足够，可以一次判定 · 定理 25 (L967) | M02, M37, QE, M05.calc, M38.mix | — |
| M39 | 978–1000 | 一个三点不等式消去任意长的相关性 · 定理 26 (L989) | M02, M37, M05.calc | — |
| M40 | 1001–1022 | 同一张小表的下界与真值 · 精确计算 (L1015) | M12, M13, M14, M39 | — |
| M41 | 1023–1051 | 配对已经失败，整条曲线仍可精确 · 定理 27 (L1031) | M02, M06, M07, M10 | M42 |
| M42 | 1052–1076 | 检验只需看两个端点动作与一个斜率 | M07, M10, M41 | — |
| M43 | 1077–1100 | 从分数染色数出发求整条曲线 · 定理 28 (L1087) | M01, M02, @M37 | M44 |
| M44 | 1101–1117 | 一个临界斜率就足以检查全部斜率 · 定理 28 续。 (L1104) | M37, M43, M05.calc | — |
| M45 | 1118–1135 | 奇圈和 Kneser 图都能通过图判据 | !M43, M44 | — |
| M46 | 1136–1160 | 同一位置可以先共用一个辅助字母 · 定理 29 (L1147) | M01, M02, M03, M37, M04, M38.mix | — |
| M47 | 1161–1183 | 有限块和全斜率都可以检验 · 定理 30 (L1171) | M37, M38, M46, QE, M04, M05.calc, M07, M13 | — |
| M48 | 1184–1211 | 一次邻域扩张足以处理所有图 · 关键不等式 (L1193) | !M43 | — |
| M49 | 1212–1234 | 二值二动作的全域解 · 定理 31 (L1216) | M02, !M43, M44, M46, M48, M05.calc, M08.causal, M45 | — |
| M50 | 1235–1259 | 只知道成对风险也能给出新下界 · 推论 32 (L1241) | M39, M46, M48, M49 | — |
| M51 | 1260–1281 | 二项分布给出直接可算的标签界 · 推论 33 (L1268) | !M43, M45, M49 | — |
| M52 | 1282–1303 | 两个普通动作下，最坏误差的首项常数 · 定理 34 (L1288) | M49, ZUCK | — |
| M53 | 1304–1327 | 三种下界都卡住时，先分解矩阵再做证明 · 定理 37 (L1315) | M06, M10, M37, !M41, M42, M46, M49, @M11, M13 | M54, M55, M56, M57, M58, M59, M60 |
| M54 | 1328–1351 | 可以把同边缘分裂放在后面 · 可重复使用的推论 (L1339) | M02, M04, M06, !M41, M42, M49, M53 | — |
| M55 | 1352–1376 | 局部打分可以任意选，但有一个精确限制 | M37, M46, M53, @M47, M54 | — |
| M56 | 1377–1397 | 八色分组同时适用于相关的块先验 | M06, !M43, M53, M55, M13 | — |
| M57 | 1398–1419 | 一个角色分布不能同时逃过两项检查 | M10, M37, M55, M56 | — |
| M58 | 1420–1444 | 两个峰把角色向量限制在什么位置 · 扰动引理 (L1429) | M10, M53 | — |
| M59 | 1445–1471 | 把所有可能的近优元组放在同一个小盒子里 · 统一控制 (L1455) | M46, M55, M58 | — |
| M60 | 1472–1497 | 任意增大块长仍去不掉的正数 | !M41, M42, M53, M54, M55, M56, M57, M58, M59, M11 | — |
| M61 | 1498–1518 | 可以恢复一个距离曲线的积分 · 推论 38 (L1505) | M20, !M21, M22, M25 | — |
| M62 | 1519–1541 | 通过一个判据后，如何算出可验证的长度 · 有限长界 (L1527) | M02, M08, M39, M49, M09, !M41, M38, M13, M50, !M53, M54 | — |
| M63 | 1542–1565 | 只给一张零一关系表也足够 · 推论 39 (L1551) | M20, !M21, M22, M25, QE | — |
| M64 | 1566–1583 | 不用大规模枚举也能复核的例子 | !M21, M26, M31, M61, M63, !M32 | — |
| M65 | 1584–1605 | 一张对称打分表只需要同边缘联合分布 | M03, !M21 | — |
| M66 | 1606–1629 | 所有非常值元组可以几乎同分 · 定理 40 (L1610) | !M21, M25, M65 | — |
| M67 | 1630–1651 | 把表号写在两条词的辅助字母中 · 定理 41 (L1634) | !M21, M65, !M27, M66 | M68, M69 |
| M68 | 1652–1675 | 第三条词限制辅助字母能额外带走的信息 · 定量结论 (L1665) | M65, M67 | M69 |
| M69 | 1676–1695 | 先压住同一根纤维，再为每个表号找替代词 | M65, M67, M68 | — |
| M70 | 1696–1709 | 有序的角色也只需多一条词 · 推论 42 (L1700) | M65, M66, !M67, !M68, M69 | — |
| M71 | 1710–1731 | 只有两个普通动作时，改变边权已经很关键 · 定理 43 (L1718) | M01, M04, !M21, M39, M65, M66, M05.calc | — |
| M72 | 1732–1749 | 用平移和反射处理任意二元表 · 推论 44 (L1740) | !M21, M65, M71 | — |
| M73 | 1750–1767 | 边权任意接近常数，仍可严格需要整串编码 · 定理 45 (L1756) | M01, M02, !M43, M44, @M71, M45, M08.causal | — |
| M74 | 1768–1789 | 用矩阵的正半定性给可控的下界 | M61, M71, M72, M73 | — |
| M75 | 1790–1808 | 略微允许端点不对称，困难性就覆盖熵区域 · 定理 46 (L1796) | M01, !M21, M65 | M76, M77, M78, M79 |
| M76 | 1809–1828 | 两组标记和两种问题 | M75 | — |
| M77 | 1829–1851 | 附加信息若很多，必然要付出相应的风险 | M65, M66, M75, M76 | — |
| M78 | 1852–1873 | 局部接近峰值时，能找回全词的角色分布 | M23, M75, M76, M24 | M79 |
| M79 | 1874–1892 | 高罚不会在少量例外位置累积 | M01, !M21, M75, M76, M77, M78 | — |
| M80 | 1893–1913 | 只用两普通动作，已经能读出函数依赖增长率 · 推论 47 (L1897) | M20, !M21, M25, M26, !M27, M31, M65, M72, !M75, M76, M77, !M78, M79, M49, M73, M05.calc | — |
| M81 | 1914–1935 | 从等价表达回到矩阵本身 · 定理 48 (L1920) | M02, M05, M19, M20, !M21, M25, M63, M66, M80, U18, U19, E21, E22, E28, M61, M70, !U03, U02 | — |
| M82 | 1936–1962 | 给定一批块长，也不能总判定它们是否已足够好 · 定理 49 (L1943) | M02, M05, !M21, !M32, M33, M34, U02, U10, HALT, !U03 | — |
| M83 | 1963–1979 | 有限作用、直径与闭包系统 | M26, M61, M71, E22, BIB | — |
| M84 | 1980–1997 | 哪些结论依赖外部定理 | M15, M26, M29, M31, M35, M52, BIB | — |
| M85 | 1998–2015 | 哪些方法已有先例 | M06, M39, !M43, M44, M45, M48, M49, M61, BIB, M60 | — |
| M86 | 2016–2035 | 目前能给出怎样的答案 | M05, M08, M20, M25, M31, M34, M36, M49, M52, M60, M70, M74, M80, M81, M82, J28, J50, A1, AUX49, !J51, J20, J17, E29, M40, M47, M51, M62, M15, M11, M14, M50, !M53, +M:222, +M:575, +M:1958 | — |
| M87 | 2036–2058 | 在空目录中检查这份研究 | ZIP, M01, M08, M39, M12, M14 | — |

## EMFA_J.typ

| Unit | Lines | Local topic / printed statement | Inputs | Also needed to close |
|---|---:|---|---|---|
| J00 | 1–94 | Cover, abstract, macro definitions, roadmap | J07, J28, J34, J45, J50, J52, J54, J57 | — |
| J01 | 95–119 | 只改变问题何时可见 · 沿用理论 A 的基本等式 (L110) | A6, J02, J55 | — |
| J02 | 120–144 | 一组下界与可达证书怎样配合 · 证书引理 (L133) | @J01, BASE, ADUAL | — |
| J03 | 145–169 | 只需要原稿的三个有理证书 | J02, A8 | — |
| J04 | 170–201 | 一张固定有限表，误差精确为 $1/(8b)$ · 定理 1 (L186) | J02, J03 | J05, J06, J07 |
| J05 | 202–229 | 对固定真实集合，同时控制所有问题集合 · 引理 2 (L208) | BASE | — |
| J06 | 230–257 | 问题类型报错时，损失仍受控制 · 引理 3 (L239) | J03, J04, J05 | — |
| J07 | 258–290 | 任何有限块都留下八分之一位的总差额 | J01, J02, J04, J05, J06 | — |
| J08 | 291–321 | 两个端点何时决定所有中间阈值 · 定理 4 (L300) | J01, J02, J55, A1 | J09 |
| J09 | 322–345 | 从同标签的两条词到有偏随机游走 | J08, GREEDY | — |
| J10 | 346–373 | 允许任意长的问题相关性仍会漏掉什么 · 定理 5 (L359) | J01, J03 | J11 |
| J11 | 374–399 | 九个输入，三十六个问题，差距超过 0.65 位 · 定理 5 的上界。 (L377); 推论 (L394) | J02, J10, !J08 | — |
| J12 | 400–428 | 单段严格较差，两段和三段都恰好足够 · 定理 6 (L420) | J03, J09, J11, @J04 | J13, J14, J15 |
| J13 | 429–455 | 为什么 B 型在一段内做不到相同代价 | J03, J12 | — |
| J14 | 456–483 | 由一次有限修正得到单段的对偶等号 | J02, J13 | — |
| J15 | 484–512 | 一条边和一个点怎样互相补偿 | J03, J12, J13, J14 | — |
| J16 | 513–539 | 用同标签有序对构造解析函数 | J01, A8, J03 | — |
| J17 | 540–570 | 只解一个三阶有理线性方程组 · 定理 7 (L554) | J16, ADUAL | — |
| J18 | 571–598 | 最坏输入只需考虑独立同分布源 · 定理 8 (L579) | J01, J02 | — |
| J19 | 599–623 | 从大字母后验得到单字母对手 · 引理 9 (L607) | J01, J18 | — |
| J20 | 624–654 | 整串等率可以由同一个产品分布作证 · 定理 10 (L630) | J02, J18, J19 | — |
| J21 | 655–679 | 用任意奇数个组替代三组 · 引理 11 (L663) | J03 | — |
| J22 | 680–705 | 统一阈值、统一块长也没有统一加性误差界 · 定理 12 (L688) | !J04, J05, J06, J07, J21 | — |
| J23 | 706–733 | 两段可达率可以被全长度下界逼近 · 定理 13 (L714) | J01, J21 | J24, J25 |
| J24 | 734–755 | 一种按相同坐标拆分的多项式证明 | J16, J21, J23 | — |
| J25 | 756–781 | 从一次求和得到两条曲线 · 推论 14 (L766) | J02, J23, J24 | — |
| J26 | 782–808 | 固定输入数以后，全部阈值可以一起处理 · 定理 15 (L788) | J01, J55 | J27 |
| J27 | 809–833 | 截断、取整，再合并同样的问题 · 定理 15 的证明续。 (L812); 推论 16 (L826) | J26 | — |
| J28 | 834–860 | 固定输入数时有统一极限，求有效界还差什么 · 定理 17 (L838); 定理 18 (L846) | J01, J22, !J26, J27, J55 | — |
| J29 | 861–889 | 任意长的相同前缀，仍可有不同极限 · 定理 19 (L874) | J03, !J04, J05, J06, J07 | J30 |
| J30 | 890–912 | 一个斜率区间忽略配对，另一个保留配对 | J05, J06, J07, J29 | — |
| J31 | 913–940 | 连相邻阈值的整段曲线也可能相同 · 推论 20，固定一个阈值。 (L916) | !J29, J30 | — |
| J32 | 941–965 | 给出前若干条完整曲线依然不够 · 定理 21 (L945) | J02, !J29, J30 | J33, J34 |
| J33 | 966–990 | 在极限分界点两侧选取一段小区间 | !J29, J30, J31, J32 | — |
| J34 | 991–1016 | 用三个有理扰动保持其余斜率原值 | J32, J33 | — |
| J35 | 1017–1044 | 怎样认证小于双精度分辨率的差别 | J33, J34, ZIP | — |
| J36 | 1045–1070 | 允许多条词共同给出一个问题见证 · 定理 22 (L1054) | !J08, J09 | J37 |
| J37 | 1071–1094 | 不凹的后验最坏风险也可以完全等率 · 定理 22 续证。 (L1074) | !J08, J09, J36 | — |
| J38 | 1095–1124 | 保持固定字母表，把差距放大到常数除以 $N$ · 定理 23 (L1099) | !J29, J30, J31, !J32, J39.bound | J39, J40 |
| J39 | 1125–1150 | 二次界足以区分两个极限 | J38 | — |
| J40 | 1151–1174 | 首次精确的块长可以指定到同一数量级 | J38, J39 | — |
| J41 | 1175–1199 | 完整曲线前缀仍有定量歧义 · 定理 24 (L1179) | J03, J05, J06, J09, !J12, J13, J14, J15 | J42, J43, J44, J45 |
| J42 | 1200–1223 | 让两个公共分量只在一小段斜率上交换顺序 | !J32, J34, J41 | — |
| J43 | 1224–1249 | 为什么需要一个真正能配对的 H | J09, J13, J14, J15, J41, J42 | J44 |
| J44 | 1250–1266 | 配对证书如何穿过斜率 1 | J05, J06, J14, J15, J42, J43 | — |
| J45 | 1267–1291 | 一处支撑线切换就够 | J42, !J43, J44 | — |
| J46 | 1292–1321 | 固定阈值反例如何独立复算 | J13, !J41, J42, !J43, J44, J45, J31, J35, ZIP | — |
| J47 | 1322–1345 | 即使每步都能任选下一条完整曲线 · 定理 25 (L1326) | J13, J14, J15, !J41, J42, !J43, J44 | J48, J49 |
| J48 | 1346–1372 | 把公共输入的最坏类型放到公式里 | !J32, J34, J42, !J43, J44, J47 | — |
| J49 | 1373–1394 | 参照表在同一个斜率相切 | J47, J48 | — |
| J50 | 1395–1416 | 一次返回整条曲线也不能保证有限停机并答对 · 推论 26 (L1399) | !J47, J48, J49 | — |
| J51 | 1417–1439 | 让临界点和阈值都能用分数写出 · 定理 27 (L1421) | J03, !J04, J05, J06, J07, !J29, J30, !J47, J48, J50 | J52 |
| J52 | 1440–1458 | 对任意前缀长度直接写出一对表 | J22, J34, J51 | — |
| J53 | 1459–1480 | 常数分块差额可以伴随对数级标签差额 · 定理 28 (L1465) | J03, !J04, J05, J06, J07 | J54 |
| J54 | 1481–1502 | 为什么多出来的位数不能压到常数 | J06, J09, J53 | — |
| J55 | 1503–1521 | 大字母率失真值与操作量之间的桥梁 | @J01, J02, A6, GREEDY | — |
| J56 | 1522–1542 | 哪些工具有先例，哪些量词需要单独证明 | BIB, J09, J37, J05, J17 | — |
| J57 | 1543–1566 | 已证明的范围与还缺少的步骤 | J01, J07, J15, J20, J22, J28, J34, J37, J40, J45, J50, J52, J54, A1, AUX49, J17, !J23, !J51 | — |
| J58 | 1567–1586 | 如何核对数表，如何读程序结果 | ZIP | — |

## Named subclaims and distinct proof scopes

The heads below refine the conservative unit rows. A slice lists its own inputs. A narrow handle does not import every other assertion made in that same section. The JSON `variants` of each line locate these handles and any separate applications.

| Result | Lines | Inputs | Scope |
|---|---|---|---|
| U14.phi | U:383-416 | !U13 | The Phi bound announced in U13 is paid for in U14. |
| U18.q | U:502-506 | @U18 !U03 U11 !U12 | The numerical two-sided estimate; S is needed only from L508. |
| U20.limit | U:536-540 | @U20 U01 | Vertex representation and the two block inequalities; not effectivity. |
| U20.eff | U:536-540 | U20.limit QE | Add the effective finite-block calculation in the source. |
| U20.tail | U:546-546 | U20.eff | The conditional tail algorithm, independent of the impossibility at L543. |
| U33.gap | U:824-828 | U33 | The E-based gap after scale selection, before any diagonal argument. |
| E04.group | E:190-191 | E04 | Combining cyclic placement and the ball estimate. |
| E19.estimate | E:529-531 | E19 | Value recovered for the common action. |
| E22.full | E:591-591 | E22 E28 | If all of Theorem E is meant, its fixed-cut part also needs E28. |
| E29.zero | E:757-762 | @E29 E01 | The zero-rate criterion without invoking fixed-cut hardness. |
| M79.phi | M:1855-1884 | !M78 | The analogous higher-arity Phi bound requires M79. |
| M05.calc | M:215-219 | @M05 M01 M02 M03 M04 | Computable finite games, zero budget, upper names and tail equivalence. |
| M08.causal | M:294-294 | @M08 M02 | The timing result, not the zero-deficit hypothesis or its decision. |
| M31.squeeze | M:810-819 | M31 | Numerical squeeze via chain penalties. |
| M33.short | M:861-864 | M33 | Short blocks trigger a penalty by a missing category. |
| M38.mix | M:973-973 | @M38 M37 | Mixture rule, not its decision by elimination. |
| M55.dual | M:1359-1363 | M55 | Finite-dimensional dual for the block certificate. |
| M65.entropy | M:1598-1603 | M65 | Entropy payment for the coupling in the fixed-budget transformation. |
| GREEDY | J:340-340 | BASE | Also A:236. Greedy coverage leaves at most N exp(−kp) after k steps at fraction p. |
| J09.slope | J:342-342 | J09 | Slope-one sublevel-set corollary. |
| J11.upper | J:377-379 | J01 J02 J10 | Only the upper half of Theorem 5, not its later example. |
| J11.pair | J:381-394 | J02 J10 !J08 | Paired-task example and unbounded-gap corollary using Theorem 4 (!J08). |
| J18.pen | J:596-596 | J18 | Penalized analogue. |
| J31.range | J:930-930 | J31 | Closure and minimax error on the restricted family. |
| J32.factor | J:961-961 | J02 @J32 | Common-component product identity, not the full indistinguishability result. |
| J44.rate | J:1232-1265 | !J43 | Two-sided formula for the pair, needed in J45. |
| J39.bound | J:1128-1134 | @J38 BASE | Elementary bounds used already at J:1119. |

## Applications split from the local proofs

A `+` node imports the earned result of the containing unit and the extra inputs here. None is used in the local proof it comments on. In particular `+U:327` needs S; `U10` itself does not. Pure setup uses (e.g. `@U02` for the test language) do not import the negative theorem.

| Sink | Extra inputs | Application |
|---|---|---|
| +U:327 | U02 HALT !U03 | Uniform pressure inapproximability, after Lemma 1 (!U03) and U10's error bound. |
| +U:332 | U02 HALT M70 E22 | Comparison to the single ternary table and to metric hardness. |
| +U:513 | U23 E21 M49 | Unique endpoints, equal prices at endpoints, and a common price. |
| +U:737 | E22 M49 M73 | Comparison of the equal-endpoint subclasses. |
| +U:1009 | U35 ZIP | Review pointer to the diagonal argument and finite checks. |
| +E:582 | U20.eff | Implication for information-block convergence, not the construction of the metric. |
| +E:768 | U20.eff | The same distinction in the shrinking-bandwidth argument. |
| +M:222 | U18 | Nonexistence is not an input to the convergence equivalence. |
| +M:575 | U18 | Applying impossibility to the equivalent algorithms. |
| +M:954 | M11 | Two-role example versus the common-marginal split. |
| +M:998 | M11 | Example illustrating ultrametric elimination; M11 needs M39, not conversely. |
| +M:1301 | M15 | Comparison with the other hard promise, not an input to the fractional coloring argument. |
| +M:1493 | U18 | All-algorithms corollary distinct from the failure of the three methods. |
| +M:1627 | E22 | Hardness comparison with the metric case. |
| +M:1909 | E28 | External hardness versus additive and separating controls. |
| +M:1958 | M81 E28 HALT | Separate impossibility of an effective complete lower scheme and of finitely many certificate omissions. |
| +M:1967 | U02 E02 M81 M82 | Provenance of the effective source; M35 is expressly excluded. |
| +M:1970 | M74 E28 | Other notions of distance and the metric inputs. |
| +J:938 | J28 | Qualitative convergence is compatible with finite-prefix ambiguity. |
| +J:1415 | J28 | Scope of the adaptive-query corollary versus uniform convergence. |
| +J:287 | J54 | Later two-sided operational bounds, not a premise in the information calculation. |

## Explicit reference concordance

The JSON `references` lists expand 1,090 matched citation expressions to 1,729 targets, including ranges, lists and dotted external theorem numbers. Namespaces are disambiguated by hand (e.g. M:1958 cites E28). Each target has a parallel role: in scope, setup, separate application, front matter, test description or the specified contextual reading. In-scope is not a claim of necessity. The A references are grouped into interfaces above. References in prose without a matched § or formal label are not machine parsed. Their dependencies are mapped at proof-unit level.

The following contextual links may point outside the proof ancestry without creating a missing premise:

- `U:201` — parameters chosen later in the proof of U03.
- `E:242` — parameter chosen later in the proof of the score estimate.
- `E:812` — supplier test scope.
- `M:296` — announced example.
- `M:779` — preview of subsequent balancing.
- `M:937` — second method distinguished from the first.
- `M:1089` — forthcoming stronger criterion.
- `M:1132` — forthcoming exact result.
- `M:1158` — preview of graph application.
- `M:1181` — preview of the counterexample to completeness.
- `M:1246` — comparison with the integral criterion, not needed by the pair test.
- `M:1580` — non-implication, not an appeal to the conditional entropy hypothesis.
- `M:1587` — section range of the construction.
- `M:1793` — contrast with the earlier combinatorial route.
- `M:1911` — excluded reversal of an implication.
- `M:1967` — exclusion of the entropy hypothesis.
- `J:1333` — forthcoming application of this example.

## Orientation checks

- S enters U18 and E21 through U02 and E02 (and the separate application +U:327); U10 and E20 are quantitative transfers for the formal test and do not require S.
- M81 imports hardness. M82 additionally uses the multi-table estimate. The conditional entropy-face theorem M35 is on neither path.
- No J unit assumes S. A finite-prefix ambiguity is not a full-table impossibility proof.
- The monograph uses §1 + BCV II → S → H; §§3–5 → P → F; F with S or H → §7. §§8–9 are independent of S; §10 uses S, §§3–6, §8; §11 uses §§1,8,9; §12 uses S, §§1,5 and the strict upper test of §7. For §§13–21, including which results dispense with S altogether, see Appendix C.1.

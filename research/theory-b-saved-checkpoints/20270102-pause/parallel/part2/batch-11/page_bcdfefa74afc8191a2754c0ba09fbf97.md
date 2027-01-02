# B3581｜联合边界的公开文献核对与未闭合量词

以下区分所用的标准散度不等式、实际表约束及不同的极值目标。文献核查只覆盖所列相关结果。
# 10040　对照与新颖性限度
[van Erven、Harremoës，Rényi Divergence and Kullback-Leibler Divergence，定理 30](https://arxiv.org/pdf/1206.2459) 给 Rényi 散度的加权两项 KL 变分公式。[(7478)](https://chatgpt.com/space/page_b780f584215881919f85d8cfc9dd0838) 用的倾斜行及其余项属于这条经典公式。这里将同一真实读取记录固定，再对未读坐标作条件分解，从而左端同时出现实际总相关和相对于根和加费用的信息亏损。
[Sason、Verdú，f-Divergence Inequalities，第三节](https://arxiv.org/pdf/1508.00335) 讨论生成函数控制与最佳常数。[(7481)](https://chatgpt.com/space/page_83bdca4e54908191b5d0bb4e188bf516) 属于这种方法。[Harremoës、Vajda，Joint Range of f-divergences](https://arxiv.org/abs/1001.4432) 把一对 f 散度的联合范围归结为二点范围的凸包。这里要同一个先验、所有行的同一帽、首读事件给出的漏读概率和正确单列边缘同时成立。[(7501)–(7502)](https://chatgpt.com/space/page_ace683039c348191b52f230412c0e984) 和 [(7506)](https://chatgpt.com/space/page_e924442c77a08191960c4fb093e16c58) 分别给这些限制下的下界与可逐表复算的上界。单独求两个散度的联合范围不能省掉实际表恢复。
[Chen 等，Sequential Information Maximization](https://proceedings.mlr.press/v40/Chen15b.html) 从可分条件出发研究信息贪心。[Fujii、Sakaue](https://arxiv.org/abs/1904.10748) 研究自适应次模比与近似保证。[(7466)](https://chatgpt.com/space/page_72e3912a4c5881919b01e56d15d7c960) 和 [(7494)](https://chatgpt.com/space/page_16a508429d1c8191bd5b13e2d9ddfd2f) 的问题固定两读及最坏并列，判断所有正根尺度的原始列数比可否精确达到，以及不可能时的正比例改进。以上公开结果没有在本次核查中直接提供这些指定输入的等价式。这不足以确立优先权。
# 10041　仍应单列的验收项
- 无帽的 [(7486)](https://chatgpt.com/space/page_d76fc0efa54c8191a46a5f5d45da9f85) 允许把规则限制为真实最优兼贪心，所给例子的 G/O 为一。它给两笔归一费用的联合边界。一般最差 G/O 还需同时优化两个规则。
- 有限帽的 [(7509)](https://chatgpt.com/space/page_3d06efa248908191b500b62b7eacb110) 允许任一两读规则。给定必须最优或每步必须贪心时，(7506) 的稀有分支一般不合格。三读起漏读事件也可能由多列共同决定，不再能直接套用 (7498) 的首列行比。
- [四读及以下的可数恢复](https://chatgpt.com/space/page_006ccd5bdc3c8191b0deeb47d9a2df48) 与 [任意读数的闭包](https://chatgpt.com/space/page_7211d1f2fbec8191ad440c6086e9715a) 之间仍有精确取到的问题。五读及以上需保留由多个已见标签共同决定的动作，不能只以单个动作的平均频率替代。

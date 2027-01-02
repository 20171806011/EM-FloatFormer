# B3281｜自适应贪心、分布稳健、信息投影与算术取等的公开资料对照

本批的公开资料核对，按数学对象区分。只检索公开数学问题和论文，未提交私人稿件。以下是查到的相关工作与本批结果的边界，不是查全结论。
# 9446　贪心、信息上端与相关结构
- Golovin 与 Krause 的 [Adaptive Submodularity](https://arxiv.org/abs/1003.3967) 定义逐观测历史的性质。Chen、Hassani、Karbasi 与 Krause 的 [Sequential Information Maximization](https://proceedings.mlr.press/v40/Chen15b.pdf) 第 1–2 页已讨论条件独立下固定集合互信息次模，并明确指出互信息准则可违反自适应次模性。他们给特定噪声模型的策略分析。两种性质的区分及逐步贪心本身已有文献。
- de Oliveira、Ishii 与 Lin 的 [Robust Aggregation of Correlated Information](https://arxiv.org/html/2106.00088v3) 研究已知各信息源边缘而相关关系不明的稳健决策，含与 Blackwell 序有关的结果。其摘要和问题设置研究同一策略的最坏收益保障。[(6703)](https://chatgpt.com/space/page_8a503c466dbc8191b8aaf2306fc32545)、[(6770)](https://chatgpt.com/space/page_fd54297a13e881918bc25c37fb307add) 的量词要求每张表上的比较树和真实贪心都在该表上确定，再跨表求值，并限制条件总相关。
- Nakiboğlu 的 [The Augustin Capacity and Center](https://arxiv.org/abs/1803.07937) 研究 Augustin 均值、中心、容量与变分表示。[(6573)](https://chatgpt.com/space/page_36f1515ed65c8191b6063a09a189f9c8) 使用该已有信息量。此处须额外处理逐列边缘的共同价格、随机自适应规则与固定组预选的不同约束。
# 9447　局部极值、投影及有限取等
- He 与 Lam 的 [Higher-Order Expansion and Bartlett Correctability](https://arxiv.org/pdf/2108.05908) 研究分布稳健优化中高阶展开与覆盖误差。KL 球附近出现方差和根号尺度有成熟背景。[本批一阶定理](https://chatgpt.com/space/page_bfee5e6087e88191b37ee07b83a54b68) 还要求所有根行完全固定、标签数无固定上界，以及逐步决策的并列约束。
- Matúš 与 Csiszár 的[投影研究摘要](https://www.sci.unich.it/convegni/2002/infgeo/abs/matus.html) 讨论信息投影、反向投影及线性、指数族。[(6741)](https://chatgpt.com/space/page_8679066becb08191a3611bc52ca3968b) 用相对熵链式把两读树未选的指标化成加法密度族，[(6745)–(6747)](https://chatgpt.com/space/page_b173926abb648191b4440d2c1a9b661f) 还须构造两棵树的共同极端表。
- Gelfond–Schneider 定理核到 [Niven 第十章定理 10.1](https://www.cambridge.org/core/books/abs/irrational-numbers/gelfondschneider-theorem/BEB195D155B5E21FC90467893CFBEE6E)。[有理三列例](https://chatgpt.com/space/page_d078835878c48191b40c50ed4623fc0b) 与 [任意大于一的行比帽](https://chatgpt.com/space/page_041e59a301708191b79aeb00b772acf4) 利用这一已知定理判定显式方程的根。有限矩阵能够强迫共同概率有理的论证本身是线性消元；这里还需从价值最优和费用最优同时导出矩阵的两种固定边缘。
检索中一条题为 Certifying the Information Value of Adaptive Tool… 的 OpenReview 线索只返回验证页面，未据其内容作判断。所查公开文本未核实到相同量词下的 (6770)、(6819) 或 (6842) 结论。独立证明、内部复核、外部审查与新颖性判断互不代替，本批没有完成独立审查。

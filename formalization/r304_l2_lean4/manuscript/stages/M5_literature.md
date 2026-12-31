# 文献位置与比较口径

下面仅说明问题之间的关系，非优先权声明。各定理的证明不依赖这些论文中未重述的结论。

* **联合封存、互补观测。** Kimura 与 Uyematsu 的 [Multiterminal source coding with complementary delivery](https://arxiv.org/abs/0804.1602) 考虑两源联合编码，每端持有一源而复原另一源。这与本问题的整读端相近；这里还要同一索引兼顾无观测端，且逐个目标限制可见的幸存原位。
* **局部性的位置。** Makhdoumi、Huang、Médard 与 Polyanskiy 的 [On Locally Decodable Source Coding](https://arxiv.org/abs/1308.5239) 限制解码时对压缩字的查询；Vatedka、Chandar 与 Tchamkerten 的 [Local Decoding in Distributed Compression](https://arxiv.org/abs/2204.07518) 讨论分开编码时的局部复原。这里不按读取索引 $W$ 的位数收费；编码器联合看两库，预算只扣另一库未经编码的原位。不能把上述模型中的局部查询阶直接移作本问题的界。
* **有限长度。** Kostina 与 Verdú 的 [Fixed-length lossy compression in the finite blocklength regime](https://arxiv.org/abs/1102.3944) 研究给超失真概率时的有限码长界。这里取两种**平均**错误相对各自工作点的最大偏差；固定索引的均匀纤维和两个方向的联合计数决定余项。单源或超失真概率的展开不能直接判定本问题的常数项。
* **信息收缩。** Polyanskiy 与 Wu 的 [Strong data-processing inequalities for channels and Bayesian networks](https://arxiv.org/abs/1508.06025) 综述了单信道收缩等工具。本文在每次使用时另验条件背景、单点后验和余项尺度。给潜在位后近乘积，并不保证潜在位本身独立；把隐藏字预设成独立同分布会失去本文要处理的极端集合。

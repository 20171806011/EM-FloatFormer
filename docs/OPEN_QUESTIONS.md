# EM-FloatFormer 开放问题

更新于 2026 年 11 月 30 日（合入 Stage 9A、Q1 连续相位共享证据、Q2 M2/M3 精确边界与 Q3 非交换前缀路由）。技术问题 1–20 沿用原编号，记录从受控接收任务走向真实波形理解的能力边界。M1–M9 保留原题编号，同时标明已有答案的条件和仍开放的部分。

项目的总体问题是：面对一段陌生的真实波形，大模型能否用同一份有限记忆回答事后提出的多种物理问题，指出判断依据，在收到新证据后修正相关结论，并保留仍然成立的结论？

## Stage 8 改变了哪些问题的答案

| 对应问题 | 已有证据 | 仍缺的证据 |
| --- | --- | --- |
| 1、5、7、15 · 同步与参考来源 | 8A 共通过 110 项预设检查，14 项负控均按预期触发，覆盖数值检验、真实录制和以实录构造的受控样本。用 Pluto 重复发送和 CTTC 底噪构造协方差相近的两类参考，四阶统计量的 AUC 为 0.9583，协方差为 0.5186。 | 自然采集中来源未知的参考能否同样区分？Barker 同步的 7.70 倍是候选位置查询次数之比，输入已计算帧内相关分数，从未切帧 I/Q 开始的端到端延迟和漏检率仍待测。[检查清单](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/results/stage8a_gate_summary.json) · [同步与来源构造](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/run_8a1_m8.py) |
| 3、9、13、16、18 · 迁移和修订 | 在 CTTC 到 Pluto 的指定迁移方向上，三种校准中只有 Tier 3 的 GLS 得到正收益（+0.00429）。在 435 MHz OFDM 的 TTI 655–665，冲突模型将该段比特负对数似然（NLL）由 2.7289 降到 0.6931，回到近似各半的概率。 | 更换设备方向、场地或制式后，收益是否保留？降低错误自信后，还能否从后续观测恢复正确的比特或物理解释？[原始结果](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/results/results_8a2.json) · [构造与评分](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/run_8a2_m9_m5.py) |
| 6、10、11、20 · 事后揭题与组合 | 在 1,280 个合成测试包上，冻结 4B 配合专用读出，在未见过的组合上总体准确率为 69.14%。超出固定规则覆盖范围的半数样本上，系统为 70.16%，固定规则 A3 为 49.06%。宿主提供物理位和题意的读出，外部公式计算奇偶答案的概率。 | 全面板上 A3 的 NLL 更低（0.5163，宿主系统为 0.5762）。同一份真实波形缓存能否支持未见的物理运算组合？与同信息、同预算的读出比较，宿主独立贡献多少？[4B 分项结果](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/results/stage8b1_4b_results.json) · [组合公式与评分](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/stage8b_benchmarks.py#L1589-L1609) |
| 8、12 · 主动取证 | P3 在 16 个留出方向键上的平均 $\cos^2$ 为 0.8683。题句给出了轴和符号，验证集选中的路由直接使用由题句读出的方向。79.45% 是该方向经模拟补测及外部后验评分后的准确率。 | 固定同一题句、只替换旧波形，使最优取证位置随之改变时，模型是否会换窗？当前擦除与错配对照在路由评分时直接传入空方向，未测得旧波形对选窗的独立贡献。[原始结果](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/results/stage8b1_4b_results.json) · [路由选择与对照](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/stage8b_benchmarks.py#L1577-L1611) |
| 11、19 · 跨层读出与宿主修改 | 在 4B 同一面板上，多层读出将 16 态 NLL 从指定基线 `L8_last_soft` 的 0.9476 降到 0.7963。同轮验证集选出的单抽头 `L8_last_prose` 配另一读头为 0.6945。未门控的 L8→L24 残差使末层状态准确率由 53.91% 降至 35.74%，纯文本下一词平均 NLL 增加 2.063 nat。 | 多层读出相对最强单抽头的独立收益、残差失效的具体机制、以及 9B/27B 上的 Stage 8B 表现仍开放。4B 的 V2、P3 通过，V1、P1、P2 的预设幅度门未通过。Stage 7 的三档结果见问题 11 下方。[抽头、残差与文本对照](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/results/stage8b2_4b_results.json) · [组合门槛](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/results/stage8b1_4b_results.json) |

## Stage 9A 与理论分支（Q1–Q3）改变了哪些问题的答案

- **U(1) 连续相位共享证据与 Stage 9A SDR 路由（对应问题 2、6、8、M5）**：
  - **Model A（连续局部相位 $\Phi_j\sim\mathrm{Haar}$）**：在单导频与复高斯观测下，后验一阶矩由 Rice/Bessel 可靠度 $h_g(r)=I_1(2\sqrt{g}\,r)/I_0(2\sqrt{g}\,r)$（数值以 `i1e/i0e` 稳定计算）和相对角度给出；$b$ 位共享缓存最优增益 $G_b^A$ 在任意有限 $m$ 上可写成加权相位投影变分式，一位最优解使用对跖码字。
  - **Model B（二相局部状态 $S_j\in\{\pm 1\}$）**：全观测后验由 $I_0(2|t_0+\sum_j s_j t_j|)$-加权和给出；在大 $m$ 渐近下，估计公共参考轴后退化为独立二元高斯通道后验 $\tanh(\mathrm{LLR}/2)$ 与导频可靠性 $\operatorname{erf}(\sqrt{\gamma_0})$ 之积，并证明硬多数投票在正概率开集上严格次优。
  - **$m^{-1/2}$ 固定码率缩放与率失真闭合**：无频偏、$\gamma_0=\gamma_j=1$（0 dB）、等权时，固定 1/2 位缓存增益严格按 $m^{-1/2}$ 衰减，精确常数分别为：Model A $G_\infty = \mu^2 = 0.504486$、$\lim m(G_1)^2 = \mu^2\nu/\pi = 0.085574$、$\lim m(G_2)^2 = (2/3)\mu^2\nu L_4^2 = 0.189910$；Model B 单题 $G_1=G_\infty=(1-e^{-1})/2 = 0.316060$、$\lim G_\infty = \operatorname{erf}(1)^2/2 = 0.355072$、$\lim\sqrt{m}\,G_1/G_\infty = \sqrt{2v/\pi}/\operatorname{erf}(1) = 0.830280$。当 $b/m\to\alpha\in(0,1)$ 时，一维指数倾斜方程在任意正 SNR 下给出匹配的逆定理与可达编码。
  - **未知频偏盲区与二相四阶矩恢复**：单导频零时刻下，Model A 后验一阶矩精确乘上 $\operatorname{sinc}(\omega_{\max}\tau_j)=\sin(\omega_{\max}\tau_j)/(\omega_{\max}\tau_j)$，在 **$\omega_{\max}\tau_j = n\pi$（$n\in\mathbb{Z}\setminus\{0\}$）处完全失明**（多导频 A 失明当且仅当 $(\tau_j-t_1)+L_A\subset(\pi/\omega_{\max})(\mathbb{Z}\setminus\{0\})$）；在 Model B 中，业务窗的二倍相位信息构成格 $L_B=\operatorname{span}_{\mathbb{Z}}(\{t_l-t_1\}_l\cup\{2(\tau_i-t_1)\}_i)$，当 $\omega_{\max}\tau_1=\pi,\ \tau_2=2\tau_1$ 时两窗一阶 sinc 均为零，第一题失明但第二题仍可通过四阶混合矩 $\mathbb{E}[S_2 Z_2\overline{Z_1}^2 Y_1] = \sqrt{\gamma_2}\,\gamma_1\sqrt{\Gamma_1} > 0$ 恢复。
  - **Stage 9A 实测验证与 Lean 4 范围**：在 5,046 条留出旧观测上，435 MHz OFDM 一位共享缓存比训练集固定窗高 `1.67` 个百分点（比测试集逐题最优固定窗低 `0.83` 个百分点），Pluto 两窗均可 100% 判对；异会话天然参考可区分（10→20 / 20→10 dB AUC `0.9243` / `0.7817`），紧邻与远时未在无需人工副本下通过高置信门槛（AUC `0.4898` / `0.5120`）。对应 Lean 4.36.0 形式化共 **33 条定理**（`OneBit` 3 + `CacheRouting` 6 + `FiniteEnvelope` 2 + `U1Routing` 13 + `SharedRouting` 9）。[U(1) 理论与证伪](https://github.com/20171806011/EM-FloatFormer/blob/296a3a54b2e646453a1802708ed951feca926f75/research/u1_shared_evidence/README.md) · [一位路由](https://github.com/20171806011/EM-FloatFormer/blob/296a3a54b2e646453a1802708ed951feca926f75/research/one_bit_evidence_routing/README.md) · [Stage 9A 报告](https://github.com/20171806011/EM-FloatFormer/blob/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/REPORT.md)
- **非交换递归擦除、前缀路由与末端读出分离（对应问题 10、11、19、M6）**：
  - **精确窗口耗散矩阵 $W_{a:b}$**：对非交换行乘积 $P_{a:t}=A_a\cdots A_t$，定义传输键耗散矩阵 $W_{a:b}=\sum_{t=a}^b P_{a:t-1}[(1-\alpha_t^2)I+\alpha_t^2\beta_t(2-\beta_t)k_tk_t^\top]P_{a:t-1}^\top = I - P_{a:b}P_{a:b}^\top$；任意物理子空间 $E$ 干预后擦除加速当且仅当 $E^\top(\bar{W}-W)E\preceq 0$ 不成立，且固定长度 $N$ 上 $W$ 一致正定当且仅当齐次传播一致指数稳定。
  - **非交换双输与前缀硬门控零漂移**：同一秩一残差在非门控时造成纯文本序列 KL 随三步块数线性增长（4 轮/12 文本步 `0.017926 nat`；32 轮 `0.143407 nat`）且物理 SNR 按二步块数指数衰减（4 轮 `2.814750 -> 0.028211`）；在 **前缀硬门控** 下纯文本序列漂移精确为零（`KL == 0.000000 nat`，`prefix_only_text_kl_nat: 0`）且完整保留物理 SNR（`2.814750`）。
  - **Task A（题序敏感组合）与 Task B（样本复杂度）严格分离**：
    - *Task A（题序通信分离）*：非交换探针满足 $rABe=+1/2$、$rBAe=-1/2$；末端即使持有完整前缀状态，若不额外传入 $b\ge n[1-h_2(p)]$ 比特题序信息，误差下界为 $p$；6 信道 384 个奇汉明校验留出组合上，前缀路由准确率为 `100%`，末端读头丢弃题序时仅为 `50%`（仅在向末端控制提供完整题序时恢复至 `100%`）。
    - *Task B（惯例校准样本分离）*：未知逐信道符号惯例 $\eta_j\in\{\pm 1\}$ 与全局符号 $c\in\{\pm 1\}$ 下，前缀路由仅需 **1 个无噪声标签**即可实现 0 测试误差，而末端读头的精确极小极大错误率为 $R_m^{\mathrm{III}} = \frac{1}{2}(1-1/n)^m$（$n=4,m=6$ 时为 `0.0889892578125`），达到错误率 $\varepsilon$ 需 $\lceil\log(1/(2\varepsilon))/-\log(1-1/n)\rceil$ 个样本。
  - **Lean 4 形式化**：`research/prefix_routing_dynamics/Routing.lean` 在 Lean 4.36.0 下验证 **11 条定理**（`PrefixRouting.erase_energy` 至 `index_cardinality`，仅依赖 `[propext, Classical.choice, Quot.sound]`）。[前缀路由动力学](https://github.com/20171806011/EM-FloatFormer/blob/6ca95f2a3a417ffe317386746a9bb3e0790b3620/research/prefix_routing_dynamics/README.md) · [分离定理](https://github.com/20171806011/EM-FloatFormer/blob/6ca95f2a3a417ffe317386746a9bb3e0790b3620/research/prefix_routing_dynamics/SEPARATION.md)

## 从采样到物理状态

1. **连续原始 I/Q 中的发现与同步。** 在没有预切帧和已知起止的录制中，信号很弱或接收时钟漂移时，能否同时发现信号、估计定时与频偏，并给出漏检和错检概率？
2. **保相位、保量纲的表示。** 哪些表示能同时保存幅值、相对相位、必要的绝对参考及物理时间？单窗旋转、整体旋转、增益和采样率变化时，模型能否判断每个答案如何变换，以赫兹、弧度或秒报告结果？
3. **发射、传播和接收设备的歧义。** 符号切换、载频偏差、传播相位变化、增益调节与硬件边带可能留下相似观测。在哪些带宽、信噪比和已知参考条件下，能够区分原因或排除部分解释？
4. **可辨识性及最小新增观测。** 当两种物理情形产生相同的可见波形时，还能确定哪些量？哪类额外观测足以打破歧义，哪些问题在现有接收装置下始终没有唯一答案？
5. **短瞬态与长时关系。** 在有限缓存和持续接收的约束下，能否同时定位很短的跳变、保留弱信号，并比较相隔很远的两个窗口？风险如何随时间间隔、带宽及相干时间变化？

已发表的项目实录覆盖 Pluto 连续 QPSK、CTTC 多会话室内 QPSK 和 435 MHz OFDM。两条 435 MHz 分支重用同一次采集，数据入口是已经同步并完成傅里叶变换的网格。不同输入所能支撑的主张有明确区别。[Pluto](https://github.com/20171806011/EM-FloatFormer/blob/ade8333fb68126251a83e484b69b821b5d97bcea/research/realdata_pluto_qpsk/REPORT.md) · [CTTC](https://github.com/20171806011/EM-FloatFormer/blob/1887aee6de9649bc0dd8a4f05fe3c4542f3f6d77/research/realdata_cttc_qpsk/REPORT.md) · [435 MHz OFDM](https://github.com/20171806011/EM-FloatFormer/blob/5f88a5be984493bcb6aa164d84253b6f29876eef/research/realdata_ofdm_stress_and_theory/REPORT.md)

## 记忆、取证与更新

6. **先缓存、后揭题。** 要支持相对关系、预测、定位和补证等多种追问，一份共享表示至少须保存多少信息？一种题目用不着的细节，对未来另一道题可能有多大价值？
7. **参考的来源及相互依赖。** 当采集编号或是否共享信道未知时，能否从波形识别精确副本、同一状态的新测量、过时参考与错配参考？来源无法区分时，合理置信度是多少？
8. **证据位置与主动观察。** 在相同读取预算下，哪些问题和物理条件使根据旧信号选择下一窗有实际收益？可回看旧录制、只能重新测量已变化的信道、以及证据彻底消失，三种情形的最优代价是多少？
9. **多种解释、失配与不确定性。** 在候选模型不完备、证据互相关联或状态已变化时，能否保持校准，指出哪个观测与现有解释冲突？怎样判断新证据只改变合理概率，还是也足以改变首选答案？

指定四相条件下已有关于独立、无关与复制参考的结果；真实录制上也观察到不同后验读出能产生不同的判决。上述问题关注参考来源隐藏、物理模型失配及未见题目时的边界。[四相后验与缓存读出](https://github.com/20171806011/EM-FloatFormer/blob/4fe9162bdbf93fb0059cc53aec264153dbb67d0d/research/stage3c/README.md) · [两位缓存消融与实测判决](https://github.com/20171806011/EM-FloatFormer-Evidence-and-Decisions/blob/69383b142ac30e969a895290b975d95a8262a619/README.md) · [证据地址定理](https://github.com/20171806011/EM-FloatFormer/blob/7d32de30163de3832a08eee85a1519e5cda7b8a6/research/evidence_address/README.md)

## 语言宿主如何使用电磁信息

10. **物理运算的组合。** 能否在新的时间跨度、单位和指令组合中正确使用相位差、复数乘法、频偏外推及参考校准？哪些运算由宿主完成，哪些依赖专用读出或物理工具？
11. **宿主的独立贡献。** 当波形、自然语言、训练量和计算预算相当时，语言宿主能否在未见问题组合上带来更准确的回答、更少的专用训练或更低的取证成本？浅层可读的状态如何被后续文本调用？末层性能下降有多少可归因于读取位置、读头能力、训练方式和量化？
12. **自然语言与可定位证据。** 自由追问能否得到有单位的数值、时间或频率区间，以及经得起波形替换的依据？如何区分真正影响结论的窗口、仅与其相关的窗口和照着语言模板生成的解释？
13. **多轮预测与局部修订。** 随着新观测到来，模型能否更新恰好受影响的事实、保留其他事实，并说明修订前对未见观测有何可核验的预期？这种能力能否迁移到陌生录制和未见追问？

Stage 7 已完成 4B、9B、27B 的同协议评估。512 个留出合成包上，宿主探针结合外部物理选窗与判题的准确率依次为 89.26%、86.13%、89.26%，直接读连接器为 93.36%。27B 被选中的位置在文字题之前。这里的宿主与连接器使用各自选定的读头；差值描述两套系统的表现。真实 CTTC 留出会话上，编入物理回路的三档宿主已取得与独立物理程序相同的两项准确率。[三档宿主对照](https://github.com/20171806011/EM-FloatFormer/blob/6ef86177fa156c378986ccde52ee5b395cc7c696/research/stage7_feedback_weighting/REPORT.md) · [输入、选窗与评分代码](https://github.com/20171806011/EM-FloatFormer/blob/6ef86177fa156c378986ccde52ee5b395cc7c696/research/stage7_feedback_weighting/phase2_gpu/run_phase2_taps.py) · [27B 原始结果](https://github.com/20171806011/EM-FloatFormer/blob/6ef86177fa156c378986ccde52ee5b395cc7c696/research/stage7_feedback_weighting/phase2_gpu/results/stage7_phase2_27b_mixed_nf4_results.json) · [跨尺度与实录报告](https://github.com/20171806011/EM-FloatFormer/blob/01e88d50899bba80f2c528225e72408e1812be8d/research/stage4_real_and_surgical/STAGE5_6_COLAB_SCALING_REPORT.md)

## 训练、泛化与评价

14. **可规模化的物理学习目标。** 哪些自监督或有监督目标能使模型同时学会跨窗关系、预测未见观测、识别错配，并减少对功率、帧号、采集文件名和语言模板的依赖？
15. **真实数据与独立真值。** 哪些天然事件有足够独立的时间、来源或状态真值？怎样量化设备、环境和采集批次的覆盖，以及重复载荷、相邻时间窗、受控注入对外测结论的影响？
16. **跨设备、制式与环境迁移。** 不同采样率、带宽、调制与硬件条件下，哪些物理问题具有同一含义、可以共享表示？哪些条件需要少量校准，哪些条件会使旧信道状态误导当前判断？
17. **多源场景与空间关系。** 多个民用信号重叠、消失或重现时，能否分离事件、维持跨窗成分关联并表达不确定性？涉及方向、路径和极化时，最低限度需要哪些空间观测与校准？
18. **反馈能否改善一类未来任务。** 如何区分记住当前包、校准当前设备和学到可迁移物理运算？哪些反馈足以判定参数更新方向，使未参与反馈的新任务受益，同时保留旧能力？
19. **规模、精度和成本。** 模型规模、数据量、量化、缓存位宽和读出位置如何影响不同任务？固定其他条件后，增加哪种资源最能改善陌生信号上的准确率、延迟与可实时处理的带宽？
20. **共同盲测与归因。** 如何在相同可见信息、提问时刻和重读预算下，公平比较经典接收机、直接连接器、语言宿主及公开多模态系统？答案、概率、证据定位与观测成本如何分别计分，多少独立会话足以支持迁移结论？

已有合成跨波形实验区分了正确、清空与错配历史的影响。修复后的 P12 在部分分布内条件上发现独立的神经增益，向陌生信道和设备迁移仍有不确定性。[OFDM 到单载波的状态迁移](https://github.com/20171806011/EM-FloatFormer/blob/ce2ff50e81f6b529ec0311393da0013b0a85b801/p8c/P8C_REPORT.md) · [P12 修复后的分布内外对照](https://github.com/20171806011/EM-FloatFormer/blob/bfe942d94d04004c40575bbb62e57c7e36f3b3e7/research/p12_stage5_fusion_neural/REPORT.md) · [跨尺度与实录报告](https://github.com/20171806011/EM-FloatFormer/blob/01e88d50899bba80f2c528225e72408e1812be8d/research/stage4_real_and_surgical/STAGE5_6_COLAB_SCALING_REPORT.md)

## 数学问题 M1–M9 的当前边界

下列结论采用各原题的观测模型、损失和极限。报告登记了包括公共引理在内的 117 条 Lean 声明，连续模型的论证以书面证明为据，形式化范围可按模块核对。[证明与形式化索引](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/REPORT.md) · [上一版问题及原始文献](https://github.com/20171806011/EM-FloatFormer/blob/ab2cca8e31670dc83ffb890084ffd583357b3767/docs/OPEN_QUESTIONS.md)

- **M1 · 固定一般实矩阵，原题已有书面解。** 对任意固定实矩阵族，离散归一化码长极限 $\beta_A$ 存在，包括无理行空间。按 $\log_2(1/\varepsilon)$ 归一化时，严格无噪声端点的系数为 $\beta_A/2$。两种归一化之间的换算解释了表面上的系数差别。[M1 证明](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M1_M2_M3_M4_FRONTIER.md)
- **M2 · 连续题族与 $\sigma=\kappa r$ 临界射线已有精确区间刻画，相变精确点仍开放。** 令 $r=\sqrt{\varepsilon}$、$D_\delta^2=\mathbb{E}[F_\delta'(S)^2]$（标准先验下 $D_1^2=19/3$、$D_0=1$）。在 $\delta=1,\ \sigma=\varepsilon^{1/4}$ 时，整个 $[0,1]$ 的最优一读缓存首项是 $\log_2(1/\varepsilon)$（系数 $1$）。在临界射线 $\sigma=\kappa r$ 上，`research/m2_m3_exact_frontier` 已闭合 $[1, 5.01]$ 的分段刻画：$\kappa D_\delta < 1$ 时弯曲（$\delta=1$）精确斜率为 $3/4$、仿射（$\delta=0$）为 $1/2$；临界等式 $\kappa D_\delta = 1$ 时弯曲上界斜率 $\le 6/7$（$O(r^{-12/7})$ 条消息，$p=r^{2/7}$）、仿射上界斜率 $\le 2/3$（$O(r^{-4/3})$ 条消息，$p=r^{2/3}$）；高噪声区 $\kappa D_\delta \ge 5.01$ 时对一切可测编码、非线性读出与独立共享随机种子均有匹配下界，斜率为 $1$（`5.01` 由高斯两态重叠与等距子集最小方差证书 `ray_overlap_certificate.py` 认证）。$(1, 5.01)$ 内的精确相变阈值与曲线形状仍开放。[M2 精确前沿](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/README.md) · [高噪声证明](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/RAY_LOWER.md)
- **M3 · 固定有限题族已闭合为 $7/8$，增长均匀网格已定界至 $[7/8+\kappa/2,\ \min(1, 7/8+\kappa)]$。** 在 M2 的同一临界点 $\sigma=\sqrt{r}$、$\delta=1$ 下，任意固定、含两端点的有限实数题族系数均为 $7/8$。对分母 $P=\lceil\varepsilon^{-\kappa}\rceil$（$0<\kappa<1/4$）的增长均匀网格，直接傅里叶无对数下界证明 $2^b \ge c\,r^{-2}\sqrt{\sigma P}$（$P\ge 256,\ \sigma P\le 2$，仅失 $O(1)$ 比特），与上界构造组合给出精确指数夹逼区间 $\tfrac{7}{8}+\tfrac{\kappa}{2}\le \liminf \tfrac{b_*}{\log_2(1/\varepsilon)} \le \limsup \tfrac{b_*}{\log_2(1/\varepsilon)} \le \min\!\left(1, \tfrac{7}{8}+\kappa\right)$（例如 $\kappa=1/8$ 时为 $[15/16, 1]$）。中间区间精确极值及任意最坏点集指数仍开放；`M2M3Exact.lean` 在 Lean 4.36.0 下形式化认证了 **12 条定理**（`A2Frontier.*`）。[无对数证明](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/NO_LOG_PROOF.md) · [格点关联与比较](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/GRID_INCIDENCE.md)
- **M4 · 两次读取的次领先差距，原题已有书面解。** 在规定的 A2 模型下，两次预定读取与两次自适应读取相差 $O(1)$ 位。在 $\sigma=\varepsilon^{1/4}$ 时，两者都需要 $\tfrac34\log_2(1/\varepsilon)+\tfrac12\log_2\log_2(1/\varepsilon)+O(1)$ 位。[M4 证明](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M1_M2_M3_M4_FRONTIER.md#L36-L72)
- **M5 · 带噪初读，部分模型的上下界已匹配。** 双 Lipschitz 条件下的局部高斯模型已有匹配到常数因子的风险界。对折叠和周跳，文中分别给出风险下限。一般非线性初始通道下，哪些状态共用消息和后续测量仍可区分，尚缺统一的匹配界。[M5 假设与风险界](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M9_M5_FEEDBACK_IDENT.md)
- **M6 · 缓存与计算，在限定读出类中已收紧。** 有界斜率下得到去掉旧对数损失的读出下界，并给出特定量化 ReLU 构造。真实神经读出的位宽、临时存储、延迟与持久缓存能否同时达到类似前沿，仍开放。[M6 读出界与构造](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M6_M7_T11_HOST_FRONTIER.md)
- **M7 · 主动观测的超多对数优势已有构造。** 对有限秩共享测量池，最坏情形所需规模的首项可达秩与读取数的乘积。在均匀先验、共同光滑的传感器构造中，主动相对预选可以获得超过任意多对数的优势。真实观测能解析多少方向，以及哪些信道能取得这类优势，仍需独立判断。[M7 重放界与分离例](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M6_M7_T11_HOST_FRONTIER.md)
- **M8 · 地址、内容与记忆寿命，在指定模型中有定量关系。** 旁窗泄漏、旧状态去相关、部分持续和隐藏来源已有分模型的交换界。未知泄漏结构、非平稳老化与真实接收噪声同时存在时，哪些交换率可以从观测估计并跨录制复用，仍开放。[M8 记忆与观测](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M8_MEMORY_TRADEOFF.md)
- **M9 · 反馈可辨识性，已有受限条件下的保证。** 七参数模型给出指定导频下的可辨识条件、校准方向上的迁移界，以及何种协方差正交条件能保护旧结论。未知设备失真与不完备候选模型下，有限反馈可以安全推广到哪些未来任务，仍开放。[M9 可辨识性与修订](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M9_M5_FEEDBACK_IDENT.md)

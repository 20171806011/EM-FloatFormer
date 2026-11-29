# EM-FloatFormer 开放问题

截至 2026 年 11 月 29 日。本文记录电磁信号理解的 20 个技术问题，以及与它们相关、仍未闭合的数学问题。编号用于引用。“开放”指所列范围内仍缺证明或实证；许多问题在限定的模拟器、信道或题目中已有答案。

项目的总体问题是：面对一段陌生的真实波形，大模型能否用同一份有限记忆回答事后提出的多种物理问题，指出判断依据，在收到新证据后修正相关结论，并保留仍然成立的结论？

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

## 数学上的开放边界

- **M1 · A1 的一般实矩阵。** 坐标图及有理观测矩阵的领先码率已有结果。固定一般实矩阵、特别是真正无理的行空间时，归一化码长极限是否总存在？它与严格无噪声端点有什么关系？[A1 的有理与一般实矩阵结果](https://github.com/20171806011/EM-FloatFormer/blob/97017ee62ab93e4910fa0b2fc934fc60224d752f/research/late_query_cache/PHASE2_NOISY_INDEX.md)
- **M2 · A2 的连续问题族与临界噪声。** 原单读模型取曲率参数 $\delta=1$、噪声标准差 $\sigma=\varepsilon^{1/4}$，令 $b_*$ 为满足误差要求的最小缓存位数。$b_*/\log_2(1/\varepsilon)$ 的下极限至少为 $7/8$，上极限至多为 $1$。极限是否存在，真实系数是多少？更一般地，曲率和中间尺度噪声同时变化时，最优码长如何变化？[曲率与高斯噪声](https://github.com/20171806011/EM-FloatFormer/blob/351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4/research/a2_curvature_gaussian/README.md) · [A2 的单读、双读及初始观测界](https://github.com/20171806011/EM-FloatFormer/blob/c1cac030e44977b923accfd86cb7fd83c2b573c2/research/cache_observation_computation/README.md) · [按实际概率质量计算的风险界](https://github.com/20171806011/EM-FloatFormer/blob/fa76ca6b2f8dceac4d497c18bcf35fd5ef7f9e22/research/sensor_bin_certificates/README.md)
- **M3 · 固定有限实数问题族。** 含端点的若干代数问题族及特定超越数构造已达到 $7/8$。这一系数能否推广到任意固定、含端点的有限实数问题族？固定有限集与对整个实区间一致的要求之间，何时会出现严格差距？[代数问题族](https://github.com/20171806011/EM-FloatFormer/blob/c5c94e8264a34f6fa885c315123a34efd2ef3df3/research/algebraic_query_fields/README.md) · [Liouville 特例](https://github.com/20171806011/EM-FloatFormer/blob/acf03eacdabb4c5337b425031281f5820259e715/research/liouville_clusters/README.md)
- **M4 · 两次读取的次领先差距。** 在 A2 同一临界路径上，两次预定读取与两次自适应读取的领先系数均为 $3/4$。两者最优位数之差已知为 $O(\log\log(1/\varepsilon))$，是否实际有与精度无关的常数界？[A2 的单读、双读及初始观测界](https://github.com/20171806011/EM-FloatFormer/blob/c1cac030e44977b923accfd86cb7fd83c2b573c2/research/cache_observation_computation/README.md)
- **M5 · 初始波形带噪与共同可辨识性。** 哪些初始观测通道会留下无法通过后续读取消除的风险下限？当编码到同一消息的状态必须共用一次测量动作时，一般标量非线性带噪模型能否给出相匹配的风险上下界？[A2 的单读、双读及初始观测界](https://github.com/20171806011/EM-FloatFormer/blob/c1cac030e44977b923accfd86cb7fd83c2b573c2/research/cache_observation_computation/README.md) · [按实际概率质量计算的风险界](https://github.com/20171806011/EM-FloatFormer/blob/fa76ca6b2f8dceac4d497c18bcf35fd5ef7f9e22/research/sensor_bin_certificates/README.md)
- **M6 · 缓存与计算代价。** 对三个指定问题和原始多项式读出，最优缓存系数 $\beta$ 与次数指数 $\gamma$ 已满足 $\gamma=2(1-\beta)$（$7/8\leq\beta\leq1$）。次领先的对数因子是否可匹配？对于有限字长计算、算术电路或实际神经读出，运算、暂存和持久缓存的联合代价又是多少？[缓存与多项式次数前沿](https://github.com/20171806011/EM-FloatFormer/blob/802b9ea3e34f0f433cbeb0c99989f2fe8b7cd996/research/joint_cache_degree/README.md) · [有限精度读出](https://github.com/20171806011/EM-FloatFormer/blob/468a5379bf9cf2fbaa841360d5e42398ec82e0d2/research/finite_precision_probes/README.md)
- **M7 · 主动测量与预选测量的精细代价。** 在固定有限维动作域、一致全阶光滑、噪声有多项式下界和有界损失等条件下，预选采样可用任意小幂的额外开销重放主动策略。最优开销怎样依赖可分辨方向数？在这些条件下，是否仍可能有超过任意多对数的次幂级优势？[可分辨观测方向](https://github.com/20171806011/EM-FloatFormer/blob/4cb53b06884b4f37e94c91902df390a8c65ffbca/research/resolvable_rank/README.md)
- **M8 · 地址、内容与记忆寿命。** 在错窗无泄漏、旧内容保存在唯一窗口、单位高斯噪声及规定预算下，$K_{\min}=\Theta(\max(1,N/2^b))$ 已有书面证明，其中 $N$ 为窗口数，$b$ 为缓存位数。旁窗部分泄漏、状态逐渐去相关或只有部分内容可重测时，怎样统一刻画地址位、内容位和新增读取的交换率？[证据地址定理](https://github.com/20171806011/EM-FloatFormer/blob/7d32de30163de3832a08eee85a1519e5cda7b8a6/research/evidence_address/README.md)
- **M9 · 反馈可辨识性。** 若不同物理机制在现有探测上完全一致，在未见任务上却要求相反更新，哪些额外观测能区分这两种机制？有限校准能对哪些任务方向给出迁移保证，保证如何随覆盖范围和噪声变化？[A2 的单读、双读及初始观测界](https://github.com/20171806011/EM-FloatFormer/blob/c1cac030e44977b923accfd86cb7fd83c2b573c2/research/cache_observation_computation/README.md) · [反馈与读出的适用条件](https://github.com/20171806011/EM-FloatFormer/blob/c1cac030e44977b923accfd86cb7fd83c2b573c2/research/cache_observation_computation/SOURCE_AUDIT.md)

以上数学条目区分模型内已有的书面定理、Lean 已覆盖的组成部分和仍待证明的推广。具体形式化边界以各固定版本的报告为准。

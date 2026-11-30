# EM-FloatFormer 开放问题

更新于 2026 年 11 月 30 日。技术问题 1–20 沿用原编号，记录从受控接收任务走向真实波形理解的能力边界。M1–M9 保留原题编号，同时标明已有答案的条件和仍开放的部分。

项目的总体问题是：面对一段陌生的真实波形，大模型能否用同一份有限记忆回答事后提出的多种物理问题，指出判断依据，在收到新证据后修正相关结论，并保留仍然成立的结论？

## Stage 8 改变了哪些问题的答案

| 对应问题 | 已有证据 | 仍缺的证据 |
| --- | --- | --- |
| 1、5、7、15 · 同步与参考来源 | 8A 共通过 110 项预设检查，14 项负控均按预期触发，覆盖数值检验、真实录制和以实录构造的受控样本。用 Pluto 重复发送和 CTTC 底噪构造协方差相近的两类参考，四阶统计量的 AUC 为 0.9583，协方差为 0.5186。 | 自然采集中来源未知的参考能否同样区分？Barker 同步的 7.70 倍是候选位置查询次数之比，输入已计算帧内相关分数，从未切帧 I/Q 开始的端到端延迟和漏检率仍待测。[检查清单](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/results/stage8a_gate_summary.json) · [同步与来源构造](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/run_8a1_m8.py) |
| 3、9、13、16、18 · 迁移和修订 | 在 CTTC 到 Pluto 的指定迁移方向上，三种校准中只有 Tier 3 的 GLS 得到正收益（+0.00429）。在 435 MHz OFDM 的 TTI 655–665，冲突模型将该段比特负对数似然（NLL）由 2.7289 降到 0.6931，回到近似各半的概率。 | 更换设备方向、场地或制式后，收益是否保留？降低错误自信后，还能否从后续观测恢复正确的比特或物理解释？[原始结果](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/results/results_8a2.json) · [构造与评分](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/run_8a2_m9_m5.py) |
| 6、10、11、20 · 事后揭题与组合 | 在 1,280 个合成测试包上，冻结 4B 配合专用读出，在未见过的组合上总体准确率为 69.14%。超出固定规则覆盖范围的半数样本上，系统为 70.16%，固定规则 A3 为 49.06%。宿主提供物理位和题意的读出，外部公式计算奇偶答案的概率。 | 全面板上 A3 的 NLL 更低（0.5163，宿主系统为 0.5762）。同一份真实波形缓存能否支持未见的物理运算组合？与同信息、同预算的读出比较，宿主独立贡献多少？[4B 分项结果](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/results/stage8b1_4b_results.json) · [组合公式与评分](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/stage8b_benchmarks.py#L1589-L1609) |
| 8、12 · 主动取证 | P3 在 16 个留出方向键上的平均 $\cos^2$ 为 0.8683。题句给出了轴和符号，验证集选中的路由直接使用由题句读出的方向。79.45% 是该方向经模拟补测及外部后验评分后的准确率。 | 固定同一题句、只替换旧波形，使最优取证位置随之改变时，模型是否会换窗？当前擦除与错配对照在路由评分时直接传入空方向，未测得旧波形对选窗的独立贡献。[原始结果](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/results/stage8b1_4b_results.json) · [路由选择与对照](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/stage8b_benchmarks.py#L1577-L1611) |
| 11、19 · 跨层读出与宿主修改 | 在 4B 同一面板上，多层读出将 16 态 NLL 从指定基线 `L8_last_soft` 的 0.9476 降到 0.7963。同轮验证集选出的单抽头 `L8_last_prose` 配另一读头为 0.6945。未门控的 L8→L24 残差使末层状态准确率由 53.91% 降至 35.74%，纯文本下一词平均 NLL 增加 2.063 nat。 | 多层读出相对最强单抽头的独立收益、残差失效的具体机制、以及 9B/27B 上的 Stage 8B 表现仍开放。4B 的 V2、P3 通过，V1、P1、P2 的预设幅度门未通过。Stage 7 的三档结果见问题 11 下方。[抽头、残差与文本对照](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/results/stage8b2_4b_results.json) · [组合门槛](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/results/stage8b1_4b_results.json) |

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
- **M2 · 连续题族的临界点已有答案，边界带仍开放。** 令 $r=\sqrt{\varepsilon}$。在 $\delta=1,\ \sigma=\varepsilon^{1/4}$ 时，整个 $[0,1]$ 的最优一读缓存首项是 $\log_2(1/\varepsilon)$，原来的 $[7/8,1]$ 已收紧为系数 $1$。在另一条路径 $\sigma=\kappa r$ 上，$\kappa\leq1/10$ 和 $\kappa\geq2048$ 分别有系数 $3/4$ 和 $1$ 的结论，中间常数区间仍缺完整刻画。[M2 的上下界与常数区间](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M1_M2_M3_M4_FRONTIER.md#L129-L166)
- **M3 · 固定有限题族已有答案，增长题族仍有间隙。** 在 M2 的同一临界点，任意固定、含两个端点的有限实数题族的系数均为 $7/8$。即使允许任意实数题目，有限集与连续区间仍严格分开。对题数随精度增加的网格，已有部分增长率的上下界，中间增长率的界尚未全部匹配。[M3 固定集与增长网格](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M1_M2_M3_M4_FRONTIER.md)
- **M4 · 两次读取的次领先差距，原题已有书面解。** 在规定的 A2 模型下，两次预定读取与两次自适应读取相差 $O(1)$ 位。在 $\sigma=\varepsilon^{1/4}$ 时，两者都需要 $\tfrac34\log_2(1/\varepsilon)+\tfrac12\log_2\log_2(1/\varepsilon)+O(1)$ 位。[M4 证明](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M1_M2_M3_M4_FRONTIER.md#L36-L72)
- **M5 · 带噪初读，部分模型的上下界已匹配。** 双 Lipschitz 条件下的局部高斯模型已有匹配到常数因子的风险界。对折叠和周跳，文中分别给出风险下限。一般非线性初始通道下，哪些状态共用消息和后续测量仍可区分，尚缺统一的匹配界。[M5 假设与风险界](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M9_M5_FEEDBACK_IDENT.md)
- **M6 · 缓存与计算，在限定读出类中已收紧。** 有界斜率下得到去掉旧对数损失的读出下界，并给出特定量化 ReLU 构造。真实神经读出的位宽、临时存储、延迟与持久缓存能否同时达到类似前沿，仍开放。[M6 读出界与构造](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M6_M7_T11_HOST_FRONTIER.md)
- **M7 · 主动观测的超多对数优势已有构造。** 对有限秩共享测量池，最坏情形所需规模的首项可达秩与读取数的乘积。在均匀先验、共同光滑的传感器构造中，主动相对预选可以获得超过任意多对数的优势。真实观测能解析多少方向，以及哪些信道能取得这类优势，仍需独立判断。[M7 重放界与分离例](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M6_M7_T11_HOST_FRONTIER.md)
- **M8 · 地址、内容与记忆寿命，在指定模型中有定量关系。** 旁窗泄漏、旧状态去相关、部分持续和隐藏来源已有分模型的交换界。未知泄漏结构、非平稳老化与真实接收噪声同时存在时，哪些交换率可以从观测估计并跨录制复用，仍开放。[M8 记忆与观测](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M8_MEMORY_TRADEOFF.md)
- **M9 · 反馈可辨识性，已有受限条件下的保证。** 七参数模型给出指定导频下的可辨识条件、校准方向上的迁移界，以及何种协方差正交条件能保护旧结论。未知设备失真与不完备候选模型下，有限反馈可以安全推广到哪些未来任务，仍开放。[M9 可辨识性与修订](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M9_M5_FEEDBACK_IDENT.md)

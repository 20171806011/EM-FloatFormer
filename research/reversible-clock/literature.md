# 文献核查与模型的来历

核查日期为 2026-12-10 UTC。下文依据有版本记录的预印本、原论文与出版社页面。读者可按节号和公式编号复查。

## Thumann 与 Soloveichik 已经解决的问题

Michael C. Thumann 与 David Soloveichik 的 *Energy-optimal scheduling for clocked reversible computing*，arXiv:2610.24435。官方提交历史在本次核查时仅列 **v1，2026-10-17 03:52:29 UTC**。这是预印本的提交时间。[arXiv 提交记录](https://arxiv.org/abs/2610.24435) · [固定版本全文](https://arxiv.org/html/2610.24435v1)

- **有限空间下的路径选择。** §II 将输入节点 0 作为永久可用的边界，要求清理中间结果。§III 定理 1 给出线图、统一操作价格下的精确分割递推。硬件固定后，目标是可逆移动次数乘其价格，再加局部不可逆擦除次数乘其价格。§V 定理 2 给出固定空间与价格比的长链极限，每周期执行一段严格可逆的计算，再擦除旧边界。[原文 §§II–V](https://arxiv.org/html/2610.24435v1)
- **物理价格。** §VI 式 (13) 以整个操作的时长 τ 表示有限时间超额功，令可逆移动价格为 β/τ，重置价格为 b k_B T ln 2 + bα/τ。b 位字均匀分布，重置是局部的，不能利用仍保存的相关信息。各系数由器件与协议决定，作者给出线性响应适用域 τ ≥ τ_min。这里的 α 是每擦除位的系数，与本项目每次移动的 α_i 含义不同。[原文 §VI](https://arxiv.org/html/2610.24435v1)
- **截止时间。** 附录 C 式 (19) 已处理串行 deadline。若有 R 次可逆移动与 I 次擦除，同一路径的每项操作共用周期 D/(I+R)，并满足 τ_min。作者在可达计数对上最小化 I b k_B T ln 2 + (I+R)(bαI+βR)/D，也指出固定价格比可能选不到这一最优点。正文中的价格比 λ_H 无量纲，本项目用于总时间的乘子 λ 具有功率量纲。[原文附录 C](https://arxiv.org/html/2610.24435v1)
- **本项目采用的扩展。** §VII 明列省去的开支，其中包括位存储。该节还将并行度、时钟周期和检查点调度的联合优化列为开放方向。在本文模型中，每次移动可以单独选时长，并对该次移动内的平均活跃占用收费。因此，仅有 (I,R) 不足以计算两条路径各自的费用。本文允许提前完成，时间约束也可能松弛。如需将数字映射到设备，须验证每个时长均落在该设备的适用区域。原论文的固定价格递推无法直接充当新目标的证书。[原文 §VII 和附录 C](https://arxiv.org/html/2610.24435v1)

## 与本项目各个组成部分相邻的原始工作

| 问题 | 已有结果及适用范围 |
|---|---|
| 单步动态损耗与持续损耗的平衡 | Michael P. Frank 与 Karpur Shukla，2021，附录 A，式 (A1)–(A8)，以经典绝热器件开关损耗和漏电损耗建模，得到形如 A/t + Bt 的近似，并导出单周期最优时长及两项损耗相等条件。该结果已包含单步平方根规律。本项目另行假设持续功率与存活检查点数成正比，把多步时长通过总时限耦合起来。[原文附录 A](https://pmc.ncbi.nlm.nih.gov/articles/PMC8228632/) |
| 线性响应的适用依据 | David A. Sivak 与 Gavin E. Crooks，2012，在线性响应下以摩擦张量刻画驱动协议的超额耗散。将固定形状的协议作时间伸缩会给出反时长的主导项。物理协议、速度范围与系数仍需针对设备测量或推导。[原论文](https://arxiv.org/abs/1201.4166v2) |
| 擦除的实验含义 | Antoine Bérut 等，2012，在受控双阱中的单胶体粒子上测量一位重置的平均热，长周期时趋近 Landauer 值。一次合法的反计算可据前驱恢复空白，本项目给它计入有限时间移动成本。抽象检查点是否收费及每单位保持功率的大小由模型另行指定。[原始实验](https://www.nature.com/articles/nature10872) |
| 时间/空间模拟 | Charles H. Bennett，1989，以可逆 pebbling 构造通用计算的时间与空间折衷。这为保留前驱、通过反算回收空间的模型提供经典背景。[SIAM 原文](https://epubs.siam.org/doi/10.1137/0218053) |
| 噪声与纠错 | Lev B. Levitin 与 Tommaso Toffoli，2007，用有效噪声温度分析校正外部扰动所需的耗散及其与计算速率的关系。M7 需另外指定本项目的错误模型和纠错过程。[PRL 原文](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.99.110502) |
| 有限空间的可逆线图 | Emanuel Knill，1995，给出固定空间下最少移动数递推，并分析时空积。Ming Li、John Tromp 与 Paul Vitányi，1998，刻画可达构形及允许不可逆擦除所换来的空间节约。比较带擦除方案已有明确先例。[Knill](https://arxiv.org/abs/math/9508218) · [Li、Tromp 与 Vitányi](https://www.sciencedirect.com/science/article/pii/S0167278998000529) |
| 累计占用 | Jeremiah Blocki、Blake Holman 与 Seunghoon Lee 的 *The Impact of Reversibility on Parallel Pebbling* 已研究离散轮次中的可逆累计空间，并证明线图下界。该模型允许并行轮次。对本项目的串行路径，若每步恰为单位时长，中点计价总和与逐步按步后占用计价之差仅为 (初占用−终占用)/2；时长可变后两种计价的差一般依赖路径。将存储用量随时间累加本身已有先例。[作者预印本，2024/334](https://eprint.iacr.org/2024/334) · [EUROCRYPT 2025 正式论文](https://doi.org/10.1007/978-3-031-91107-1_5) |
| 可变速度和路径选择 | Yao、Demers 与 Shenker 在 FOCS 1995 分析有释放时间、截止时间、凸功率函数的可变速处理器。Baum 等在 2014 年已联合选择路径和分路段速度，计算时间与能量的折衷。M1 的凸时间分配和 M4 的路径搜索都可利用这些既有思想。本项目为可逆构形图指定了边能量并审计有限实例。[Yao 等](https://doi.org/10.1109/SFCS.1995.492493) · [Baum 等](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.ATMOS.2014.138) |

## 对首轮贡献的限定

本轮检查了上述预印本的正文、附录及相关原始研究，并按 reversible cumulative pebbling、adiabatic switching/leakage、deadline speed scaling 和 speed–consumption path optimization 等方向作定向检索。可复核的成果是本项目明确计价和终态之后的数学推导、具体有限实例及其证书。平方根最优时间、有限时间的可逆耗散、累计空间、deadline 调度以及以擦除换空间均有文献基础。上述定向核查不足以确定其组合的全球优先权。

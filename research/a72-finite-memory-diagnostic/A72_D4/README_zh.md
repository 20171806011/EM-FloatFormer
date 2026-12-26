# 四字母延迟查询的有限预算诊断

版本 A72-D4-v1，日期 2026-12-26。仅限人工离散任务。主结论和完整证明见 A72_D4.pdf。本目录没有实际 I/Q 数据，没有训练、采集、接收、部署、主仓修改或发布步骤。

## 读结果

同一类别含四种内容。编码时未见问题，封存后只许读标签。主表每档四个观测，两档总计 8 行，两段全支撑 64 个有序词。每行都能被问首位、次位或异或。动作有 0、1、拒答，拒答代价 7/16。所有超额风险都先减去该行该问题的最优条件风险。阈值只用于人工表，等于阈值算通过。

| 判据 | 全表词数 | 每标容量 | 全表下界 | 高置信子集下界 | 最少标签 | 固定位数 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 单段 | 8 | 5 | 2 | 4 | 4 | 2 |
| 两段逐位置 | 64 | 25 | 3 | 16 | 16 | 4 |
| 两段逐词平均 | 64 | 52 | 2 | 4 | 4 | 2 |

全表计数下界是 ceil(N/α)，其中 α 是最大可行集合大小。高置信子集下界只在 H 或 HH 内计数，容量依次为 1、1、4。它已与最优值相等。实际系统的候选预算均未判定。

主阈值 1/4、副阈值 7/24 均来自理论 A 的例题。候选 1、2、3、4、8、16 是本单预设的抽象标签预算。主表、独立盲表 B1 的两阈值结论相同。B2 每一项只需 1 个拒答标签。盲检按两档抽取人工通道各一份，不估计通过率。每个阈值下单段检查 24 项，两段逐位 1152 项、两段平均 576 项。先验均值单列，只作描述。真实母组 0，人工主表 1，盲表 2。相同输入的多个问题、量化版本、重复验证及同一观测的不同出现均不算新增独立样本。

冻结策略和揭盲后的补充结论分列。四标签的两段平均策略只记第一段，确定作答时最坏 11/64，允许解码随机化后最优 15/88。两段逐位置同容量最优 5/16。每段只留首位也有四种标签，但两个对角词碰撞，在平均任务上仍失败。若强制两段共享同一编码函数且保留两个输出的有序对，至少需要 16 种有序对。没有把这两种约束加到抽象预算判定中。

## 直接复核

在 Linux 或 macOS 解压后进入本目录，使用 Python 3.12 标准库即可。禁用 -O 和 -OO，以保留断言。不联网，无需训练或下载外部数据。下面前两条只读，第三条在系统临时目录复算并逐字节比较，不会改动本包。

```sh
python3 -IB scripts/verify.py
python3 -IB scripts/implementation.py
python3 -IB scripts/reproduce.py
```

可选交叉验证使用已有理论 A 归档中摘要匹配的 EMFA_exact.py。本包没有再次归档理论 A。将下方最后一个参数替换为已有文件路径。

```sh
python3 -IB scripts/reproduce.py --theory /path/to/EMFA_exact.py
```

仅标准库重建应有 29 份逐字节一致的输入、结果和独立证书。启用原求解器时为 30 份。首次实跑的含原求解器日志见 records/clean_replay.log。原求解器只核对单段的 16 个条件。理论 A 原始 ZIP、主 PDF、排版源文件及求解器的摘要均记录于 records/archive.json，GitHub 分支实际完整提交号为 55aa37bb23cc89b21564b813efc8e8e6d6e1a251。只读 GitHub 分支比对和本地 Git blob 摘要一致。

## 证书字段

- protocol.json 是求解前的冻结规则。records/freeze.json、locked.json、blind_receipt.json 固定输入、代码和揭盲前输出的摘要及时刻。holdout/B1.json 和 B2.json 是首次封存的原通道。封存脚本使用操作系统熵，一次性生成两份表并拒绝覆盖。复核时应读取已有输入，无须再调 seal.py 或 study。文件摘要未做外部公证。
- scripts/main.py 用显式打包、容量与策略给出精确证书。scripts/score.py 执行按词封存、按问题评分。scripts/blind.py 仅从标准输入读冻结协议和一张通道，用整数代价求相容图的全部极大团，逐团找分母 12 的可行策略，再做集合覆盖动态规划。找到的策略证明可行。连续动作分布下的不可行性来自对手界，与网格无关。未找到策略会报错。盲检是同一作者编写的隔离进程，没有独立人员见证。
- scripts/verify.py 从联合概率重建风险，以逐顶点增量枚举核对极大集合，用直接分数点积复核原证书和盲检见证。scripts/frontier.py 另验第 5 至 6 页的补充风险下界与构造。scripts/implementation.py 验证第 6 至 7 页的确定动作和受限映射。scripts/tables.py 生成 CSV。scripts/certificate.py 汇总独立阅读版 A72_D4_certificate.json。
- inputs/*.json 保存精确条件通道 P_x_given_theta 及评分。行是四个隐字母，列是观测。主表观测 0 至 3 表示 H，4 至 7 表示 L。隐字母和观测内容索引 0 至 3 分别对应 00、01、10、11。给定 m 个观测，词 (i,j) 的序号为 i*m+j。单段只用 i。
- results/main.json、B1.json、B2.json 的 rows 给定观测质量、后验、c、r。checks 按阈值和任务给出 K、alpha、coarse、core_cap、encoding、decoder、audit、family、clique、pair_proofs。encoding[词序号] 只产生一个标签。decoder[标签][位置][问题][动作] 给出概率。主表问题顺序为首位、次位、异或，动作顺序为 0、1、拒答，编号从 0 起。
- family 中 word_mask 的最低位对应 0 号词，decoder 按位置、问题、动作排列。clique 给出超过任何更小预算的互冲突集合。pair_proofs 的 q 是该对共用的问题向量，lower 是对手各半时的最坏风险下界。一个标签内可共享策略的所有集合就是这些极大集合的子集。review/*.json 的 policy_12 需要除以 12。review/theory_a.json 采用原求解器的字段。
- audit 包含 worst_position、worst_mean、prior_mean_excess、prior_mean_raw、prior_refuse_rate、scalar_denominator 和 histogram。直方图只记录该规则下的标量检查。grid 包含分母 1024 的精确量化表、总变差和误差界及独立重算结果。所有判定都用有理数。
- results/summary.csv 有 66 行，含主表、两盲表、量化和其他对照。results/candidate_decisions.csv 按候选分列。posterior_risk.csv、encoding.csv、decoder.csv 可以直接查后验、映射和动作。frontier.csv 与 frontier.json 为揭盲后补充的精确风险曲线。表格软件导入时请将分数列指定为文本，防止解释为日期。
- 只读校验器共检验 355 份极大集合策略、174 份独立算法策略和 18 个主表风险点。日志中的 40232 是含重复验算的标量操作量，不能用作样本量或置信区间分母。
- records/resources.json 记录运行方式及 CPU。主核验和含原求解器的干净复算分别约 2.199、4.078 CPU 秒。均为顺序进程，未运行训练、GPU 或付费任务。可核验身份为一个 Codex 执行任务，没有外部代理或特殊推理档位的独立回执。
- SHA256SUMS 覆盖本包除摘要清单自身外的全部文件。在目录中执行 `sha256sum -c SHA256SUMS` 可验证完整性。scripts/verify.py 同时检查清单。排版源码 report/A72_D4.typ 可选用 Typst 0.15.1、Noto Serif CJK SC、Noto Sans CJK SC、Libertinus Serif 和 DejaVu Sans Mono 重排。scripts/build.py 另需 Python typst 0.15.2 和 PyMuPDF。复算数学证书无需这些排版依赖。

## 适用边界

未获得外部任务的固定风险表与误差、原先的候选容量和可靠状态、可达编码与解码证据。仅当固定任务上存在多于候选容量的两两冲突可达输入，且所有冲突余量严格大于误差界，才可据此排除该容量。要证明某个具体表示可行，还需要实际实现的风险上界。主表的数学查表能力本身不能用于这两项判定。没有新增物理证据前，收束这条筛选路线。

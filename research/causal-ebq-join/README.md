# 一次封存、三次提问：公开归档的联结审计

**结论：这批文件不能还原同根三问率。** 不是 0%，也不能用三个单项分数相乘替代。这里审计的是记录能证明什么，不是模型会不会做。未动原评测、阈值、分支或数据，未读权重、私有样本、盲测输入或隔离真值。没有新拟合、模型推理或 GPU 作业。

[总计划 P0–P4](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/docs/plans/em_llm_true_experimental_plan.md#L10-L21) 要求先封存一次，再问未见的问题，并分别检验供体变更、干扰和物理不可辨识。本包是对 [EBQ 关系证书](https://github.com/20171806011/EM-FloatFormer/blob/b3e8d735e6e319281f60cdd727afa89b9602ce8e/research/causal-ebq-closure/README.md) 的**数据可审计性补充**。这里恰取三问作为检验，不把这个数写回计划，更不是 P2 或 P4 验收。

## 1. 哪些关键信息已经保存，哪些还不够？

固定 `research/stage10-obs-to-operator-v2` 的 `5ea5e506a50150384ed3d11753586011fe3397c3`。只对 [18 条固定文件路径](sources.json) 做逐字节复算，合计 17 个不同的 Git blob，SHA-256 也有 17 个不同值；以下源码链接说明其语义，不执行项目代码。[冻结规则](PREREG.md) 在查看路径和字段后、运行本包脚本前固定，并非对未知数据的盲预测。

| 对象 | 实际能联结的东西 | 不能据此得到的东西 |
|---|---|---|
| [Stage 10 Gate 1](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage10/qwen/run_phase2a_colab.py#L1035-L1072) | 13 臂的字节数及 SHA-256 均符合 [清单](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage10/qwen/gate1_emit_manifest.json)。3,328 行，每臂恰有同一组 256 个不同的 `example_id`；每行恰有它与 `raw_output`。换包有针对供体和原记录的两种评分。 | [改换信号、保留标志或关闭某层](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage10/qwen/run_phase2a_colab.py#L918-L928) 是不同实验臂，不能当作同一物理记录的不同后揭题。每行未带有可审计的跨题封存事件及盲母体映射。原 [FAIL_GATE1](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage10/verdict/qwen_gate1_adjudication.json) 保留。 |
| [V2-J A 冻结统计](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage14_open_signal/v2j_a_guarded_archive/stats/frozen.json) | 13 个有序切片摘要，配对单位只在切片内定义，`i` 与 `i+512`。原 `new_fit_status=NOT_RUN`、0 新拟合、`DIAGNOSTIC_HISTORY_ONLY`、`NO_GO`。 | [原构件](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage14_open_signal/v2j_a_guarded_archive/runner_2c/v2j_associations.py#L21-L28) 的确用过父组和成员，不能说“从未有过父组”。但[整列摘要](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage14_open_signal/v2j_a_guarded_archive/runner_2c/v2j_associations.py#L96-L115) 不是逐项的跨题盲母体键，[统计源码明确限定](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage14_open_signal/v2j_a_guarded_archive/stats/v2j_delta.py#L120-L137)。不能把位置或含目标的摘要喂给模型。 |
| [V2-J C 小宿主 CPU](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage14_open_signal/v2j_c_cpu_cache_fork/README.md#L9-L21) | 1、4、8、16 页各自报告一次根预填；每个页数下有两条分支，次序 1、2、2、1。 | [中间插的纯文本](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage14_open_signal/v2j_c_cpu_cache_fork/host/audit.py#L174-L194) 是串扰对照，不是根上的第三道电磁题。四种页数也不能拼成同根。不是实测 4B。 |
| [V2-J C 独立玩具收据](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage14_open_signal/v2j_c_cache_evidence/receipt/verify_v1.py#L123-L162) | 已经有根 ID、前缀摘要、保留状态和独立重算 ID。样例汇总为 12 个调度根、48 次参考重算、16 个主测位置。 | [AB、BA、A_text_B](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage14_open_signal/v2j_c_cache_evidence/receipt/verify_v1.py#L1-L11) 只有 A、B 两道分支题；T 没有根。范围是 `SYNTHETIC_CONTRACT_ONLY`。 |

其中 `A5_erased.jsonl` 和 `S3_both_gates_off.jsonl` 的输出逐字节相同。它们仍是两个命名实验臂，不是两份独立数据；输出相同也不能证明两种干预机制等价。

其他易混同的键：[核审计的 example_id 和 step](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage10/qwen/model_bridge.py#L455-L475) 标记动态步骤；[SDR 的 pair_id](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage10/sdr/blind_score.py#L383-L397) 可联结真值；[CSI 的预测摘要](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage10/csi/eval_dual.py#L891-L912) 可检验两个端点是否消费相同预测。都不能单独替代三问的同根证据。[禁止若干真值字段](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage10/common/contracts.py#L99-L105) 和[两字段预测行](https://github.com/20171806011/EM-FloatFormer/blob/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage10/qwen/run_phase2a_colab.py#L277-L294) 也不是无信息泄漏的证明。

[机器结果](inventory.json) 中 `historical_eligible_roots` 与 `historical_joint_score` 都是 `null`。这个裁决是本次**固定文件集合**的解释；脚本只在精确文件集合及其指纹吻合时报告它，不是面向任意新归档的自动缺失性分类器。不推断其他文件里必然没有联结，也不把审计空缺说成模型失败。

## 2. 为什么不能靠补齐所有成对统计来恢复？

[完全合成的见证](test_fixture.py)：4 个等权母体，每个各有基准 B、换供体 D、无关干扰 N、不可辨 U 四份输入。每份输入各自只封一次，每根问三个问题，合计 16 根、48 行。B 的二元真值是 010，D 是 101，N 是 010，U 三问均不可辨。U 一律拒答。对母体的两个索引位 `a,b`，B、D、N 都按同一掩码翻转各自真值。

| 构造 | 三位错误掩码 | 每问正确 | 每对都正确 | 三问都正确（B） | 四种输入合计 12 问全对 |
|---|---|---|---|---|---|
| 偶 | `a,b,a XOR b` | 2/4 | 1/4 | 1/4 | 1/4 |
| 奇 | `a,b,1 XOR a XOR b` | 2/4 | 1/4 | 0/4 | 0/4 |

奇方案仅把第三问行号的母体归属换成 `1−a,b`，其余两问不动。输出按不透明行号排序后，两方案的 **48 行字节完全相同**，逐行的角色、题号与真值也完全相同；不同的是私有封存状态与行号的联结。每一方案都可单独由先写入答案三元组、再只读指定坐标的机器实现，不是要求同一个确定机器对同一输入作两种反应。作为有限玩具，输入能区别索引和情形，不推断真实传感器可读性。

脚本直接比对全部 12 个单列和 66 个列对的“回答、真值”联合频数，包括跨角色列对。两边的供体翻转、干扰不变、正确拒答各为 12/12，**方向变化不等于答对**。仅在“等权、三问二元对错、固定所有单列和两列边缘”意义下，4 是最小母体数：逐个枚举母体数 1、2、3、4 时的 8、36、120、330 个无序对错表，前三级无歧义，第四级恰一个边缘签名对应两种三问全中数。[精确输出](fixtures.json) 只适用于合成例子；没有借此重新配对任何实际记录。

## 3. 最小改动：不增预测列，只把两个关系留给独立裁判

1. **试前入册**（`plan`，只在裁判侧）。固定开发集排除键、三道未见物理题、盲母体、每个母体按 B/D/N/U 排列的四个不同输入键和独立真值。干预改变输入，必须**另封新根**。物理不可辨是真值的一种，不是“漏掉答案”。各题和母体均须与排除表不重叠。
2. **现场绑定**（`events`，只在受信监测侧）。按真实顺序登记 `seal(record,seal,state)`；之后才给模型该分支的问题。再登记三次 `ask(seal,question,example_id,before,after)`。前后均指未动的根状态，不是分支生成的可变状态。根 ID 标记一次操作，摘要标记内容，两者不互相替代。每题一次，不能换根、重复、重算冒充、少交或多交。题目正文在提问时可见；题号、行号、分组、干预角色、标签、开发/评测划分都不交给模型。预先生成且互不透义的随机键由独立方绑定；模型输出文本由采集器加行号。
3. **离线联结**。逐行输出仍为 `example_id,raw_output`。本窄版只收 `"0"`、`"1"`、`"ABSTAIN"`，按原样评分。每个入册输入恰一个封存，每个封存恰三次不同问题，每次恰一条输出。缺失、重复、改摘要、跨命名空间键复用、混入字段等为**无效收据**，CLI 退出 2、`score:null`；合法但答错、对可辨题误拒或在不可辨题妄答则是**计分错误**，保留在分母内。31 项无效变体另加一项实质计分负控。

上述是最小的**接口改动建议**，非最少比特定理。给定诚实完整的入册、事件和参考表，两个连接关系足以唯一恢复这个固定面板；第 2 节证明至少不能把联结完全丢掉而只留未绑定行与成对频数。实测需另行冻结问题语义、真实母体独立性、盲化、干预方向和质量、物理不可辨性、无旁路及运行时采证。脚本不能从不同 ID 证明这些事实，也检测不了先窥题再伪造顺序、未记录的重算、把真值编码进不透明字符串等行为。键只做格式和集合检查；演示键可由固定输入算出，不应用作实际盲键。试前 `plan` 及采集时 `events/emit` 的摘要必须在**独立可信**渠道留底；允许同一提交者事后替换所有文件及摘要，校验就失去证明力。

## 4. 复跑

v2 保持原入册范围、原归档清单、[基线盘点](inventory.json) 字节和科学结论不变。首版漏掉两类坏输入：极大十进制指数可能使程序异常退出，孤立 CR 可能被当成一行结束。现在 JSONL 只认 LF 或 CRLF 且末行必须换行；孤立 CR 禁止。两例均先重算摘要再跑真实 CLI，分别以 `INVALID_DECIMAL` 和 `BARE_CR`、退出码 2、`score:null` 拒绝，正常 CRLF 与 LF 同分。

Python 3.10+ 标准库、Bash、GNU coreutils。脚本不联网，不导入项目代码，不扫描其他数据。

```bash
bash verify.sh --fixture                   # 合成表、穷举、负控；不复核归档
bash verify.sh --archive /path/to/snapshot # 以上 + 原始 18 条路径 + 临时坏副本
```

第二条的参数是保留 `research/...` 相对路径及原始字节（包括 CRLF）的固定提交副本。只需 [sources.json](sources.json) 列明的文件；不随包附带。脚本按 Git blob ID 固定后再解码，比较 [inventory.json](inventory.json) 中的 SHA-256 和摘要统计。缺文件、错版本、行尾变动均不能当成通过。原始文件没有写入操作。

[可执行样例](test_fixture.py) 中 `build → pack → expected` 明确了 JSON 的完整字段、顺序和合成留底方式。直接 CLI 是 `python3 -I -B audit.py --join PLAN.json EVENTS.json EMIT.jsonl ANCHORS.json`；`ANCHORS` 恰含 `plan,events,emit` 三个原始字节 SHA-256。样例在临时目录分别实跑两种合法情况与一次错绑。这里做的是离线记录与有限反例核验，不是 Lean 核验、硬件实测或给真实宿主的许可。

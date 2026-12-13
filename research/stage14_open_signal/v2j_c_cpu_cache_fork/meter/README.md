# V2-J C｜标准 Colab 网页的独立资源准入审计

2026-12-13 UTC · 仅公开资料与本机模拟。**NO_LAUNCH：无法验证独立止损和可信计量。** 15 CU 是单次必要 Stage A 的累计建议值，不是硬上限，也不是每个代理、每个步骤各 15 CU。合理超出建议值本身不否决；未授权充值、换服务、开第二个实例或追加实验。

本次没有访问私人账户、网页会话或凭据，没有运行 Colab CLI、调用 Colab 服务接口、开启运行时、测试 GPU 或读取未揭盲样本。此审计耗用 0 CU；**账户当前状态未知**，并非“实测活动数为零”。没有发现符合条件的公开保障，不等于证明任何账户绝不可能提供此功能。

## 证据，按来源区分

- [Google Colab FAQ：运行时与资源限制](https://research.google.com/colaboratory/faq.html) 说明删除运行时的请求可能失败，且受次数限制；资源可用性、闲置超时和 VM 寿命随情况变化。多种订阅可能向同一余额按不同周期发放 CU。不能从两次余额差直接认定单任务耗用。
- [Google 对 Pro+ 的说明](https://developers.google.com/workspace/admin/reseller/v1/how-tos/products) 列出关页后仍可后台执行，最长可达 24 小时。产品层的执行时长描述不是可为本任务设定的计费止点，也不表明当前账户属于该档。
- [官方 notebook 的 unassign() 实现](https://github.com/googlecolab/colabtools/blob/81d5a71bddf4f010f55a65bc4cf120cb98c1e336/google/colab/runtime.py#L15-L38) 是请求后端解除分配，可抛出错误。若第一单元还没运行、内核被杀或后端不可达，不能仅靠 finally 或同一 VM 上的看门狗。关闭标签页、终止训练进程、请求解绑、确定计费停止是四件不同的事。
- [官方计量说明](https://github.com/googlecolab/google-colab-cli/blob/646c7c7ab442820f7e83a37baaeaf547d1d1ad3f/docs/04_automation_and_utility.md#L175-L182) 的当前费率是账户所有已分配 VM 的合计，不是某个新 L4 的未来锁价。[公开规格字段](https://developers.google.com/colab/api/reference/mcp/tools_list/list_runtime_specs) 仅列类型、设备、形状和资格；[运行时字段](https://developers.google.com/colab/api/reference/rest/v1beta/runtimes) 没有本任务可设的计费期限，连接凭证失效也不表示 VM 被释放。[会话与实例语义](https://developers.google.com/colab/api/reference/mcp) 显式区分关闭内核与关闭实例。这些文档是旁证，不是授权、实际网页读数或调用建议。
- [已固定的项目设计](https://github.com/20171806011/EM-FloatFormer/blob/c6f97f0b75eb95e6854ab09ccb8432da3a66ad92/research/stage14_open_signal/results_phase2_v2/astra_v2h_zero_gpu_audit.md#L260-L273)、[启动器](https://github.com/20171806011/EM-FloatFormer/blob/c6f97f0b75eb95e6854ab09ccb8432da3a66ad92/research/stage14_open_signal/launch_colab_phase2_v2h_stage_a.py#L135-L245) 和 [FSM](https://github.com/20171806011/EM-FloatFormer/blob/c6f97f0b75eb95e6854ab09ccb8432da3a66ad92/research/stage14_open_signal/phase2_v2h_prereg_manifest.py#L192-L253) 依赖另行提供的可信监督器和专属计量。旧入口写死 15 CU，又使用 CLI，不能直接当本次网页控制器。不能伪造监督器回执，亦不能把旧设计的其他阶段预算当授权。旧 [通用 helper](https://github.com/20171806011/EM-FloatFormer/blob/c6f97f0b75eb95e6854ab09ccb8432da3a66ad92/research/stage14_open_signal/colab_utils.py#L399-L459) 的子串检验会把 10.00/hr 匹配成 0.00/hr；Stage A 外层另有严格匹配，网页移植不能只抄 helper。

## 需要满足的条件（审计推断，不是已实现的线上机制）

1. 首次请求分配前，冻结单次 Stage A 任务、唯一账户、同一条耐久台账和明确的绝对停止时刻。外部控制应先于请求生效，能覆盖应答丢失、初始化超时、客户端与内核同时死亡、连接丢失，且不能靠它们续命或重置止点。没有可信的最迟停止计费时间就不连接。不把全账户余额耗尽当止损。
2. 核对新鲜的、完整的相关实例和会话清单为空、合计费率为零、可用余额充足、无充值路径；阻止并发或取得可区分本任务的可信流水。核对自首次扣费开始有效的实际费率或保守上界、额外费用、费率变更与时间取整。任何缺失不填零，也不拿旧费率猜算。若只能连接后读数，首笔暴露也必须受控。
3. 执行中仅允许一个新实例，同一身份，单张 L4，原生 BF16 另行实检。首分配前开始计时，覆盖准备、上传、A1、A2、回传、停机至实际停止扣费。任何未知、超时、掉线或漂移即停止继续发算，启动本任务的独立回收；不动其他实例，不因丢失回包而重开。账户出现新分配时持有待核状态，不擅自清理他人任务。
4. 成功与失败都需要实际释放回执、最新完整清单为空、合计费率为零及最终 CU 对账。账户增发、过期、并发、遥测滞后和显示精度必须可解释；缺一项均保留原始证据，记为 STOP_PENDING_ZERO，不得声称已结清或开启下一轮。未分配时状态是 NO_LAUNCH，不冒充结清。

## 可重算的条件式

旧代码的三个最少预留窗口串联为 840 + (900 + 180) + (1800 + 180) = **3,900 秒**。这只是按旧协议构造的计划参考，不是测得的总时长或服务端上限。若实际有从分配前起算、受独立控制的工作窗 W，额外停机、遥测、计费取整余量分别为 S、L、Q，R 为全窗保守 CU/小时费率，则无其他固定费用时：

    新增预留 = R × (W + S + L + Q) / 3600
    项目累计上界 = 已结算 + 未结算上界 + 新增预留

若当前余额已扣除已结算且未扣待结算，仅用“未结算上界 + 新增预留”与当前余额比较。不得重复扣减。费用上界与可用余额不是同一概念；有钱不等于授权。对偏离建议值的情形报告预计幅度、单次必要性和可执行止点，不能把任意超额视作合理。

## 离线复核

    sha256sum -c SHA256SUMS
    python3 -I -S -B replay.py | cmp - replay.json

Python 3.12 标准库；51 项断言，包含恰好与超过建议值、精度临界点、伪零、重复实例、首次应答丢失、独立停止失效、时钟回拨、未结清等。脚本只做**虚构输入的算术与状态反例**，不验证证明来源，不接收真实账户数据，不提供授权入口、守卫或启动能力。所有测试数字均非 Colab 报价。即使测试全部通过，实际判定仍为 NO_LAUNCH。

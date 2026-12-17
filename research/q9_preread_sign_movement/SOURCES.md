# 源与时点审计

| 资料（固定版本） | 独立性早期依据 | 此次用途或不采用原因 |
|---|---|---|
| [Intel 5300 成对审计](https://github.com/20171806011/EM-FloatFormer/tree/36e6c1cc20b10c47d6d9930053cb42368968b9ad/research/dec05_paired_evidence_updates) | 26 个后续包来自一份录制，每包 29 个重叠排序面板 | 不把包/窗拆开当独立部署；不再推导三等级验收。 |
| [WiAR change forecast](https://github.com/20171806011/EM-FloatFormer/tree/c3758239daec47a7836c9de3c127ac28c746b143/research/dec05_wiar_change)；[WiAR gain ceiling](https://github.com/20171806011/EM-FloatFormer/tree/73697caf9f2bf0154e03b9872c55fc0501f19625/research/dec05_wiar_gain_ceiling)；[WiAR shaped update](https://github.com/20171806011/EM-FloatFormer/tree/f29375cb9487c0f6182da27cdebdd99614a0a79c/research/dec06_wiar_shaped_update) | 有不同 RAR 档名/轨迹，尚未核证是否不同硬件、采集日期与信道设置；项目结论明确不按档内所有轨迹作独立会话 | 前者预测排序答案变不变，不是有益与否；后一项需要多原始包重新评估。已有摘要不足重建前缀到有符号损益的逐例隔离。未下载大档。 |
| [Stage9A CTTC 路由协议](https://github.com/20171806011/EM-FloatFormer/blob/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/ROUTING_PROTOCOL.md)；[CTTC 叉真值核对](https://github.com/20171806011/EM-FloatFormer/tree/8b205edd030d7b460b3a2bed5423306e77e9858f/research/dec09_cttc_crossed_truth) | 9 份录制已有会话标签，但原主比较同会话拟合；循环共享发射序列，不当作独立采集 | 可做一导频 minus→plus 的等预算替换（旧档两臂仍需共同载荷终判）；公开小归档只有两道候选导频的两套评分，不包含对**同一组三问**可核验的“保留旧、不新增导频”评分，不能偷换为从不更新。CTTC 附带锚点尚非独立严格预先对齐。 |
| [Stage 10 verdict](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage10/README.md) | 三类不同射频采集任务但不是同一政策的三个交换环境 | 各实验输入和目标不同；已报告的似然保护、复数 L2 和时序门，不等于同一次真实追加锚的两题全对增益。34 字节后半和更新标志在后窗揭晓前不可偷看。 |
| [POWDER 两日期预注册重放](https://github.com/20171806011/EM-FloatFormer/tree/b25328e273cf09754103d1a74e96e969bef73548/research/dec09_powder_registered_replay) | 两个物理采集日期与不同哈希的完整父记录，前缀选择确实早于后缀 | 已有强的隔离参照，但目标是对单个目标/单另一个源的平方误差，不是两题同一次追加锚下的全部正确；无需为凑样本重新跑。 |
| [MovementAAL UCI](https://doi.org/10.24432/C5761H)；[Dec 7 后见门](https://github.com/20171806011/EM-FloatFormer/tree/ec190ccee45556cfdb59fc421078efd372449e74/research/dec07_panel_gate_replay) | 原作者明示三组不同办公室房间配对、走廊及锚点布置；严格用三个原标签整部署分离，新/旧评分同一轨迹 | 约 210 KB，可以完整小样验收，适合比较真正的额外一扇已测锚窗 vs 不读；新任务是见候选前预测组符号，不是再跑 Dec 7 见候选后接受门。已被项目用过，不能称新采集或第一次接触该数据。 |

固定来源可追踪，但已公开的软件与数据不可能在同一库中成为真正独立的未来采集。部署重复、接收机更替、预先锁好的联合真值参考仍需要之后补测。

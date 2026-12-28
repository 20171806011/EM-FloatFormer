# EM-FloatFormer 研究补编 · 2026 年 12 月 26–28 日

从“已经保存了哪些信息”到“新问题出现后还要读多少”，本辑汇集有限记忆、选择性补读、接收器设计与跨设备迁移的研究稿及复核材料。

| 研究入口 | 核心问题 | 本次收录 |
|---|---|---|
| [一次补读](readout/README.md) | 先选帧，再确定损失函数，会损失多少？ | 32 篇研究稿、1 份算术核对、2 份复核 |
| [接收模型与泛化](astra/README.md) | 模型需要保留哪些证据，哪些可以在查询后重算？ | 8 份正式回传、4 份回传中断时留存的独立稿件 |
| [有限观测与记忆](theory/README.md) | 如何界定识别、校准、遗忘与拒答的极限？ | 7 条研究线，12 轮交稿、6 轮完整稿待核，另附 1 份未终审的修订稿 |
| [M01 逆向调参](inverse/README.md) | 给定性能指标，能否反算出可用的参数？ | 论文、离线计算页和复核包 |
| [跨设备迁移](transfer/README.md) | 怎样区分协议与硬件差异，避免重复使用同一采集？ | 研究提案、采集审计与复算程序 |

## 12 月 28 日补交的两篇研究稿

- [A12 · 接收机扩展何时有效？](astra/A12/paper.md) 研究训练、模型存储、计算和物理观测的联合误差界，并提出同等导频能量下可以检验的布局切换预测。
- [T04 第二轮 · 新协议与新设备的可辨识性](theory/T04-R002.md) 比较协议共用设备混合权重与分别混合的实验，补充第一轮结论的适用条件。

两篇均按研究稿收录，未另行组织独立复核。

## 读者须知

本目录保留研究原稿的论证和适用条件。文中“已证”等表述由作者给出。文件校验只确认版本和内容完整性。 本辑包含 AI 辅助研究稿。数值例、离线仿真和实测数据的适用范围以各稿件的条件为准。留存稿可供审阅，尚未获得完整交付确认。

1. 阅读 [C04、C05、C25、C28、C33](readout/README.md) 前先查看编校说明。两份独立复核只覆盖各自列明的问题。
2. [T07 第五轮](theory/T07-R005.md) 的三符号高噪声证明有未排除的等号情形。七条研究线按轮次保留，读者可比较后续修订。
3. [原稿与公开稿对照](provenance.json) 记录文件摘要和编校操作。页面来源的原始摘要取自导出的 Markdown。[SHA256SUMS](SHA256SUMS) 覆盖本目录中除清单自身之外的每个文件。下载复核包后，先查看包内说明和数据依赖。

## 已有公开工作

- [R304-L2 已保存的六份阶段成果，2026 年 12 月 28 日](https://github.com/20171806011/EM-FloatFormer/tree/5d844b352ed9a471013bef2c45040c1ed20d9b15/research/r304-l2-recovered-checkpoint)
- [G01 至 G08、理论 A 续稿与 R304-L 复核](../dec27-completed-math-results/README.md)
- [理论 A](../theory-a-minimum-memory/README_zh.md) · [理论 B](../theory-b-active-information/README-zh.md) · [A72](../a72-finite-memory-diagnostic/A72_D4/README_zh.md) · [B73](../b73-finite-information-diagnostic/README-zh.md)
- [直接物理推理 P1 至 P8](https://github.com/20171806011/EM-FloatFormer/blob/117d32bc70220c310c1f4e181d58378e24aa4aef/papers/direct-physical-reasoning/README.md) · [R304-L 原始研究](https://github.com/20171806011/EM-FloatFormer/tree/905ac39660e4e84551db6d3dcb843f8dc625849b/research/r304-l-local-readability)

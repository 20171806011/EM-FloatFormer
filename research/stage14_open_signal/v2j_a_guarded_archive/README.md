# Phase 2 V2-J A｜受限 CPU 准入与归档回放

**首个实测结论：Linux 未通过历史数值准入。** 在同一官方 CPU Torch 版本、四份归档权重 SHA-256 均匹配且两项正交性检查通过后，Linux 重新构造的基底 U 在逐字节比对时不同。守卫在这一处停止。没有运行 35 项计划拟合中的任何一项，也没有运行后续 13 片比对或独立母组验证。此处不判断差异来自符号、舍入或其他因素，也不放宽门槛。

| 项目 | 结果 |
|---|---|
| Windows 历史 U SHA-256 | `ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea` |
| Linux 实测 U SHA-256 | `3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac` |
| 一次性只读准入 | 退出 1；0/35 拟合、0/44,800 更新 |
| 单进程资源回执 | RLIMIT_AS 硬／软 2,999,984,128 B；实测虚拟地址峰值 1,177,915,392 B，峰值 RSS 564,600,832 B |
| 支出与范围 | 未启用 GPU、Modal 或 Colab 运行时；0 CU；B/C 未启动；未选臂 |

Linux 的地址空间限制不是 Windows Job Object 提交内存。另有一次生产形状的合成守卫测试，验证了限制与真实张量路径，但不算历史拟合或宿主结果。V2-I 仍保持 `DIAGNOSTIC_HISTORY_ONLY`、`NO_GO`。复用旧数据的任何统计也不算独立确证。未访问独立留存题，未放行 Phase 3A。

## 离线复核入口

1. 前序的[历史回放和输入预检](https://github.com/20171806011/EM-FloatFormer/tree/c6f97f0b75eb95e6854ab09ccb8432da3a66ad92/research/stage14_open_signal/v2j_archive_replay)是控制对照。当前算术与源码仍以 `1619bded35762e98aa66f8712908e0dc6be211cf` 为基线。
2. [runner_2c](runner_2c/README.md) 是完成两审、两挑战和终审的 Windows 离线候选。47 项测试，原 S3 的 11 个失败单元可重放；不代表 Windows 实机通过。
3. [Linux R5](linux_r5/ADMISSION_STATUS.md) 使用冻结的 [runner_2r](runner_2r/README.md) 作计算基底，不能换用 2C 目录。31 项离线测试与合成／失败回执校验通过。真实准入的失败保留为[公开摘要](linux_r5/admission_negative.json)，本包不包含任何实测得分或运行许可。
4. [统计](stats/README.md) 的 15 项测试通过，冻结表逐字节复现。它只读 Windows 原格式，不为 Linux 的历史准入或未执行拟合评分。若未来另行获准产生完整 Windows 结果，必须先通过运行器验收，再让统计器读取**同一只读快照、同一 SHA-256**。文件名原子发布不构成跨文件事务。

根端终审在新目录重组并复跑上述 93 项离线测试。当前归档仅含经核验的代码、清单、派生摘要和文档；不包含权重、私人输入、正式运行许可、任一历史原始 JSON 的重复副本或完整私下执行日志。

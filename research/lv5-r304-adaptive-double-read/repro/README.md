# 复算档案与来源

[研究索引](../README.md) · [复算指南](../REPRODUCE.md) · [独立主稿](../MANUSCRIPT.md)

原恢复包保存于 2026 年 12 月 19 日 19:43 UTC，压缩包为 1,704,663 字节，SHA-256 为 `211a1eda55bfef1f10464e81e7a5ba7aa805f24c653f54379a579e407a743858`。本目录直接提供其中的技术内容。原 207 项中，206 项按原始字节保留，提案去掉任务分派和交付文字，保留模型、证明、技术路线及附录。压缩包本身未作为二进制副本提交。原包清单见 [recovery.tsv](../records/recovery.tsv)。仓库文件的当前摘要见 [SHA256SUMS](../SHA256SUMS)。

| 路径 | 说明 |
|---|---|
| [original](original) | 原始提案的技术部分和随附 `r304_check.py`。仅这份检查器来自提案。|
| [audit](audit) | 独立交点、固定 k、局部熵界及原程序日志。补入 [DOUBLE.md](audit/DOUBLE.md) 和 [double.py](audit/double.py)，另有增补 1 的两份同目录程序。|
| [inequality](inequality) | 单侧放宽反例、互读结构、星图、原始数表和探索脚本。另补入 [paired_extra.md](inequality/paired_extra.md)。|
| [search](search) | 早期枚举、搜索器、候选、整数证书和计算日志。`seven.log` 为历史中间进度，另补入 [seven-full.log](search/seven-full.log) 和摘要程序。|
| [EMF_R304_Research.md](EMF_R304_Research.md) 与 [STATUS.md](STATUS.md) | 当时的研究草稿和进度记录。最终结果以[主稿](../MANUSCRIPT.md)和[增补索引](../README.md)为准。|
| [snapshot.py](snapshot.py) | 原有的归档程序，按当时的非递归白名单扫描，写入前要建立 `checkpoints` 目录。它不覆盖后续全部增补，也不是本仓库的完整清单生成器。|
| `sNN`、`sNN-MM` | 编号增补对应的独立脚本和见证。跨篇共享依赖放在同一个目录，避免混用同名不同版的核验器。|
| [examples](examples) 与 [checkpoint](checkpoint) | 另附的双向反例搜索和恢复点脚本，有限或局部结果不作为全局结论。|

早期 `.out`、`.tbl`、`.jsonl`、`.log` 都是文本。部分保留的是试算输出、候选权重或阶段性失败，只有对应推导及检查器明确引用的项才构成证据。所有结果均限于 R304 的理论模型。

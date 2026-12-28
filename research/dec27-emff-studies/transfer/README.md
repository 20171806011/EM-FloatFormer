# 跨设备迁移与数据划分

[研究提案](proposal.md) · [元数据汇总](audit.json) · [89 条去标识采集记录](capture-audit.csv) · [总目录](../README.md)

相同的采集可能同时出现在历史训练集和后续测试集里。先按母采集去重，再分别检查协议、硬件和采样率。这里的结果描述数据组成，无法单独证明模型利用了哪一种特征。

CSV 保留每条采集的统计量，删除原始标识，用硬件组号保留组内关系。组号只在此表内有效。汇总文件还涉及训练集，不能仅用这张表复原全部计数。

- [verify.py](verify.py) 可用 `python -B verify.py --math-only` 复算六个条件的有限路径。带上 `--root` 和 Qwen3.5-4B-EM 项目目录可另做元数据核对，需原版 v3 和 v4 NPZ 文件。
- [replay.py](replay.py) 的第一个参数为受信任的 Qwen3.5-4B-EM 本地项目目录。加 `--replay` 可再建抽样流，依赖该项目相应的 Python 环境及数据。此处未附原波形及权重。

配套的 [G01 至 G08 有限模型研究](../../dec27-completed-math-results/README.md) 已另行归档。

# Stage 9A · 一份旧波形能否为后来的问题选对补测窗？

三套录制共提供 **5,046 条留出旧观测**。题号在缓存产生后揭示，每题只能读取一个候选导频。435 MHz OFDM 上，一位共享缓存超过从训练集选出的固定窗 1.67 个百分点，在逐题选取测试集最优固定窗的描述性上界下低 0.83 个百分点。Pluto 的两个窗都能正确判定全部所测比特。不同录制能够检验的路由效应明显不同。[综合报告](REPORT.md)

| 内容 | 推导、实验、边界 | 可复算的结果 |
| --- | --- | --- |
| 公共相位、复导频、任意共享位宽 | [数学证明](THEORY.md) · [Lean 形式化范围](LEAN.md) | [连续积分与精确枚举](results/theory.json) · [内核公理清单](results/lean.json) |
| 三库路由与同题交换 | [录制、训练划分、四项归因](ROUTING.md) | [逐题六格计数](routing_results.json) · [独立有理数复核](results/attribution.json) |
| 原始 I/Q 发现、同步与解调 | [接收机与真值](SYNC.md) | [逐事件和墙钟](results/sync.json) |
| 未知参考的盲判别 | [天然样本、受控白化与匹配后子群](REFERENCES.md) | [原始面板](reference_results.json) · [保留时段检查](reference_reserve_results.json) |
| 冲突后重锁及迁移 | [状态版本、检测与误差口径](RECOVERY.md) | [逐 TTI、会话与迁移方向](results/recovery.json) |
| 4B、9B、27B 接口 | [两阶段输入与评分](HOST.md) | [公开缓存](routing_host.json) · [独立裁判](routing_truth.json) · [CPU 查表回放](results/host_smoke.json) |

## 从干净检出复现

准备 Python 3.11 或以上、NumPy、SciPy、scikit-learn、Git，以及可通过 `lean` 调用的 Lean 4.36.0。实跑依赖版本见综合报告。按 [原始录制说明](DATA.md) 布置数据。冷启动程序从临时目录运行，只复制脚本与必要的公开校准常量，结果从原始输入重建。旧接收器从两项固定 Git 对象读取。若使用浅克隆，可在仓库根目录按下列命令补入对象。

```sh
git fetch origin 1887aee6de9649bc0dd8a4f05fe3c4542f3f6d77 5f88a5be984493bcb6aa164d84253b6f29876eef
cd research/stage9a
python audit.py
python cold_replay.py DATA_ROOT
```

每次重放比较全部计数、预测、收益和裁判输出。同步的加载时间、算法时间、归一化时间与速度比随机器负载变化。逐项核验命令见分报告。根目录的 [文件校验和](SHA256SUMS) 覆盖本研究发布的源码、协议、结果、报告及核验脚本。

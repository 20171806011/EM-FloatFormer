# R5 真实输入准入｜首处不符即停止

**本次结果：未准入，0/35 次历史拟合，0/44,800 次历史更新。** 这不是一份训练结果，也不是对 C25 优劣的新证据。保留 `NO_GO`。未发放或消耗拟合许可；不重试、不改容差、不变换 U 来凑摘要，不开展其他路线。

|顺序|已核实状态|
|---|---|
|输入与执行条件|固定 HEAD `1619bded35762e98aa66f8712908e0dc6be211cf` 的 46 个来源/归档路径匹配，受控跟踪树干净。4/4 个检查点的 SHA-256 与旧记录一致。|
|原生 Linux 限制|单个 CPU 工作进程，父进程独立放行；RLIMIT_AS 软、硬均为 2,999,984,128 字节。真实输入准入最后观测 VmPeak 1,177,915,392 字节，wait4 峰值 RSS 564,600,832 字节；两者指标不同。|
|零更新准入|冻结检查点与正交性门通过，下一项 **U 的实际字节摘要不相等**。工作进程退出码 1，保留 `INCOMPLETE`，未产生 `admission_only.json`。|
|未到达|未继续 β 逐项核对、13 片重新生成和重合字段核对、116/92 启动一致性、训练、评估或新结果统计。不能把未到达写成失败或成功。|

- 历史 U SHA-256：`ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea`
- 本次 U SHA-256：`3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac`

**何以文件一致而此门仍需独立核验？** [固定来源的 orthogonal_u](https://github.com/20171806011/EM-FloatFormer/blob/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal/phase2_relational_encoder.py#L974-L979) 在 FP32 上执行 QR、对角符号处理和矩阵乘法；[bases](https://github.com/20171806011/EM-FloatFormer/blob/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal/phase2_v2_116tok_cpu_ablation.py#L95-L98) 取计算出的投影基，[tensor_hash](https://github.com/20171806011/EM-FloatFormer/blob/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal/phase2_v2e_interference_cpu_audit.py#L150-L151) 按连续张量原始字节取 SHA-256。`linux_compute.py::prepare` 要求相同的旧摘要。文件摘要、正交性门、派生张量逐字节相等是三项不同的条件。

现有证据只确定派生 U 未能逐字节复现，不能从哈希差异判断变化大小、涉及的元素、具体触发原因或任务影响。不得将其解释为检查点损坏、硬件错误、算法失效或仅有微小舍入差。

`admission_negative.json` 是对私有未完成件及失败回执所作的最小归档摘要，保留关联 SHA-256，不附原始权重、许可、运行路径或日志。另见 `offline_evidence.json`，其中较高峰值和一次优化器更新属于**另一份独立的合成压力测试**，没有产生历史拟合。Windows 2R 未修改；Windows 2C 是独立的静态候选，不替代这次 Linux 记录。

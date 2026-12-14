# Qwen3.5‑4B 官方权重 CPU 诊断（与 Stage A 分开）

**实测到 3 个官方 BF16 权重张量的 CPU 运算；没有完整解码器或端到端文本结果。**

基线：原始 E1 @ `a2b8275261bcd1a21ff82aaa61138845f6618e8a`，工程整合 @ `969b7ffff4eea018c6c10800fa933219fba0123c`。模型只认 [Qwen 官方固定 revision](https://huggingface.co/Qwen/Qwen3.5-4B/tree/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a)。没有训练、优化、Fresh、GPU、Colab、账户或新运行时。

## 不能走普通 723 参数加载

[实际预检](preflight.json)：未找到 11 个文件齐备的已授权目录。CPU 预检 4,945,231,872 B 可用，低于被冻结的 17,179,869,184 B；工作文件系统 9,731,756,032 B 可用，不足 9,342,816,694 B 文件与 1,610,612,736 B 保留空间的合计。既有 E1 整片哈希不是本机模型材料；不重新下载两整片，不以 meta 架构代替实载。

## 区分三个层级

- 传输与来源：固定配置 3,161 B SHA-256 = `ddc63e1c717afa86c865bb5e01313d89d72bb53b97ad4a8a03ba8510c0621670`。初次在官方配置的相对跳转处停，修正后读实物并通过 SHA；第一次权重读因 CDN 域不在白名单而停止。另只读官方起始响应的路由域，确认 `us.aws.cdn.hf.co`；不导出预签名 URL。
- 边缘算子：`probe.py` 只验证三个确切官方 BF16 张量的独立 SHA 和实际 CPU 运算（Layer 0 卷积、Layer 0 Δ 门投影、Layer 3 K 投影）。用公开确定性输入实际执行，3/3 源摘要与既有全片锚点一致，运算前后部署字节均与源相同，BF16 输出全部有限且非零。真实权重合计 5,472,256 B，含配置 5,475,417 B，含重定向正文实收 5,479,223 B；进程峰值 RSS 385,458,176 B。卷积为 pinned Transformers 的 CPU 参考核，不是优化设备核。详见 [实测正例](leaf-receipt-official-host.json)。没有 1 个完整解码层、整词表投影、端到端文本、真实射频或 G2。
- 未来流式文本：`plan.py` 从固定两头部、整片回执和 MTP 清单推导出**仅文本**的 426 项 / 8,411,510,272 B，128 个互不重叠区间，单段最多 128 MiB。另有 297 个视觉键和 15 个 MTP 原始键，均不取实物，不计作消费。文本 378 BF16、48 F32，BF16 舍入逐项比对独立整数 RNE。词嵌入和输出共用原物 1,271,398,400 B；任一解码器最大 225,848,000 B，二者最大共驻 1,497,246,400 B。方案不发起全分片下载。只有全部 32 个实际层、最终归一化、同一个已验证 BF16 参数对象的 Embedding/LM Head、全词表有限 logits 串成完整链时，才能说“32 层真实文本 CPU 前向”。仍不是 723 项全量加载、视觉、原 G2、p1 AB/BA 或 Stage A 通过。

大跨度路径还没有代表性吞吐：1 MiB HTTPS 206 用 23.75 s；4 MiB 探针在 302 后连接超时；最终 5 MiB K 投影请求用 28.49 s（含重定向和握手）。这些耗时是下载实测，不是模型算子时延或大区间吞吐估计。不能从小范围推算 8.4 GB 可在承诺资源内完成。`stream_text.py` 保留工程候选，但两个模式均锁在**缺少经复核的资格回执 SHA**；提供任意 JSON 不足以开跑。若有新的实测吞吐和授权，才可在同机高于 4 GiB 的可用 RAM、持续高于 2 GiB、3 GiB RSS 测量守卫、1.5 GiB 磁盘保留、单并行 HTTP、300 CPU 秒和 3,600 秒墙钟的约束下重审。运行过程守卫是本地诊断边界，不是独立云计费保证，不应接到 Colab 或生产入口。

## 离线复核

```bash
set -eu
# E1_DIR 与 STREAM_DIR 都只是已锁定的小 JSON 源证据，无权重下载。
python3 -I -B -S plan.py "$E1_DIR" "$STREAM_DIR" /approved/workdir
python3 -B -S audit.py "$E1_DIR" "$STREAM_DIR" leaf-receipt.json
python3 -B -S audit.py "$E1_DIR" "$STREAM_DIR" leaf-receipt-repaired.json
python3 -B -S audit.py "$E1_DIR" "$STREAM_DIR" leaf-receipt-official-host.json | cmp - official-receipt-audit.json
python3 -B -S test_plan.py "$E1_DIR" "$STREAM_DIR" leaf-receipt.json
```

测试只查规划、实际停点与伪造成功声明拒绝。平台数值会随前后任务变化；不要覆写这些观察。源回执无 OCI/GPU 指标。封闭的流式候选不是权重出站指引；它没有存储完整原始权重、账户、签名 URL 或私人输入。

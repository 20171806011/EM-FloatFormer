# 从 CPU 构件到一次真实 L4 烟测：目前仍 NO_LAUNCH

此目录是对 [网页只读预检](https://github.com/20171806011/EM-FloatFormer/tree/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage14_open_signal/v2j_c_colab_dry_run) 第 03 项技术缺口的局部补证，不会把该预检改成启动器。旧 `host/run.py native` 使用合成 ABI，未绑定后续 O/N 的双基线与全程双兄弟守卫。旧 [V2-H](https://github.com/20171806011/EM-FloatFormer/blob/51d194876ac71d5f1c89833770cd68c8719ac413/research/stage14_open_signal/phase2_v2h_smoke.py) A2 的单问、重编码与 A1 的优化步骤也不是本轮执行方案。不要直接使用这些入口替代 C。

## 已核对的非权重物料

* [Qwen/Qwen3.5-4B](https://huggingface.co/Qwen/Qwen3.5-4B/tree/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a) 固定 revision `851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`。沿用父包原始锁；公开 config 的已存字节复核，另取原锁仅有 Git 对象号的 7 个非 LFS 文件逐项核长度与 Git blob；tokenizer.json 取 12,807,982 字节实物与官方 LFS SHA-256 比较。9 个文件共 22,988,598 B。按 V2-H 的相对路径排序，逐项连接 UTF-8 文件名、零字节及 32 字节 SHA-256 再取 SHA-256，得 `d7f9ba0ac35765754232776356555c59f131b2cc18b066f75c7bfed2c5a4082d`。可由 [本轮独立整树锁](qwen.complete.lock.json) 检查候选目录，不以待测快照自报值作参考。
* 两个权重分片合计 **预期** 9,319,828,096 B，**预期**树 `7994e2ce610498f348969984fe0fff04cca7c20dd8491d54967036115e9cae28` 来自原 LFS 清单，未下载、未核权重实物，不是加载证明。按 [preflight.json](preflight.json)，snapshot、wheel 实测及设备字段为 null，不是 0。
* [tokens.json](tokens.json) 是实际本地 Qwen3_5Tokenizer 的结果。纯文 Read the signal. 长 4，A = Which burst was stronger? 长 5，B = What was the relative phase between the two bursts? 长 10。强制续答依次使用带前导空格的 ` one` 与 ` two`，ID 799、1330。不使用聊天模板、BOS、特殊分隔或采样。仅用作与内容无关的固定续答，不拿它作正确答案。这些 ID 没有进入薄模型；不把公开分词实测混成宿主推理。
* [wheels.candidate.json](wheels.candidate.json) 为单一目标 CPython 3.12.16 / Linux x86_64 manylinux_2_28 / CUDA 13.0 的候选依赖清单。依据 [PyTorch cu130 索引](https://download.pytorch.org/whl/cu130/torch/) 的 torch 2.14.1+cu130 cp312 元数据及 [PyPI 官方 JSON](https://docs.pypi.org/api/json/) 的版本、文件 SHA-256 与 Requires-Dist，固定 Transformers 5.24.0、fla-core/flash-linear-attention 0.6.1、tokenizers 0.23.3 等。按平台与 extras 过滤后 60 个目标 wheel 名和 SHA，86 条活动依赖字符串，含 cuda-toolkit 13.0.3 的指定 extras；不能将 CUDA 子包一律换成最新版本。已核已列边的约束、可达性与标签；尚须核 60 份实物及各 wheel 内 METADATA 的实际活动边、系统/驱动/工具链、加载后版本及代码路径。元数据可闭合不等于二进制可用；notebook 预装环境也不一定是该目标。**不是安装指令**。

完全离线的只读复核（材料必须预先独立取得，各目录平铺、无额外文件、无链接，未授权的目录不要读取）：

```sh
# 不需要任何实际材料
python3 -I -B -S provenance.py
# 使用锁定 CPU 依赖和仅 9 个公开文件的目录
python3.12 -I -B provenance.py --deps --config-only "$CONFIG"
python3.12 -I -B token_replay.py "$CONFIG"
# 下行未执行；须另行有获准物料。快照目录名必须是固定 revision
python3.12 -I -B provenance.py --deps --snapshot "$SNAPSHOT" --wheelhouse "$WHEELS"
```

## 独立协调方需要的顺序（不是自动执行授权）

1. **分配前**：唯一排程、无并发可信清单和零费率、余额/费率上界、可归属账本、外部独立强停的绑定凭证。强停须覆盖首个请求响应丢失、浏览器断网、内核死亡、回收失败与最迟停止扣费。15 CU 是整次建议，不是系统已强制封顶；预算放宽不产生计费证据。缺任何必要项即不连接。此包不提供监控、账号、授权、自动分配、安装、停止或清算接口。
2. **解封前置不是本任务**。只用获准、在原地独立验真的真实前端；严禁上传/复制私有物料到外部。父包 `bound_local.InProcessC25` 需要历史 stage14b、global_recon_only 的独立来源，原 G2 代码和全前端参数摘要、U、β、正交性与冻结标志。先在获准同一进程用独立合成测试样本检查 full/power_only/metadata_only 逐档与原 G2 对象逐字节一致。调用者需在正式信号前固化 W 与页序、前端来源、所有参数及冻结缓冲，诊断样本和正式一次编码分别立账。Linux 与历史 U 的治理不由本包决定；若未过原准入或物料不在获准同一环境，禁止以合成 QR/U 或移送私有权重绕过。仅临时使用 116×2560 接口，非候选选择。
3. 若上述条件将来齐备，唯一授权的既有 Colab Web 运行时内须再验单 L4 SM89（21–24 GiB，总量以实际报告为准），可用显存至少 18 GiB，CUDA 13.0，原生 BF16 非模拟，禁 TF32、BF16 降精度累积、卸载、量化、未审查可选 causal_conv1d。使用精确已验目录，local_files_only、trust_remote_code=False、token=False、safetensors，拒绝缺失、多余、形状不符，所有宿主参数已冻结 BF16 且在同一 GPU。核原生 SDPA 与 DeltaNet 的实际分派/回退、整段/分块/单步轨迹，不能仅靠包名；CPU 参考核不充数。原锁 32 层，8 个全注意力层（0 起 3,7,…,31）每个 K/V [1,4,T,256] BF16，24 个线性层各 conv [1,8192,4] BF16、recurrent [1,32,128,128] FP32。单份稠密填充逻辑值 51,904,512 + 32,768 T B，四档仅页根 53.125/64/78.5/107.5 MiB，不是含模型、克隆、分配器和 W 反向激活的显存估计。
4. 受审执行器须将上述证据和 [Paired](paired.py) 接入**同一**时间线，而非手拼互不对应的报告。先验证设备和所有真实维度，记录输入/软件摘要与核路径；再在各操作前后重验外层截止/计量，异常即停。按 README 的 26 基线和控制、1/4/8/16 档，每档仅一次信号编码、独立 R/R′/S 与双问 AB/BA/ATB、N 重算和原 W-only。每阶段开始、每题/每次故障、每档 **W 前和 W 后**原子落摘要、首个失败及未执行计数，记录同步耗时、分配峰和保留峰、全程序列测量；分开冷启动与复用成本。当前构件只记一次调用与 CPU 指标，完整串行 fixture 在 W 前未单独落盘；实际测量不得照搬其落盘粒度。保留原 O/N 区分，数值策略无正式验收时如实标未评。禁止拓展到宿主训练、其他卡或后续阶段。
5. 即便异常退出也要保留首失效记录，外层独立回收、核零及最终账本，不自动重试。没有这些证据不得报告已完成。将来真实运行仅导出审过的最小汇总，绝不原样导出对象、激活、真实原始轨迹或账户数据。本目录的两份详细跟踪只含合成 CPU 数据。


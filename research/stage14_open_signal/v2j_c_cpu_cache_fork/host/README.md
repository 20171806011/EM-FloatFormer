# V2-J C｜Stage A 宿主工程烟测（A2 子集）

**real_4b=false；synthetic_ABI=true；C 未验收。** 此包的实测来自 CPU、小型随机模型和合成 I/Q。没有启动 Colab、使用 GPU、下载 Qwen 权重、读取私有前端权重、训练宿主或使用真实 RF。没有触碰保留面板。不能据此宣称 4B 接通、精度合格、P0/P1/P2、推理能力或感知提升。

## 实测结果

原生 Transformers 5.24.0 的 `Qwen3_5ForConditionalGeneration` 类，随机初始化 3,608,464 参数；3 个线性注意力层加 1 个全注意力层，保留宽度 2560、缩小头数、头维、FFN 和词表。CPU 参考实现，不是 CUDA FLA。测试入口固定种子 613、单线程、PyTorch 2.14.1+cpu。106 次模型前向，不含事后诊断和故障注入。

* 原文本、无 I/Q 与全暗（无有效样本，载荷 NaN/Inf）各四步，输入、位置、掩码、logits、所选 token、全部缓存字节及游标一致。全暗不是观测到全零信号，后者仍占位置。
* 每档先编码一次；两问按 A→B 及 B→A 各用独立深拷贝，中间插入无关文本请求。拷贝后查逐层对象、字典和张量存储不相交；前后重验根；同一路径逐字节一致。问后一步增量解码。另用原前缀加后缀独立整段重算（新缓存及无缓存）。第三个 token 前固定使用增量路径上选出的同一 token 做对照，不比较自由发散序列。
* 16 个问后/解码位置中，**14 个 logits 逐字节一致，16 个 argmax 相同，14 个满足参考前二名间距 > 两倍逐坐标最大误差**。其余两个位置仅观察到 argmax 相同，不据此断言稳健。
* 每档另用同一可微前缀，不建缓存，最后 logits 平方均值反向一次。仅 W（2560×17、无偏置、FP32）有非零有限梯度；无优化器，基座与前端参数/持久缓冲哈希前后相同。
* power-only、metadata-only 和 sham 各一对合成双生输入；移除相位、测量 RMS 或全部波形信息的对应切口位于相关投影前，三组均未调用 C25 或 W，包、两步 logits 和缓存相同。全输入正对照包与缓存不同。只作连通性检查，**并非**旧版每组 16 对筛选；没有执行 A1 训练或重做候选选择。
* 19 项离线测试，包括伪造 32 层缓存拓扑的末层故障。模拟 32 层并非运行 32 层的模型。

| 页数 | 前缀长度 | 小模型根缓存逻辑字节 | W 梯度 L2 | 主测增量对重算的最大 logit 相对 L2 |
|---:|---:|---:|---:|---:|
|1|116|19,456|132.6222|0.0299177068|
|4|464|64,000|121.0941|0|
|8|928|123,392|76.2843|0|
|16|1856|242,176|57.2671|0|

单次延迟查 `cpu.json → measurements.profiles` 的 encode、ebq.prefill、paths.*.costs、backward_cost；无 GPU 的字段为 null。日志不代表稳定基准。假定 4B 有 8 层 4×256 K/V (BF16) 和 24 层 8192×4 卷积 (BF16)、32×128×128 递归状态 (FP32)，**仅理论逻辑缓存**为 51,904,512 + 32,768 n 字节。以上四档为 53.125/64/78.5/107.5 MiB；不含模型、复制、临时激活和分配器，绝非 L4 实测。

## 2.99% 的定位与边界

例子为 1 页第二问。BF16 末端最大绝对差 0.078125，相对 L2 0.0299177068；参考 top-2 间距仅 0.0625，故相同 argmax=90 不是充分的稳健性证明。固定已舍入的模型、前缀和 token，升到 FP32 计算，差异为 0.0000210852。比较度量均在 FP32 计算。整段重复、同分块独立构根不共享、同分块双克隆、token ID 与嵌入、整段有缓存与无缓存均相同。第 0 层第一次观测差在 Gated DeltaNet 的 FP32 衰减 g，Q/K/V、β 一致。将整段重算 g 回填至分块路径（全部、仅前缀、仅后缀）差异均不消失；改为回填该层 DeltaNet 核输出后末端 logits 逐字节相同。支持此例对计算分块敏感，不能归因于 g 本身、证明所有缓存正确或外推给原生 4B。`partition.json` 的干预是事后定位，未用于替换主结果。

**阈值**：旧仓 A1 的 h_rel=0.01 针对另一种隐表示，不能用于此 A2 比较。第一次跨分块实验前代码设置本地诊断线，未做项目预注册：logits 相对 L2≤1/32、cos≥0.999、峰差/RMS≤0.5 且 argmax 相同；状态逐张量相对 L2≤1/16、cos≥0.998、峰差/RMS≤1。参考 RMS<2⁻¹⁶ 时幅值项改为峰差≤2⁻¹⁶。BF16 正常值就近舍入单位为 2⁻⁸，前两条相对线取其 8、16 倍是启发式报警尺度；状态受分块递推、近零值和误差传播影响，单个舍入单位不是端到端界。余弦限制方向、峰差限制局部异常，避免只看平均。不是误差定理或合格阈值；JSON 中 passed 仅是本地检查。相同计算路径、旁路、切口、根不变性均坚持零差异。

## 重放

无需网络即可读出封存结果：
```sh
sha256sum -c SHA256SUMS
python -B verify.py
```
重做计算需独立 Linux x86-64 / Python 3.12 环境。先从官方 PyTorch CPU 仓安装锁定 CPU wheel，再用 PyPI 补齐 requirements-cpu.lock；无须 Qwen 权重。可在有网的准备机安装，测试自身不联网。
```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install --index-url https://download.pytorch.org/whl/cpu torch==2.14.1+cpu
.venv/bin/python -m pip install -r requirements-cpu.lock
PYTHON=.venv/bin/python bash replay.sh
```
输出进新的临时子目录，不覆写封存结果。CPU 内核或平台不同可能改变低位；不要把另一台机器输出暗改为这里的数字。校验器会检查主追踪与定位实验使用同一前缀、同一组 logits。

## 原生执行的前提（未运行）

脚本没有分配、登录、下载、支付、计费或关机功能。只有协调方确认获准的单一 Colab Web L4 会话、预留资源、计费监测、退出/回收方案、批准的本地模型快照和软件完整性后，才可在该会话的独立运行环境中调用。15 CU 是建议预算，非脚本能保证的上限。不得重复启动、切卡、改成训练或推断账单。仅运行一次；失败保留 INCOMPLETE_STOP。已有目录不可复用作输出文件。
```sh
python -B run.py native --provisioned-l4-smoke-only --snapshot /path/to/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a --output native_observations.json
```
只有显式 native 模式才会检查设备与加载**已准备好的**本地公开模型。要求严格单卡 NVIDIA L4 sm_89、原生 BF16、CUDA 13.0、非降精度累积、无 TF32、无 offload。跟随项目的 SDPA、torch 2.14.1+cu130、Transformers 5.24.0、FLA 双包 0.6.1；不引入可选 causal-conv1d。按 `qwen.lock.json` 核验核心 wheel 的 SHA256，再用版本检查和 Transformers 全源码树哈希复查。GPU 依赖闭包尚未在 Colab 实测。需要足够 CPU 内存暂存 BF16 模型，GPU 可用内存启动门为 18 GiB；不是峰值保障。原生每步记录同步时延和分配/保留峰值；监控与自动回收必须在脚本外。
  
本地快照须只含 `qwen.lock.json.files` 列出的 11 个文件。索引来自官方 Qwen/Qwen3.5-4B 的不可变版本。两个分片共 9,319,828,096 字节；分片与 tokenizer.json 以官方 LFS SHA256 锁定，config.json 已对照 Git 对象核验 SHA256；其余非 LFS 文件以 Git blob ID 和长度锁定，运行时另记录 SHA256。没有从待测模型反推期望的权重哈希。本机只取得公开元数据和小配置，**没有核验权重实体，也没有得到旧 A2 所需独立 tokenizer_config 整树 SHA256**；不得伪称旧版 `smoke_a2` 已获准。原生模式仍仅用 synthetic ABI。

## C25 路由与来源

固定项目 [51d1948](https://github.com/20171806011/EM-FloatFormer/tree/51d194876ac71d5f1c89833770cd68c8719ac413/research/stage14_open_signal)，已核对总计划、`phase2_v2h_smoke.py`、历史 CPU 结果、G2 适配器、F/H/I 变体。历史 A2 实际是 CausalToyHost，非 4B。公开 V2F_VARIANTS[1] 即 v2f_ext_c_g025 (C25)。`public.lock.json` 的三份原文件按 Git blob 校验；`public/c25.py` 只取 V2F116Frontend 之前、移除两个未用的前端导入，每次核验与原文一致。V2E 历史 SHA 的差异仅来自 CRLF/LF。

默认用原公开 C25 物理草图与公开 QR 特征代码，在种子生成的未训练 QR/U 基底合成 92+24 行，FP32 投影及 17 维结构坐标只触及后 24，最后一次转 BF16。无问题坐标。与冻结前端的 92 行等价**尚未**验证；ABI 仅支持整页有效或整页不可见，不将任意局部缺口当作已覆盖场景。

若以后在**同一已授权进程**已有来源独立核验的 full、power_only、metadata_only 三个原 G2 对象，可用 `bound_local.InProcessC25` 验证适配器代码、两项来源摘要、U、β、正交性、全前端参数摘要、C25 变体、冻结标志。须先以 16 页合成样本调用 `parity_before_use(adapters, fixture)` 检查 1/4/8/16 页原对象输出逐字节一致，再在同进程将对象交给 `Audit`。没有默认启用或授权自动路径，不读取私有权重文件、不传出参数、输入或激活。对象自报摘要不能代替受信加载器独立核验，跨机器浮点差也必须阻断而非静默降级。仅测试了错误对象被拒；正向私有前端路径仍未验证。

模型依据：[官方模型](https://huggingface.co/Qwen/Qwen3.5-4B/tree/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a)、[Transformers 5.24.0](https://pypi.org/project/transformers/5.24.0/)。本包不含模型、私有数据、用户凭据或账户信息。


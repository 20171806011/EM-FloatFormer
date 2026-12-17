# V2-J C｜加载信息清洁，不等于原始权重接口完整

**离线复核：NO_LAUNCH，C 未评，本次 0 CU。** 这是一条真宿主准入检查，不是另一个薄模型实验。未取或加载权重，未读私有输入，未创建运行时，未接触账户、网页会话、Colab CLI、GPU 或计费接口。不把未查的费率、余额、会话数写成零。材料来自已经留存的公开源；本次没有实时查询服务。

## 两个独立的核验盲点

来源：[Qwen/Qwen3.5-4B 固定树](https://huggingface.co/Qwen/Qwen3.5-4B/tree/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a)；[模型元数据](https://huggingface.co/api/models/Qwen/Qwen3.5-4B/revision/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a)；[原索引](https://huggingface.co/Qwen/Qwen3.5-4B/blob/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a/model.safetensors.index.json)。固定 revision `851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`。使用此前缓存的公开 API 文档，整份当时的 SHA-256 为 `0a1a76bdd401b78a15fc04c75322300f822dafc13465bfd3baed53d286dd3f04`。下载次数等字段会变化，复核仅比模型 ID、revision 和 `safetensors` 字段。

**一、文件精度和推理精度不能混写。** 留存公开记录为 BF16 4,659,861,248 个元素、F32 3,840 个；总计 4,659,865,088 个。按此计的 9,319,737,856 B 恰等于索引声明的张量载荷，若按全 BF16 算会少 7,680 B。两分片预期文件字节 5,329,398,688 + 3,990,429,408 = 9,319,828,096，比载荷另多 90,240 B。仅凭长度差不认定头部已通过实检。

**反例：** 24 个线性层里，每层 `norm.weight` 长 128，`A_log`、`dt_bias` 长度各 32，三者的索引项都指向第二分片。假设每层的该 norm 加上另两者任选其一是 F32，其余 BF16，那么 $24(128+32)=3840$。这种计数下有 $2^{24}$ 种不同分配，连各分片中增加的张量载荷都相同。维度来自固定代码 `Qwen3_5GatedDeltaNet` 和配置。**只反驳“用元素数和分片归属认定精度位置”**，不主张实际就是其中之一，更不主张不同分配会有相同文件 SHA。原生 BF16 运行目标与混合精度源文件不矛盾。

**二、加载器报告不是逐键消费证明。** 固定 [Transformers 5.24.0 wheel](https://files.pythonhosted.org/packages/a4/6c/0a5b01b84e605e811f25d091262f199894c0839dcd7f2a289254cf7a16a7/transformers-5.24.0-py3-none-any.whl)，候选 SHA-256 `ff5ebedf9359f94bb63772b6380eba6e7104d010cbbb2cb82c788817ea7486f6`。本轮核本地 2,912 份 Python 源文件树，未验证 CUDA 环境 wheel 实物。原始索引 738 键：语言 426、视觉 297、`mtp.` 15。分片各 87、651 键。

- `models/qwen3_5/modeling_qwen3_5.py` 第 912–919、1735–1736 行：条件生成类继承 `^mtp.*` 意外键过滤规则，并声明 `lm_head.weight` 绑定 `model.language_model.embed_tokens.weight`。不能因索引少一个独立输出头就报缺失。
- `modeling_utils.py` 第 4447、4485、4631、4925–4957 行：普通加载路径在返回 `output_loading_info` 之前调整意外键。若这 15 项在意外键集里，过滤后无法单靠该集识别。静态负控把 `mtp.fc.weight` 替换为不存在的 `mtp_not_in_index.weight`，宽松前缀过滤后键集不变；原始精确集合可抓到。没有改动任何真实索引或调用加载器。
- [原宿主入口](https://github.com/20171806011/EM-FloatFormer/blob/256c70c31c20b4e453e61893a8c18b7523dd00f8/research/stage14_open_signal/v2j_c_cpu_cache_fork/host/run.py) 另有整文件哈希，不能从这项负控推断它会接受被篡改的快照。区别是**归档身份**与**运行时采用哪些张量**。目前不能认定实际漏载、误转、文件损坏或已验证消费了 723 项。

**需要的实物证据：** 先按原锁验证整个快照和两个分片，再逐一核对每个 safetensors 头部的键、归属、形状、dtype 与字节区段；跨片无重名漏项。记录未清理的加载差异，逐键追踪到宿主参数、绑定别名或独立批准的明确排除清单，不用 `^mtp.*` 代替逐键核准。若 15 个 MTP 条目被排除而未事先核准，不可自行放宽原门。对源 F32→部署 dtype 给出逐张量转换及加载后冻结比对，另验输出头绑定、设备和实际执行核。权重参数 dtype 与 FP32 递归缓存不是一件事。

## 与旧 C 的接口及未执行项

[父包 v2j_c_paired_cpu](https://github.com/20171806011/EM-FloatFormer/tree/91b87df1ce95dfec2bc5c19771fb9b2bf19ace23/research/stage14_open_signal/v2j_c_paired_cpu) 本地 `SHA256SUMS` 摘要 `2ec396f9860aee94addb4a15b17a31b4e36af90c86080809180d6059e7f7d05f`。9 份非权重文件 22,988,598 B 已重核；60 份 wheel、86 条要求只核候选图，未验证原生 wheel、驱动、FLA/SDPA 路径。旧入口即使选择 native 仍构造 `Packet()` 和 `Audit`；`InProcessC25` 及 `Paired` 是分立构件。原 G2 源码有 SHA-256 `0c0a8e9138bf2f9d17412b5a374d28d27ef380e87fb009eccb73c2fef33e608c` 的本地副本，源码相符不证明历史 U、β、正交性、权重、冻结状态及 1/4/8/16 页逐档同字节。这些以及在同一受审进程中绑定真实前端与宿主均未核过，未移送私有物料。

可复用但尚不能算真宿主通过：

1. 稠密 batch 1，1/4/8/16 页每档信号前端一次，根长 $T=116p$，不加模板与分隔。普通问题 A、B 分别为 5、10 个 token，预定回喂 ID 799、1330；两枝均从根位置起，掩码到当前可见长度，未回喂的选择不增加游标。[回执](receipt.json)列每题三个检查点和单根逻辑字节。32 层 64 槽：8 层各 K/V 为 BF16，24 层各 conv 为 BF16、recurrent 为 FP32。$51,904,512+32,768T$ B 只是一份逻辑负载，不是显存上界。
2. 分开检验同分块复现与跨分块数值。每题从空状态独立 R、R′，再单枝 S；AB、BA、A→纯文→B 各自一次根预填并同时克隆两枝。逐步核对根、未读与已完成兄弟的所有权、内容、KV 长度、递归状态、掩码和位置。另从空状态整段重算及无缓存重算，不凭同分块无污染就宣布跨分块数值一致。固定续答不替代自由生成，后者在共同上下文首处分叉单列。候选 N′ 非正式门。保留纯文/无 IQ/全暗绕过、有效全零非绕过、power_only/metadata_only/sham 双生输入及 full 正控，W 独立无缓存反向和前后冻结，零优化。
3. 只重算了已有**合成**回执，未新跑模型。8 页 A 固定位置全部有间隔证明，但自由第三个选择为 18 对 22。16 页串行 W 前向内存失败与另起进程的独立重放仍分列。真实执行器须在每次 W 前后分别持久化；不能用单档补齐串行，也不能用薄模型轨迹认证本次 4B。

[计量审计](https://github.com/20171806011/EM-FloatFormer/tree/256c70c31c20b4e453e61893a8c18b7523dd00f8/research/stage14_open_signal/v2j_c_cpu_cache_fork/meter)与[网页静态检查](https://github.com/20171806011/EM-FloatFormer/tree/5ea5e506a50150384ed3d11753586011fe3397c3/research/stage14_open_signal/v2j_c_colab_dry_run)仍不提供首笔起适用的费率上界、独占可归属的流水、完整起止核零或独立于掉线、内核死亡和释放失败的最迟停止扣费凭据。按先前留存的 [Colab FAQ](https://research.google.com/colaboratory/faq.html) 与[固定版 unassign 实现](https://github.com/googlecolab/colabtools/blob/81d5a71bddf4f010f55a65bc4cf120cb98c1e336/google/colab/runtime.py#L15-L38)，请求解除分配不等于确认到时停费。15 CU 是建议值，不是上述保障。未发现合格证据不等于断言服务永远不具备。**不连接试价。**

## 复核命令

Python 3.12.16；本目录的静态脚本只用标准库。第一条回算留存数字和反例，第二条还需独立取得的公开非权重文件、公开 API JSON、已锁 Transformers 源目录和父包。两种方式均实跑并逐字节相同，不会加载模型或联网。`--sources` 另核精确索引、三个同分片向量组、依赖图条目数、分词计划、源码树、绑定与过滤路径。

```sh
set -eo pipefail
sha256sum -c SHA256SUMS
python3 -I -B -S inspect_public.py | cmp - receipt.json
python3 -I -B -S inspect_public.py --sources "$PUBLIC_CONFIG" "$HF_METADATA" "$TRANSFORMERS_SRC" "$PAIRED" | cmp - receipt.json
```

另对四个旧目录分别运行 `sha256sum -c SHA256SUMS`，以下命令全部相符（依赖核对使用已有 CPU 解释器和 packaging）：

```sh
(cd "$PAIRED"; python3 -I -B -S verify.py | cmp - summary.json)
(cd "$PAIRED"; python3 -I -B provenance.py --deps --config-only "$PUBLIC_CONFIG" | cmp - preflight.json)
(cd "$METER"; python3 -I -B -S replay.py | cmp - replay.json)
(cd "$WEB"; python3 -I -B -S verify_static.py)
rc=0; (cd "$WEB"; python3 -I -B -S preflight.py) || rc=$?; test "$rc" -eq 78
```

旧计量仅 51 个离线断言；旧网页 9 个 Markdown 单元、0 代码、20 个变异拒绝，预检明确退出 78。命令成功只表示资料可复核。

# E1｜4B 快照核验、原始差异与 CPU 小模型

**不是 4B 宿主通过。** 固定公开配置和原始头部已实核，完整宿主只在 meta 设备核对结构。执行了两种随机合成小模型的本地分片加载和 CPU 前向。未做真实 4B 推理、训练、GPU、计费或 C 验收。没有在本包保存张量、登录数据或临时下载链接。

## 实测与边界

- 模型 [Qwen/Qwen3.5-4B](https://huggingface.co/Qwen/Qwen3.5-4B/tree/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a)。沿用 [上游快照锁](https://github.com/20171806011/EM-FloatFormer/blob/f28fdab10cb3302443b2ade5ad7f3abe882ba2da/research/stage14_open_signal/v2j_c_paired_cpu/qwen.complete.lock.json)，字节未改；锁中关于当时未下载的说明属于上游。对照 [原索引审查](https://github.com/20171806011/EM-FloatFormer/blob/b01c2c7f77690303e7a69a6f6250c1a16714f682/research/stage14_open_signal/v2j_c_raw_index_review/README.md)。本次重核九个非权重文件 22,988,598 B。索引 738 项，语言 426、视觉 297、MTP 15；分片 87/651。程序从模型配置生成名称与维度，另用完整映射摘要锁定每个键的归属。
- 两个公开 HTTPS 206 响应分别为 0–11167 和 0–79071（含端点）。[原始取段回执](header_ranges.json) 的 SHA-256 包括 8 字节小端长度和带空格填充的 ASCII JSON；[头 1](header1.json)、[头 2](header2.json) 仅保留 JSON，尾空格分别为 4、6 个，不能重排或追加换行。脚本复原长度前缀，逐键验证字节区段连续、无重叠、长度精确、末端恰达声明文件长度。两头合计 90,240 B；**仅这些取段不能证明整片 SHA 或实物加载**。
- [头部核验](headers.receipt.json)：F32 是 24 个线性层各自的 A_log (32) 和 norm.weight (128)，共 48 张量、3,840 元素，全在第二片。dt_bias 是 BF16。其余 690 张量共 4,659,861,248 个 BF16 元素。合计载荷 9,319,737,856 B。用交换 A_log / dt_bias 的负控验证只看元素总数会漏检。源 dtype 不是缓存 dtype。
- [meta 核验](meta.receipt.json)：固定 Transformers 5.24.0 的 Qwen3_5ForConditionalGeneration 产生 724 个参数名、723 个独立参数，lm_head.weight 与 model.language_model.embed_tokens.weight 是同一对象。宿主结构 4,539,265,536 元素；其余 MTP 120,599,552 元素。meta 无实际权重。
- [决策记录](mtp_candidate.json)：项目所有者委托本次 MTP 判断。对不调用 generate、辅助模型或推测路径的普通 forward，仅允许列出的 15 个 BF16 原键缺席。先核对 11 文件及两个原始头部，再核加载前后差异、无其他意外项、无量化或卸载、绑头、设备、全冻结和逐张量转换。任何一步缺证即停；不是前缀白名单，也不等于放行 GPU。
- [32 层薄模型](tiny.receipt.json) 和 [4 层 E2 形状](tiny-e2.receipt.json)：分别合成 462、91 个原始项，两个临时 safetensors 分片。分别有 447、76 项逐字节对上冻结 BF16 参数。其中 3 项刻意用非精确 F32 值（含一个 dt_bias，**不是**真实源分布），用独立整数就近舍偶核验。前者 9,956,656 参数、词表 97；后者词表 2048。二者均绑定输出，不能以此替代旧未绑头基准。
- 定点观察加载器两个函数的 Python 入口和返回，不修改类或过滤规则。两个合成运行在 finalize 前均为 missing = 仅输出头、unexpected = 精确 15 项；绑头后 missing 清空，过滤后公开报告也全空。另查公开报告不含的 conversion_errors、skipped_pp_keys。前向前后参数及缓冲摘要一致、无梯度、logits 有限。CPU 使用参考核，不是 GPU 内核证据。只有边界摘要，不证明两次观测之间绝无暂态写入。

## 离线复跑

在本目录执行，或以绝对路径调用脚本。CPython 3.12.16；前两条仅标准库。T 是已核的 CPU Python（torch 2.14.1+cpu、numpy 2.3.5、Transformers 5.24.0、safetensors 0.8.0）；PUBLIC 为仅含九个已锁公开文件的平铺目录。小模型在独立进程运行，禁止并用 profiler；只创建临时合成文件。

```sh
set -eo pipefail
python3 -I -B -S e1_validate.py --headers | cmp - headers.receipt.json
python3 -I -B -S test_e1.py --static
python3 -I -B -S e1_validate.py --public "$PUBLIC"
"$T" -I -B e1_validate.py --meta "$PUBLIC" | cmp - meta.receipt.json
"$T" -I -B e1_validate.py --tiny | cmp - tiny.receipt.json
"$T" -I -B e1_validate.py --tiny-e2 | cmp - tiny-e2.receipt.json
"$T" -I -B test_e1.py
```

--tiny-ledger 再输出逐键源、区段、转换和部署摘要。源端与运行端使用分块比较，真实加载不使用合成策略或合成输入摘要。15 个回归测试中 8 个是标准库测试；其余 7 个验证真实 Transformers 类的小模型、缺失的原始信息、同值未绑定、存储别名、篡改、转换、冻结和辅助路径拒绝。

另有两个**未在此执行的完整目录入口**：--snapshot "$SNAPSHOT" 只核原地 11 个文件，--load-cpu "$SNAPSHOT" 才尝试普通 CPU 前向，要求 Linux、至少 16 GiB 可用内存估计及单独获准的同一快照；估计不是峰值保证。目录末级必须为固定 revision，拒绝软硬链接、额外文件、重复 JSON 键和不一致的尺寸或 SHA。输入应为受控只读快照；文件身份复查不能替代操作系统的写隔离。失败返回非零，受控拒绝为 78。直接读取完整文件仍须在获准环境内进行；本包不自动下载。

# C-LINUX-G2-CPU-v1：把真实 G2 接到原绑定路径，但不改生产门

[预冻结](PREFREEZE.md)针对的是可重复的 Linux CPU 工程参考。它在原地验证固定原代码和真实原检查点，实际运行原 `e3.frontend.bind_original`，并且在新专用 `Bound.InProcessC25` 对象上保留父版 `before_W`、`forward`。**不是**此前只调用 G2 并手拼带 W 的结果，也**不是**正式 Stage A、4B 或 GPU 证据。原历史 Windows 阈值、摘要和入口全未改。

## 冻结后证据

- 三个正宗原 G2 对象都实读相同两份核准的历史文件，2/2 全 SHA 与既有锁一致，40 个源码文件、52 个父交付文件按原清单验真。条件生成器没有加载。对本次 CPU 真正执行的 Torch C 扩展、CPU 核库及解释器另取实物摘要，不能替代将来审计完整原生 wheel 与驱动。
- 仅此独立 Linux 参考接受事先固定的 `3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac`。前后共 6 次原 `bound.check` 均拒绝这些对象，原历史 Windows 锁仍为 `ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea`。实测正交残差与 β 保留原判据，未改 QR、代数、精度、顺序或基底。
- 以 Python 帧观察原 `orthogonal_u` 的调用，记录**该次**实际用到的 q_perp、raw_u_weight、QR 的 Q/R、R 对角、列符号、校正 Q、实际返回值及 G2 实际缓冲的摘要和布局。在两个冷进程独立构造，不用一个进程的对象或 U 向另一个移送。不从摘要判断跨平台误差、首个不同算子或 Windows 等价性。同一原正交函数的当前稳定结果依然不是历史 U。另与 [已公开的 A2 Linux 取证](https://github.com/20171806011/EM-FloatFormer/blob/36f4b5a93e40e9df96e95db9e083abde9941d343/research/stage14_open_signal/v2j_a2_cpu_continuous/basis/trace_linux.json)逐阶段复核，Torch 2.12.1+cpu 记录和本次 2.14.1+cpu 的 9 个摘要/形状/步幅/偏移在每模式皆一致，见 [复核](A2_MATCH.json)。这不是 Windows 观测或任意平台可交换性。
- 只有 `full→full`、`power_only→power_only`、`metadata_only→meta_only` 三种内外模式允许，严格本机 CPU，三真实对象连各自 W 先冻结。新 W 是无别名 FP32 独立复制，固定 613；只检反向，不更新。在真实对象上验证篡改 U、错模式、活动非有限值、W 数值/冻结篡改、对象别名、错误设备要求均不能冒充通过。
- 1/4/8/16 页 × 3 模式在实际绑定器里 **12/12 BF16 字节相同**；监测每侧真实全模式编码四次、独立 W 调用四次，cut 则零。缺失、全暗（包括遮蔽非有限样本）不进入编码；可见全零产生完整前缀。每档主输入只编码一次、两 control twins 不同输入但同输出、full twins 正控不同。主前缀 116p 槽。
- 每页各一次完整前缀的纯 CPU 反向，所有 W 梯度位均与独立解析式一致。每页的 BF16 输出在关系槽取和，FP32 的 W 行导数是每页 (12,8,8,8,24,24,24)（索引 3/4/5/6/7/14/16），其余为零；乘页数，重复 2560 行。每档 17,920 个非零梯度项，无其它梯度，参数及缓冲持续在检查点保持冻结，全程 0 更新。这个解析实验只有前端图，不拿它代替真实 4B W 反向。
- [失败记录](REPAIRS.md)保留第一次测试未完成及其原因。后续确认以两次冷进程独立运行的完全相同摘要为准。记录不包含任何检查点字节、波形、输出激活或真实账户信息。

## 在授权的同一 CPU 机器复跑

```sh
sha256sum -c SHA256SUMS
python3.12 -I -B -S test_policy.py
python3.12 -I -B -S replay.py --python "$T" --a-package "$A" \
  --project-src "$PROJECT_SRC" --prior "$PRIOR" --cache "$CACHE" \
  --parent-host "$PARENT_HOST" --scipy-wheel "$SCIPY_WHEEL" --out "$NEW"
cmp "$NEW/cold-1/receipt.json" CPU.json
cmp "$NEW/cold-2/receipt.json" CPU.json
cmp "$NEW/summary.json" REPLAY.json
# 可选：独立取得上文已公开的 A2 Linux JSON 后离线对照
python3.12 -I -B -S prior_compare.py --a2-trace "$A2_TRACE" | cmp - A2_MATCH.json
```

T 是已核同款 Python 3.12.16 CPU 环境；A 为原 Stage A 输入补证，其他路径同 A。所有路径绝对，NEW 必须不存在。两个子进程各用新 cwd/HOME/TMP，独立读锁、重构原对象和真实绑定，不并发。禁止把受控本地私有缓存复制到外部。每次 CPU 诊断 2,999,984,128 B 进程地址上限，无网络、外部材料或 GPU。两次 receipt 不含耗时或目录名，适合比较字节。可选 `--thin` 运行单页随机薄 Qwen 补充对照，必须另立证据，不替代真实 4B。它不改变默认复跑或此处 CPU 结论。

**仍缺**：生产历史 U 原字节及跨机证据，或独立审批且分别签署新的 C 基准；真实同机 4B 装载消费、L4、外层独立计量与实际执行。获得本地诊断结果不自动放行。 

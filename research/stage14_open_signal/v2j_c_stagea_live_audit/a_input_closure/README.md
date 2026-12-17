# Stage A 输入闭合｜历史 G2 原物核验

**BLOCKED / NO_LAUNCH。** 这是 [a2b82752](https://github.com/20171806011/EM-FloatFormer/commit/a2b8275261bcd1a21ff82aaa61138845f6618e8a) 拟执行任务的独立补证，不修改原入口、门槛、固定分支或历史摘要。本次没有创建会话、触达计费、执行 GPU 或实际加载 4B；C 未评。只保留审查摘要，不包含私有输入、权重、激活、输出指纹、机器路径或账户。

## 确认与阻塞

1. 原 stage14b / global_recon_only 两文件共 31,053,776 B，原地按旧锁实测全文件 SHA-256，二者完全匹配。在同一 CPU 解释器用未经修改的原 G2 构造器分别载入原检查点构造 full、power_only 和 metadata_only。核对受审父包 52 个文件及早期仓库清单固定的全部 40 个源文件（其中 38 个 stage14 文件）；G2 文件摘要 0c0a8e… 。使用 torch 2.14.1+cpu 同款配置、4/1 线程与 2,999,984,128 B 虚拟地址上限，反序列化固定 weights_only。随机 W 固定本轮种子、源对象整体冻结；W 和其余参数、缓冲的字节在观察边界未变。没有把本次 W 声称为某一次未留存的历史随机实现。
2. 三对象 C25 全前端参数摘要均等于原锁 8b1cb813…，β=0.6570129990577698 精确，正交误差 6.526153129016166e−7 < 1e−4。**U 实物仍为原 Linux 3f454bffa090…，并非历史 ab776b5f4bae…**。原绑定入口在三模式均拒绝 projection identity；[A2 的旧阴性](https://github.com/20171806011/EM-FloatFormer/tree/36f4b5a93e40e9df96e95db9e083abde9941d343/research/stage14_open_signal) 不改。两套字节不同且各自的数值条件可能通过，不据此给跨平台差值、首个不同算子或影响下结论。
3. 另一个独立的接口缺口：G2 外层 metadata_only 被内层规范为 meta_only，但原绑定把内外拼写直接相等作为条件。原真实对象可观察到该差；不是替换 U 的依据。未来原始三适配器须先全体同设备，包括每个原 W；父包仅移动封装后的前端和新 W，不会移动原适配器额外持有的 W。在当前机器只实测 CPU 上移到 CPU 的字节稳定性，不声称跨设备稳定。
4. [本体诊断](G2.cpu.observed.json) 在拒绝之后仅运行原 G2 的普通前端和独立拼接（原 V2F 层 + 锁定公开 structural(v) 与 W），**不是** InProcessC25 被放行。1、4、8、16 页 × 三模式共 12 寻址输出逐字节相同。full 编码每次一次，power_only、metadata_only 不过编码器；控制双生在两 cut 完全相同、full 不同；无信号/全暗不编码，有效零保留。只用公开确定合成 I/Q；没有读取 Fresh 或私有样本，也没有调用宿主。
5. [4B 本机检查](HOST.local.json) 重用此前官方源流式证据：两整片已核、48 项 F32 转 BF16 已隔离核验。当前未提供完整只读 11 文件快照，不重拉 9 GB；动态可用内存小于原入口 16 GiB CPU 暂存下限，并且整包落盘会超过本次安全预留。未测 723 项真实运行值、实绑 head、迁移冻结或 GPU 派发。此信息和历史 U、授权计量是各自独立的阻塞。

## 窄版候选，不改原入口

[binding_v2.py](binding_v2.py) 提供 `versioned_binding(bound,packet,expected_device=...)`。调用方只有在独立审核后的同一受控进程中取得已核验的父模块和拟签署包时才可接入。仅认可 full→full、power_only→power_only、metadata_only→meta_only；其余组合拒绝，历史 U、β、资产摘要、正交性和前端摘要均不松动。原对象包括 W 须冻结且同设备；绑定后新 W 为与原 W 比特相同的独立 FP32 副本，只允许反向观察，不允许更新。构造器用真实不符 U 的三对象测试并保持拒绝；未在真实历史满足 U 的机器上试正向构造或运行。禁止通过模拟环境常量、改旧锁、改 PINS、私自改 dtype、QR 或 U 强行通过。

继续的证据门：必须在可受控的同机环境取得经验证的历史 U 实物及原前端；完整重新做 3 模式、1/4/8/16 页、原始和绑定逐字节一致、遮罩/前端调用数、W 前后冻结与真实实际派发。若只能获得 Linux 路径，应由负责人另行审批明确版本化的 C 基准，先独立重复检查源及细分阶段、建立新对照及门槛外的比较记录，再正式给新包签名；不能用本次局部诊断替代历史门。A4 Linux 的独立决定不授 C 替换权。

## 复跑（本机已有权时）

```sh
python3.12 -I -B -S test_binding.py
# 不联网、不读真实权重载荷，仅仓库证据和本机资源检查。预期 78。
python3.12 -I -B -S host_precheck.py --prior "$PRIOR"
# 已核 CPython 3.12.16 CPU venv。使用获准同机路径，不拷贝原私有资产。
# PROJECT_SRC 是原 runner_2c 固定清单及 src；PRIOR 是 a2b82752 对应 52 项；
# PARENT_HOST 是原 host 父模块；CACHE是固定阶段两原文件所属受控目录；
# SCIPY_WHEEL 是本地缓存 SciPy 1.17.0 wheel。入口独立取证，成功取证也返回 78。
"$T" -I -B g2_preflight.py --project-src "$PROJECT_SRC" --prior "$PRIOR" \
  --cache "$CACHE" --parent-host "$PARENT_HOST" --scipy-wheel "$SCIPY_WHEEL" --observe
```

不加 --observe 则不再运行本体输出比较，只记录源、绑器原始失败、窄模式规则和冷启动前检查。stdout 是可存档的脱敏 JSON。完整目录的只读 source/runtime 审计仍由原 E1 管理，本入口没有本地全载、下载或远端操作的权限。

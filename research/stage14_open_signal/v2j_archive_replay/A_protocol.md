# EM-FloatFormer V2-J · A 线开跑前协议建议

只读核对 [1619bde 的 Stage 14 源码](https://github.com/20171806011/EM-FloatFormer/tree/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal) 及 [V2-I 报告](https://github.com/20171806011/EM-FloatFormer/blob/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal/results_phase2_v2/astra_v2i_zero_gpu_audit.md)。以下为实施建议，未启动作业或核验执行机。两批 Fresh 持续密封。仅做历史诊断，编码器不更新，GPU 和云端支出为零。

**先记下已知失败。** 同协议 AMP H 五种子 BF16 交集 S3 为 512，C25 为 488，差 −24 对。若保留相对不降，此项已失败。旧 E 首种子 H 为 511，C25 为 488，旧角色相对门也不能按自比通过。补齐定时与频率有助于定位差距，不能推翻这些事实或触发选臂。

## 1. 执行机与版本

- 沿用 Windows、pywin32、断言开启、Python 支持 `hashlib.file_digest`、Torch `2.12.1+cpu`、Torch/OMP/MKL/OpenBLAS 线程 4/4/4/1。子进程挂起加入 Job Object，进程与作业提交上限均为 2,999,984,128 B，关闭即终止。记录工作集峰值，勿把提交上限写成 RSS 限额。顺序运行，每次仅映射一个评估包，最大 1,216,348,160 B。
- `default_external_cache_dir()/checkpoints/` 用 `STAGE14_PUBLIC_CACHE_DIR` 指向既有缓存根。核对 `stage14b/stage14b_full_final.pt` 和 `phase2_ssl/phase2_{qr_rho0,global_recon_only,const_nuisance}_s24101_exported.pt`。按 `phase2_v2a_cpu_ablation.load_source`、`phase2_v2e_116tok_cpu_audit.sources` 检查 SHA-256、正交性、U 和 β。仅有仓库不够。
- 旧 `phase2_v2i_runtime.py` 与 `phase2_v2i_verify.py` 写死执行 HEAD `752cc0fb4d07cda18037d384f1cf9a86aa44be0e`，且已有成品。勿直接重跑、覆盖或关闭守卫。新增独立 V2-J 入口、校验器、结果名和冻结清单，分别绑定基线、执行提交、代码及依赖摘要。开跑前后检查干净受控树。核对 H/RF/F/E 四份归档 Git blob、V2-I screen 与 confirm5 的原始 SHA-256 和互链、来源与退出回执。报告给出的两串摘要依次为
  - `f714e93a7762abb3f15f81c2f05e22d926b87daef9c75b14537880eedffdf93a`
  - `44155c05ea3b26ec5fdb4dee61ac702c6051d281f37f5f06fc20a9d1824a6090`

## 2. 一次性矩阵

固定 C25 即 `v2f_ext_c_g025`。拟合种子 2241900、2242900、2243900、2244900、2245900 只改初始化及打乱。P 为晋级片，ID 为同体制新样本，H 为已暴露的留模板片。训练、P、ID、H 的数据种子分别为 2241000、2341000、2241500、2441000。每端点训 2,048 对，每评估片 512 对，双成员均过才得分。核对波形、题序、坐标、掩码、标签、分层、角色表及包摘要。ID 走训练体制独立样本，禁止用于标定。

|视图|工作量|切片及约束|
|---|---|---|
|full116 主评估|补 TIMING、FREQ 各 5 拟合|定时 P/ID/H，频率 P/ID。Design B 的查询列 10:14 恒零|
|full116 角色|同源核验后逐位复用 confirm5 的 C25 AMP/C5 各 5 份|P/H 正反序、仅保留查询和坐标的零信号对照、时间顺序对照和原分层均保留。Design A 角色表固定 2241900|
|direct 强制诊断|建议 TIMING 五种子各 1 拟合|P/ID/H，24×192、16 坐标、80,706 参数，保留原标定与首种子 factorial。旧实现仅首种子，扩展需同时传入初始化和打乱种子。若另测吸收版须独立列示。旧门没有 direct FREQ|
|前 92 槽对照|同四端点各 5 拟合|切片、种子、任务、模型、参数量、更新步数与 full116 匹配。保留 17 维坐标，第 17 列为零。实际裁掉末 24 行，包、坐标和有效掩码同步裁剪，训练和评估均执行|

按上表新增 35 拟合、44,800 步，其中补全主评估 10 拟合、12,800 步。两精度共用一个冻结 FP32 读出，逐批物化 FP32 及一次 BF16 最近偶数舍入后评估。两种长度独立重拟，各自在训练有效行标定后只吸收一次 α。相同更新预算不等于相同 FLOPs，另报耗时、内存和槽位。若复用不通过，停并报告，不得用旧参数化分数代填。

## 3. 代码入口与先验检查

1. 用 `phase2_v2i_screen_cpu_audit` 的 `startup_parity`、`banks`、`_dataset`、`run_endpoint` 衔接。在新入口显式写矩阵，旧 `plan/initialize` 只接收 screen/confirm5，`_direct` 固定首种子，`_train_arm` 对 TIMING 自动加直读，避免重复记账。FREQ ID 的指纹可与 V2-I screen 核对。
2. 用 `phase2_v2i_probe_protocol.fit_full_v2i/fit_a_v2i`。新建 92 槽分支，改造硬编码的四块、116 行、`mask[:,92]`、标定与物化核验。先验收前 92 行字节相等、尾部扰动不改变 92 槽输入及输出、两长度各自的重排前向和梯度一致性。建议复用原数值门，标定相对差和前向最大绝对差 < 1e−5，梯度相对 L2 差 < 1e−4。每次 40 轮、批 128、1,280 步，FP32 AdamW，学习率 0.001 余弦至 0.00005，衰减 0.01，裁剪 1。保持 `V2I_ABSORB_CFG`。
3. 逐成员复算。定时起止误差均 ≤128 样点，频率同号且误差 ≤1/64 周/样本，AMP 按 logit ≥0 判正，C5 折回角误差 ≤π/4。独立重算逐对位和判定。摘要错配、重名或残件、越界切片、非有限值、资源或回执异常均停止并保留未完成件。科学门失败照实记录，不以换种子或补挑结果挽救。仅父进程在退出、来源、资源和卫生核验完成后封存。

## 4. 两套结果分开报

**原判定。** 原样回放 `phase2_v2i_5seed_confirm_cpu_audit.v2i_go_nogo_summary`，S3 仍为筛选胜者，11 格失败。另列 C25 按原规则的诊断，禁止替换旧胜者键。保留角色四格、首种子定时与频率 14 格（含 direct 硬门）、混合 RF 42 格中 14 个 R 硬门。R 各档相对旧 C25 不降，edge.band 三档各对 S1 单侧配对符号检验 p ≤ 0.05/3。C25 自比标明同一参照，不当作新增证据。保留逐格失败清单。

**宿主视图。** full116 为主，direct 必报，单列其原硬门得失。定时按每片、每精度、每视图在固定历史 E/C25/S1/S2 中按通过数降序、同分按臂名排序，分别对前二要求 100Δ ≥ −2×512，最多净少 10 对。频率 P 不降，ID 无原参照，仅列诊断。以下为旧门折成的最低对数，顺序 FP32/BF16。

|视图|P|ID|H|
|---|---|---|---|
|TIMING full116|465/465|502/502|444/444|
|TIMING direct|400/402|502/502|392/389|
|FREQ full116|512/512|无旧门|不在矩阵|

定时和频率的旧读出同种子比较仅有 2241900。建议另列后四种子对固定阈值的逐格及最差结果，明确属于扩展压力测试，不能称旧参照有五种子。角色 W 是同一父对正反序位的交集，B 是 BF16 位跨种子交集，L 是任一种子同题 FP32 过而 BF16 失的并集。角色最差 W 与 B 均至少 461。按 S1/S2 各前二、E 首个、同协议 S3 五个种子分别匹配，保留两精度最差 W 与 B 不降、L 不升。C25 对 S3 的 C5 H 虽然 B 为 470 对 320，但 L 为 1 对 0，需单列这项损失。TIMING/FREQ 直接用双成员位，报逐种子、最差、交集、单向丢失及 116 对 92 配对赢输，不虚构反向角色。新增指标不临时设通过线。

固定 `DIAGNOSTIC_HISTORY_ONLY`、`independent_parent_confirmation=false`、`selected_arm=null`、`phase3a_admitted=false`、`decision=NO_GO`。五种子不增加独立母组数。即使诊断全过，也不解封 Fresh、不转入真实宿主或 GPU。

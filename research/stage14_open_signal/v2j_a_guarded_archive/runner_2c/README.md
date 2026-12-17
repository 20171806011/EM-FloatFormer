# V2-J A｜C25 历史诊断运行包 · 2C（独立候选）

这里仅存放新写的运行器、脚本测试、指纹清单和轻量回执，不重复提交旧源码、历史数据、权重或许可。离线回放和无权重测试已执行，**本轮新拟合为 0/35**。未启用 GPU、外部算力或未揭盲试题。不下载或反序列化缺失的检查点。历史判定仍是 `NO_GO`，未选臂。本包不含启动许可。

## 在仓库外组装

源码与归档从本地 Git 对象库按白名单取出。需要 Python 3.11+、支持 `--no-lazy-fetch` 的 Git、含下述固定提交的已有非裸仓库。脚本禁止按需联网，不做 git checkout，不在仓库中写入。若协议提交存在另一个本地仓库，可加 `--protocol-repo OTHER_REPO`。目标是位于所有仓库之外且尚不存在的新目录；如果失败，请保留现场，不要覆盖。

```sh
python -B materialize_inputs.py --repo LOCAL_REPO --dest PRIVATE_NEW_DIR
cd PRIVATE_NEW_DIR
```

下文的 `src/`、`history/` 和 `A_protocol.md` 均指完成这步后得到的独立工作目录。使用随附的内部复核 ZIP 时，若已具备这些目录则跳过组装。

## 可复核范围

- 计算基线 `1619bded35762e98aa66f8712908e0dc6be211cf`。协议原文 `A_protocol.md` 对应 `8c9a9fb69bbfb8146989dcad45344232d9b016fd` 的同名 Git blob。新入口独立于旧 V2-I 启动器，绝不调用旧启动器的 main。
- `src/` 仅含 40 个依赖文件；31 个 V2-I 记录的来源均逐字节匹配，另 9 个传递依赖按 Git blob 固定。`source_sha256.json` 同时记录每个文件的 Git blob、LF SHA-256 与执行字节 SHA-256。请保留 ZIP 的原始换行，不要在代码编辑器中统一转换。
- `history/` 包含旧 H/RF/F/E、screen、confirm5 六份 Git 原始字节。前四份原机归档结尾为 CRLF，Git 存为 LF。程序同时验证 Git 版本和可还原的旧回执摘要，不改写归档。V2-I 两份文件要求原始 SHA-256 完全相同。回放核查原结果与十份 C25 角色记录，不能把回放计为新实验。
- `offline_tests.txt` 记录本次离线测试。`empty_cache_fixture.json` 故意使用不存在的缓存目录，验证缺件必须拒绝；仅为负测试，不能据此判断实际权重存放情况。Windows、pywin32、固定 CPU Torch、干净工作树、四个权重任一条件不满足都会阻断启动。没有把 RSS 或 RLIMIT_AS 当成 Windows 私有提交上限。

## 只读复核

用 Python 3.11 或更高版本，开启断言，保留 `-B`。无权重合成测试需要 NumPy，Git 回归测试只在临时目录建立一次性示例仓库。以下命令均不拟合。

```sh
python -B test_v2j_runner.py history
python -B v2j_a.py archive --history history
python -B v2j_a.py preflight --repo CLEAN_CHECKOUT --cache EXTERNAL_CACHE_ROOT --history history
```

`archive` 直接从历史输出复算原 S3 筛选与 11 个失败单元，核对配对位、诊断对照、原始物理取证及各自回执。`preflight` 在此基础上核对执行树、配置、平台和外部检查点；仅按字节读取，不加载权重。退出码 2 表示运行前提不足，1 表示核验异常，0 只代表所请求的检查通过。离线代数测试用 NumPy 数组适配器调用已固定的投影代码；不代表原生 Torch 梯度、Windows 作业或实测波形通过。

## 一次性执行边界

1. 接入受控的 Windows 64 位执行机，直接运行独立安装目录中的 `python.exe`，不用 venv、转发器、符号链接或包装进程。使用 pywin32、Torch `2.12.1+cpu`，设置 Torch/OMP/MKL/OpenBLAS 为 4/4/4/1。检查本地只读权重：外部缓存根下 `checkpoints/stage14b/stage14b_full_final.pt` 和 `checkpoints/phase2_ssl/phase2_{qr_rho0,global_recon_only,const_nuisance}_s24101_exported.pt`。缓存与交付包放在工作树之外。执行 Git HEAD 只接受上述两提交之一，且固定的源码与归档树必须一致。
2. 准入程序验证所有历史证据与来源后，仍须由负责人另行绑定输入指纹、唯一运行器、绝对输出目录和正整数墙钟上限。只接受显式指定许可文件及其 SHA-256；包中不生成任何许可。JSON 字段见 `v2j_a.py::check_permit`。这是防止误操作的流程锁，不是数字签名或权限系统。
3. 仅在许可生效后，负责人运行下列入口；目录和许可文件应在所有输入目录之外。新输出目录须不存在。父进程单独核对 Python 身份，独占输出目录和互斥锁；挂起的工作进程通过身份、资源和初始时限检查后才消耗许可。消耗许可后、恢复线程前再次检查墙钟时限。出现残件、错误或超时不能重跑、覆盖或补挑；须先由负责人核实未完成件。

```sh
python -B v2j_a.py run --repo CLEAN_CHECKOUT --cache EXTERNAL_CACHE_ROOT --history history --out NEW_OUTPUT --permit ROOT_PERMIT --permit-sha256 APPROVED_DIGEST
python -B v2j_a.py verify --history history --result NEW_OUTPUT/phase2_v2j_a_cpu_audit.json
```

Windows 子进程在挂起状态加入 Job Object，进程和作业提交上限均为 2,999,984,128 字节，最多 1 个进程，关闭作业即终止；父进程另设墙钟监测。每次只映射一份评估包，最多 1,216,348,160 字节。工作集峰值另记，不当作提交量。只在父进程完成退出状态、资源、来源、逐成员结果、卫生检查后封存。科学门失败保留原结果，绝不换种子。

### 2R 运行守卫

- [CPython venv 文档](https://docs.python.org/3.12/library/venv.html)说明了前缀与 Windows 转发器的区别。转发器先占用唯一进程名额会让解释器无法启动。因此，必须同时满足 `sys.prefix == sys.base_prefix`、执行前缀匹配、基准和实际可执行文件为同一文件，且没有激活标志或相邻的 `pyvenv.cfg`。父进程、挂起的子进程及实际工作进程都通过 [QueryFullProcessImageNameW](https://learn.microsoft.com/en-us/windows/win32/api/winbase/nf-winbase-queryfullprocessimagenamew) 核对系统报告的映像及文件摘要。无法确认即停止，不提高进程数。
- `history/` 只接受六份规定文件和原始字节，残件、临时文件、软链接或多余文件都会被拒。Git 分开核对 HEAD、暂存区和实际文件。允许无关文件正常稀疏检出；白名单路径必须全部检出，不接受 assume-unchanged 或 skip-worktree。禁用延迟拉取、替代对象和文件监视缓存。
- 将 `reservation.json`、`execution_audit.json`、`worker_complete.json` 和最终结果保存在同一目录。单独拿出结果文件不构成有效回执。核验器逐一检查输入指纹、许可摘要、实际映像、墙钟和提交上限，核对三份旁证及其关联，拒绝布尔值冒充数字、整数栏位浮点化、非有限时间或记录不一致。该校验不替代外部签名。
- 运行时限包含工作进程创建、挂起和绑定；若这些步骤已经耗尽预算，不恢复线程，清理挂起进程。离线测试覆盖模拟异常路径，不等于已验证真实 Windows 机器。

### 2C 新增核验

- 2R 原封存件未修改。本目录是独立的 Windows 复核候选，没有实际的 Windows 作业或历史拟合；不能把 Linux 资源回执换名后用于此处。
- 挂起进程恢复前、许可消耗前后、工作进程读取历史证据前和重放结束后均重新检查输入输出目录。初始目录只允许保留单链接普通文件 `reservation.json`、未完成件和 `worker.log`，必须匹配起始状态、输入摘要和许可消耗标记。拒绝旧审计、旧封存件或临时残件。内存上限和进程数必须是真整数。
- 每条新结果新增 `score_associations`，绑定端点、视图、种子、读出权重、训练参数、切片、逐成员顺序、标签、掩码、坐标、物化包、精度及原始输出向量。诊断所用的直接输入另有两精度实际字节摘要。归档复用仍逐字节核查原封存结果。拒绝混用读出类型、交换种子、复制精度分数、同形重复成员和以布尔或浮点数冒充整数计数。
- 父进程独立校验并记录工作进程最后一份结果的原始字节和规范化内容两种 SHA-256。只读核验时把最终结果还原为工作进程提交的对象，并与独立回执及 `worker_complete.json` 比较。可防止生成后意外改写，不能据此证明生成方没有捏造数据，不能替代科学复核。
- 运行包额外依赖 `v2j_associations.py`，独立复核仍须同时冻结配套统计脚本及其门槛清单。

## 矩阵与证据

|视图|新拟合|边界|
|---|---:|---|
|full116|10|TIMING P/ID/H、FREQ P/ID；固定空查询，训练集标定后吸收一次 α|
|first92|20|四端点各五种子。信号、掩码、坐标都实际裁掉尾部，保留 17 维坐标；训练只保留 raw/spec/meta 三块，独立标定与重拟|
|direct|5|仅 TIMING，24×192、16 坐标、80,706 参数，原始外乘 α；初始化与打乱均用指定种子。保留首种子 2×2 诊断，拦截原快路径非有限值引发的隐式重试|
|full116 角色|0|AMP、C5 各五条逐位复用；本次同源输入核对失败则停止，不拿旧参数化代填|

35 次新拟合，44,800 次更新。每次训练 2,048 对，批 128 成员，40 轮，共 1,280 步；角色表固定 2241900。统一训练循环、参数量和更新预算不保证 FLOPs 相同。首批 128 个训练成员先验收两长度物化/重排的标定、前向与梯度误差，另查 92 行字节一致和尾部扰动隔离。评估同一 FP32 读出对物化 FP32 和一次 BF16 舍入分别预测。每片都保存原题、标签、掩码、顺序、坐标和两种包的摘要。验证器逐成员重算 610 组配对向量，另核首种子 4 个干预格。历史数据重复拟合不增加独立母组。

原始门与宿主视图的分开统计交由配套的 `v2j_delta.py` 执行；仅向其提供正式封存且通过本入口复核的成品。不得将处于 `INCOMPLETE`、`WORKER_COMPLETE` 或未通过验证的文件作为候选证据。

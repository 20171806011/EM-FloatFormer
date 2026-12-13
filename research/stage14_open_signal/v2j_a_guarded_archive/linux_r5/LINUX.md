# V2-J A｜独立 Linux CPU 诊断入口 R5

**状态：本次真实输入已在 U 字节摘要处停止，0/35。请先看 [准入失败记录](ADMISSION_STATUS.md)。以下只说明原执行契约和既有测试方法，不是重启指令。**

仅作历史诊断。继承 C25 预注册的 35 次新拟合、44,800 步上限和 10 条归档复用，不给这条新后端另加预算。绝不更新编码器，不选臂、不晋级、不接入真实宿主，不生成新母组。保护结论固定为 `DIAGNOSTIC_HISTORY_ONLY`、`independent_parent_confirmation=false`、`selected_arm=null`、`phase3a_admitted=false`、`decision=NO_GO`。

这是独立 Linux 实现，不声称等价于 Windows 的私有提交上限。未修改 Windows 2R；此目录不含任何权重、许可、历史数据、模型预测、密钥或第三方依赖。R5 附带的实测回执是**无权重合成试验**，不能推断完整历史拟合一定能装入内存、数值相同或科学门通过。交付测试中实际历史拟合与历史更新均为 0。

## 在 Git 工作树之外组装

要求 Linux x86‑64、CPython 3.12、4 KiB 页、非特权账户、至少 4 个可用 CPU、libseccomp 2（运行时 API ≥ 3）、可读取本进程和子进程的 /proc、支持 pidfd、wait4 和磁盘文件映射。Git 需支持 `--no-lazy-fetch`。先复核本目录清单及原始 Windows 2R 发布清单；后者 SHA-256 固定为 `94b4c63aa9ccbc203199a49a579a3fa6b39ced31f6edc7aba0fbfdefad5265e1`。只用原始 **2R** 作为输入，不用其他修订版。

```sh
sha256sum -c SHA256SUMS
python -I -S -B -X pycache_prefix=/dev/null materialize_linux.py \
  --base-2r ORIGINAL_2R --repo LOCAL_REPO --dest NEW_RUNTIME
cd NEW_RUNTIME
```

基线为 `1619bded35762e98aa66f8712908e0dc6be211cf`；协议提取自 `8c9a9fb69bbfb8146989dcad45344232d9b016fd`。已有本地仓库若分开放置，可另给 `--protocol-repo`。仅提取白名单中的 40 份依赖、6 份历史证据和 1 份协议，不允许联网、自动修复、模型下载或改写源仓库。组装后只运行 `linux_run.py`；旧 Windows 入口不用于 Linux。

下文用 Bash 变量表示**绝对路径**。禁用用户 site、.pth 启动钩子及既有 pyc。指定已安装完整依赖的隔离目录 `SITE`（目录名须为 site-packages）。`WHEEL` 为原始官方 `torch-2.12.1+cpu-cp312-cp312-manylinux_2_28_x86_64.whl`，SHA-256 必须是 `ae4bb28409f5370852bd71af221066236c38d647f780d9b0a7240c330a9c12df`。逐项比对 wheel 内的 RECORD 与实际安装文件，对整套依赖额外取摘要。无隐式安装或升级路径。

```sh
py=(python -I -S -B -X pycache_prefix=/dev/null)
runtime=(--wheel "$WHEEL" --packages "$SITE" --scratch "$SCRATCH")
"${py[@]}" linux_run.py guard --scratch "$SCRATCH" --out "$NEW_GUARD"
"${py[@]}" linux_run.py smoke "${runtime[@]}" --out "$NEW_SMOKE"
"${py[@]}" test_linux.py --wheel "$WHEEL" --packages "$SITE" \
  --guard "$NEW_GUARD/guard_test.json" --smoke "$NEW_SMOKE/synthetic_smoke.json"
```

每次输出都必须是此前不存在的私有目录。guard 仅测原生进程限制。smoke 是完全独立的压力检查，使用合成矩阵、合成标记、一个用后即弃的随机读出和一次 AdamW 更新；不读取检查点、生成历史试题或调用历史拟合例程。合成测试不计作 35 次历史拟合。它验证 4,096 个成员的 508,166,144 字节紧凑特征及自有副本、128 成员的小批量更新、1,024×116×2,560 的单份 1,216,348,160 字节映射、截取 92 行后的输入及两精度预测。默认测试墙钟 180 秒，可显式给 `--test-wall-s`。停止记录和失败现场不得改写为通过。

## 三道不同的门

1. **preflight** 只检查执行树、六份旧回执、合成试验、输入字节、依赖和预算，不反序列化权重，不导入 Torch。只有 `PREREQUISITES_PASS_NOT_AUTHORIZED` 才是前提满足，绝不是拟合许可。缺件返回 2；异常返回非零。缓存是已有的外部目录，其中应有 `checkpoints/stage14b/stage14b_full_final.pt` 和 `checkpoints/phase2_ssl/phase2_{qr_rho0,global_recon_only,const_nuisance}_s24101_exported.pt`。
2. **admit** 单独运行零更新准入，必须指定正整数 `--admit-wall-s`，不接受拟合许可。此步只允许由获准读取真实权重的执行负责人操作。读取权重前后检查精确字节来源；冻结源模型，核对正交性、U、β、历史协议、13 片的训练与评估输入、旧记录中实际存在的标签/坐标/角色/表示及逆投影字段。最后检查原 116 槽启动数值与旧回执逐项精确相同；92 槽只用原协议自身的物化、吸收、梯度和尾部隔离门。新 92 字节、未存档的训练标签和部分掩码属于新绑定及重复一致性检查，不伪称已有历史参照。该模式禁止实例化优化器及执行历史拟合；预更新梯度检查不是参数更新。遇到第一处不一致即报告、终止，不换容差或种子。输出为 `admission_only.json`，绝非科学结果。
3. **run** 只有通过上两道门，才可把 `--admission-receipt "$NEW_ADMIT/admission_only.json"` 加入 preflight；此时得到能与单次许可绑定的输入指纹。若负责人之后另行授予明确的历史拟合许可，run 还需给 `--permit`、`--permit-sha256` 和唯一的 `--out`；字段及正整数墙钟见 `linux_control.py::permit`。包中没有生成许可的函数或默认许可。放行前再按同一输入做零步复核，完整准入摘要不符即停；否则只可执行一次规定的 35 次新拟合，任何检查失败都不补跑。

```sh
hist=(--repo "$CLEAN_REPO" --history history --cache "$EXTERNAL_CACHE" \
      --smoke-receipt "$NEW_SMOKE/synthetic_smoke.json")
"${py[@]}" linux_run.py preflight "${runtime[@]}" "${hist[@]}"
# 仅获得真实权重零更新核验授权后：
"${py[@]}" linux_run.py admit "${runtime[@]}" "${hist[@]}" \
  --admit-wall-s "$ADMIT_WALL" --out "$NEW_ADMIT"
```

只接受无残件、完整旁证目录。父进程独立核验退出、wait4、工作树、包来源、绑定、逐成员分数及输出卫生后方能封存。正式结果只读复核入口为：

```sh
"${py[@]}" linux_run.py verify --history history --wheel "$WHEEL" --packages "$SITE" \
  --result "$SEALED/phase2_v2j_linux_a_cpu_audit.json"
```

保留 `reservation.json`、`worker.log`、`execution_audit.json`、`worker_complete.json` 和唯一成品。启动失败、超时、证据不符或非零退出时保留现有现场；检查 `phase2_v2j_linux.partial.json`、`worker_failure.json` 及日志，不能把部分结果交给统计工具。只读核验通过后，仍须使用单独冻结且识别 Linux 回执的统计脚本。不得把 Linux 数值伪装成 Windows 回执。

## 资源边界与已知限制

- 单一不计算的控制进程启动一个工作进程，所有数值工作都在其线程组内。每用户本地互斥，拟合另设唯一消费记录和许可伴随标记。不把本地流程锁当作跨机器认证机制。启动后且导入任何外部包前将 [RLIMIT_AS](https://man7.org/linux/man-pages/man2/getrlimit.2.html) 的软、硬限制设为 2,999,984,128 字节；工作进程回读，父进程在放行前独立复核。使用 [PR_SET_PDEATHSIG](https://man7.org/linux/man-pages/man2/PR_SET_PDEATHSIG.2const.html) 绑定父进程死亡，另行监测单调墙钟；超时终止，不自动重启。
- [原生 seccomp](https://man7.org/linux/man-pages/man2/seccomp.2.html) 设置 NO_NEW_PRIVS 和 TSYNC，拒绝其他 ABI、fork、vfork、exec、限制改写、改亲和性、套接字和 io_uring。clone3 返回 ENOSYS；[clone](https://man7.org/linux/man-pages/man2/clone.2.html) 仅允许 [glibc NPTL 完整线程旗标](https://github.com/bminor/glibc/blob/master/nptl/pthread_create.c)，不接受附加信号。实际测试包含新线程继承、拒绝 fork、两种 exec、错误 clone、写限制、解除父死亡绑定和超限零保护映射返回 ENOMEM。该过滤器不是允许任意不受信任代码的通用沙盒。
- Torch intra/inter-op = 4/1，OMP/MKL/OpenBLAS = 4/4/1；`MALLOC_ARENA_MAX=2`、`OMP_STACKSIZE=1M`、`TORCH_FORCE_WEIGHTS_ONLY_LOAD=1`、CUDA 可见设备为空。亲和性固定在 4 个可用逻辑 CPU；辅助线程会使存活线程数大于 4，不会产生额外工作进程。本次合成压力峰值 VmPeak 为 2,622,144,512 字节，wait4 RSS 峰值 2,042,212,352 字节，结束时观察到 7 个线程。记录虚拟地址空间、当前 RSS、VmHWM 和 wait4 最高 RSS 的不同意义，不相互替代。
- 检查输出、缓存及运行根不位于 Git 树内。只对瞬时出现的 `/tmp/.git` 做极窄的空目录判断：非链接、所有者限 root/当前用户、禁止组或其他人写、两条目录链接，对同一打开的目录描述符两次枚举为空并检查 inode 与变更时间。只读和可写视图可有不同挂载标志，但不改变真正 Git 内容的拒绝规则。其他假空目录、gitfile、非空、链接、裸仓库或不可检查状态均拒绝。不会删除或重写保护目录。
- 每条新得分绑定读出、种子、顺序、物化包、掩码、精度与输出向量。工作进程提交后，父进程从最终工作体重新计算内容与字节 SHA-256；复核再比对独立旁证和原始工作体。这能发现写出后的意外互换，不是数字签名，也不能证明生产者未伪造实验。历史角色仍要求与 confirm5 记录完全一致。

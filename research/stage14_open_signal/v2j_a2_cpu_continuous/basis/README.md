# V2-J A2｜U 的加载与计算链取证

**Linux 实际使用的是检查点里的两个投影张量，不是构造器刚生成的初值。** 三个候选依次进入 [phase2_eval.py:1171](https://github.com/20171806011/EM-FloatFormer/blob/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal/phase2_eval.py#L1163-L1173) 的独立 `orth_proj_state_dict` 分支，严格加载。加载后两张量的连续 FP32 字节摘要都与检查点相同，且都与本次构造初值不同。故可排除**本次 Linux 路径直接沿用构造器生成的这两份数值**。不能据此断定 Windows 在哪一步出现差异。

|记录|U 的 SHA-256|
|---|---|
|历史 Windows，仅有末值| `ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea` |
|原 Linux R5，首次不符即止| `3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac` |
|新 A2，Linux 原函数与逐阶段观测| `3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac` |

[原阴性记录](https://github.com/20171806011/EM-FloatFormer/blob/51d194876ac71d5f1c89833770cd68c8719ac413/research/stage14_open_signal/v2j_a_guarded_archive/linux_r5/admission_negative.json) 未改。R5 的退出码仍为 1、`ADMISSION_BLOCKED`。A2 的退出码 0 只说明独立取证完成。没有重跑准入或尝试凑出目标摘要，没有改动阈值、符号规则、精度或种子。0 拟合、0 更新，未访问 Fresh，未进入后续测试或阶段，不选臂。维持 `DIAGNOSTIC_HISTORY_ONLY / NO_GO`。

## 实际路径

[入口](https://github.com/20171806011/EM-FloatFormer/blob/51d194876ac71d5f1c89833770cd68c8719ac413/research/stage14_open_signal/v2j_a_guarded_archive/linux_r5/linux_compute.py#L431-L446) 所取的是 [bases(qr, src)](https://github.com/20171806011/EM-FloatFormer/blob/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal/phase2_v2_116tok_cpu_ablation.py#L95-L98) 的第二项中 `global_recon_only` 的 U。[sources()](https://github.com/20171806011/EM-FloatFormer/blob/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal/phase2_v2e_116tok_cpu_audit.py#L71-L84) 还读入 `qr_rho0` 和 `const_nuisance`。四份文件的 SHA-256 都匹配。三个候选各加载一次，Stage14B 基线按原函数加载三次，均为 `weights_only=True, map_location="cpu"`。两个原正交性检查均通过。三候选的有效投影输入摘要相同，不表示其余参数相同。

[构造器与 orthogonal_u()](https://github.com/20171806011/EM-FloatFormer/blob/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal/phase2_relational_encoder.py#L962-L979) 是不同计算。前者从拼接后的 2560×642 基矩阵做完整 QR，并用有种子的初始矩阵另做 QR；两项初值在严格加载时被覆盖。下表只列摘要前 16 位；[完整记录](trace_linux.json) 同时保留加载前、文件内、加载后、实际计算四处的摘要及形状和布局。

|阶段|形状|SHA-256 前缀|
|---|---:|---|
|构造初值 q_perp|2560×1918|f69e323c0473babf|
|构造初值 raw_u_weight|1918×192|74e4acf331530788|
|有效 q_perp|2560×1918|8eb9eebbc752b780|
|有效 raw_u_weight|1918×192|9c81950f13fca9d5|
|reduced FP32 QR 的 Q|1918×192|3073e447215d81de|
|同一次 QR 的 R|192×192|0212e0fbb9546739|
|diag(R)|192|90756bc5f1726d52|
|按 diag(R) ≥ 0 取 +1，否则 −1|192|e7e0d60a81fa591d|
|按列校正后的 Q|1918×192|4b48ae67f4147e5d|
|q_perp @ 校正后的 Q|2560×192|3f454bffa0909bb6|
|连续 U，共 1,966,080 字节|2560×192|3f454bffa0909bb6|

对角符号正负各 96，精确零 0。有效 raw_u_weight 的原步幅为 (1, 1918)，并非按行连续。采样只读取局部变量，不在原计算前重排或替换矩阵；QR、列校正和乘法执行的仍是原函数。另一次不挂观察器的原 `au.bases` 与观测值直接按 uint8 比较，相等。每个阶段的 SHA-256 同时使用 [原 tensor_hash](https://github.com/20171806011/EM-FloatFormer/blob/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal/phase2_v2e_interference_cpu_audit.py#L150-L151) 和独立的连续字节视图核对。规则是小端 FP32、按行连续、无头元数据，不哈希底层存储的空位。

**证据的边界：** 只有 Windows 末值，故跨平台首个不同阶段、数值误差、元素个数、变化方向、触发原因和任务影响均未知。R、符号及未校正 Q 的差别未必到达最终 U。构造时的数值差异也不能代替有效输入差异。若将来取得第二份同源、受控记录，应先核实它能否复现历史 Windows 末值；否则只能比较两次新观测，不能解释旧记录。

## 无权重核验

在本目录，使用开启断言的 CPython 3.12。以下默认命令只读本包，不导入 Torch。

```sh
sha256sum -c SHA256SUMS
python -I -B -S compare.py
python -I -B -S test_compare.py -v
```

默认返回 `MISSING_SECOND_TRACE`、`cause=UNKNOWN`，首个不同阶段为 null。29 个测试中对摘要元数据的变动仅为比较器反例，并无新张量、Windows 实测或替代计算。可选：使用本地 Git 对象和本地已核准的公开归档目录，复核 [来源回执](source_receipt.json) 与 [比较回执](comparison.json)。`PUBLIC_ARCHIVE` 指向上述提交的 `v2j_a_guarded_archive`，不是私有运行目录。

```sh
python -I -B -S verify_sources.py "$LOCAL_REPO" "$PUBLIC_ARCHIVE"
python -I -B -S compare.py --archived-negative "$PUBLIC_ARCHIVE/linux_r5/admission_negative.json"
```

核对了 6 个公开归档文件的 Git blob 与 SHA-256。2R 清单中的 40 项数值来源在 `1619bded35762e98aa66f8712908e0dc6be211cf` 与 `51d194876ac71d5f1c89833770cd68c8719ac413` 对应的 Git blob 全部相同。这里不比较两份提交的其余文件。

## 复现契约与跨平台接口

- [Linux 入口](linux_trace.py) 与 R5 协议入口分离。A2 仅调用原生守卫、安装校验、CPU 线程设置、来源绑定、加载和基底函数。合成预检只用 16 维玩具对象，禁止指定缓存；真实取证受同一个原生策略约束。文件清单、解释器、官方 CPU wheel、安装依赖和 seccomp BPF 摘要均固定。合成回执是本地一致性检查，不是授权凭证。
- 使用已按 [归档说明](https://github.com/20171806011/EM-FloatFormer/blob/51d194876ac71d5f1c89833770cd68c8719ac413/research/stage14_open_signal/v2j_a_guarded_archive/linux_r5/LINUX.md) 组装好的原 2R 加 Linux R5 运行目录，不执行其准入或拟合入口。环境根下为 `venv/lib/python3.12/site-packages` 及 `wheels`，输入及输出均为受控绝对路径。输出文件须事先不存在。代码只用于受信、本地、静止且无其他写入者的目录；摘要不是远程证明，文件检查不担保抵御并发恶意替换。
- [合成记录](synthetic.json) 验证拒绝 fork、线程继承及超限映射拒绝。单计算进程在导入数值依赖前受 seccomp 和软硬 RLIMIT_AS 2,999,984,128 B 限制，父进程独立检查后放行。Torch 2.12.1+cpu，intra/inter 4/1，OMP/MKL/OpenBLAS 4/4/1。真实工作进程耗时 14.071025 秒，VmPeak 1,135,837,184 B，峰值 RSS 518,459,392 B。虚拟地址上限并非 RSS 或 Windows 提交内存上限。
- 本次唯一真实读取已完成。以下仅说明经另行授权后在同样受限环境的复现接口，不是重跑许可；路径均为占位变量。合成预检须在相同环境先通过，并核对独立输出。不得覆写原回执。

```sh
py=("$ENVROOT/venv/bin/python" -I -B -S -u -X pycache_prefix=/dev/null)
"${py[@]}" linux_trace.py synthetic --runtime "$RUNTIME" --env "$ENVROOT" --out "$NEW_PROOF"
"${py[@]}" linux_trace.py trace --runtime "$RUNTIME" --env "$ENVROOT" --proof "$NEW_PROOF" --cache "$CACHE" --out "$NEW_TRACE"
```

[通用取证核心](basis.py) 的 `collect(cache, contract, torch, guard)` 只可嵌入事先获准、独立审查的受限 CPU 工作进程。调用前必须完成原生硬内存上限、禁子进程与父进程放行检查，精确绑定 2R 来源清单及解释器和 CPU 构建，设置 CPU 线程 4/1，以 `TORCH_FORCE_WEIGHTS_ONLY_LOAD=1` 限制反序列化。每次回调 `guard()` 都须核验资源、线程及无子进程，失败即停止。本包不提供 Windows 启动器，未访问 Windows。若另有已审核 Windows 运行端，应使用进程和作业双提交限额、单活进程和独立审计；导出 `collect` 的返回对象为 UTF-8 JSON，即 Linux 回执的 `result` 层级，不含张量字节。

```sh
python -I -B -S compare.py --other "$SECOND_RESULT_JSON" --other-sha256 "$INDEPENDENT_DIGEST"
```

比较器区分物理布局、被覆盖的初值和真正参与计算的值。Q、R 属于一次 QR 的共同输出；首个可观测差异不等于根因。完整第二记录和独立摘要缺一不可；只有末值不能填充缺失阶段。比较器不认证另一台机器的身份、权限或原生守卫，也不签发任何运行许可。


# Astra Phase 1.5 (`--mode dev-micro`, Attempt 4) Causal Diagnostic Verdict Reply (`astral-6.2 ultra`)

- **Task ID**: `task_3021b0e33dcbaef2f06fe746bf483db9`
- **Sequence**: `18`
- **Terminal Status**: `completed`
- **Idempotency Key**: `emff-phase1-5-devmicro-att4-verdict-v1`
- **Payload Bytes**: `61,619` (`total_body_bytes`: `62,568` < `95,000`)
- **Base Commit (`PRE_GPU_COMMIT_SHA`)**: `6a32feeb7605266c112863902d97832f43f93603`
- **Created / Updated UTC**: `2026-12-10T02:14:58.392674Z` / `2026-12-10T02:16:20.991258Z`
- **Archived UTC**: `2026-12-10T02:21:56Z`
- **Authorized Dot Branch**: `research/dec10-dot-phase1_5-devmicro-att4-verdict` (fallback returned full text via `complete_task`; Dot noted no subagent spawned, no repo/branch modified or pushed)
- **Archival Hygiene Note**: Backtick-split `` `hf_`+`qwen35_v524_dynamic` `` in §1.1 solely to prevent a false-positive regex match on `contracts.py:136` (`hf_[A-Za-z0-9_-]{16,}`); all other characters are 100% verbatim.

---

## 裁决：NO-GO。先修实际位置追踪与产物隔离，不开封存复跑
我核对了仓库基准 6a32feeb、Transformers **v5.24.0** 标签源码和本任务的遥测。没有启动 astral-6.2 子代理，未使用可确认的 Ultra 子代理，未运行 GPU，未修改或发布任何分支。以下是队列内的完整文本审稿。

**Attempt 4 的边界。** 通过的是 4 对 P0 的 raw/BF16 检查，以及 5 个用例里同分段 (3,4) 的 bitwise、完整缓存、父状态/存储隔离、顺序与重复性检查。没有通过的是具备实际位置/掩码证据的 `fork_integrity_ok`（当前 `scope=invalid`）及 full-vs-segmented 等价（hidden 5.5625、pre-RMSNorm 8.0、logits 2.875、margin 0.125，未见翻转不等于等价）。预算在评估前正常拒绝批次；`rc=1`，附件报告增量 $0.14，未留运行容器。**Tier1a/1b/3、donor、不变量和读出结果在 Attempt 4 均未测**，没有放行收据；同步到的旧 report 仍属于 Attempt 3。

### 1. 原因与零放宽的位置契约
**不要靠给 v5.24.0 传 `cache_position` 让 hook 变绿。** [上游 TextModel L1222–1282](https://github.com/huggingface/transformers/blob/v5.24.0/src/transformers/models/qwen3_5/modeling_qwen3_5.py#L1222-L1282) 的公开参数为 `position_ids`、`cache` 和 `**kwargs`，不是旧版那种显式 `cache_position`；默认位置来自已见 token，拆成实际 text IDs 和三路 rotary IDs；构造 full/recurrent 两类掩码；给 decoder 传 text IDs 和 position embeddings。[Decoder L868–899](https://github.com/huggingface/transformers/blob/v5.24.0/src/transformers/models/qwen3_5/modeling_qwen3_5.py#L868-L899) 可把额外 kwargs 向下透传；这不证明它被消费。真正的因果偏移来自 [masking_utils L837–844、L955–1018](https://github.com/huggingface/transformers/blob/v5.24.0/src/transformers/masking_utils.py#L837-L844) 的 `cache.get_query_offset` 和 `get_mask_sizes`；[DynamicLayer L119–145](https://github.com/huggingface/transformers/blob/v5.24.0/src/transformers/cache_utils.py#L119-L145) 的 KV 走追加，不依据旧 kwarg 指定写入槽。盲目透传会制造假通过，也可能将多余参数送给 backend。尤其不要把 `p_len` 当绝对续接位置，S→P→A 的最后一段起点应为 `len(S)+len(P)`。

**最小处方：按版本选择证据渠道，而不是将缺失一律当有效。**
1. 在 `_run_with_hooks` 内用 `inspect.signature(...).bind_partial(*args, **kwargs)`（调用名要和解包装后的真实签名一致）取实际参数；按固定版本、backbone 类、cache 类和实际 attention backend 选 `explicit_cp` 或 `hf_`+`qwen35_v524_dynamic` 适配器。不认识或不匹配就失败。旧真实消费者/现有 mock 保留 backbone/layer 的严格 `cache_position` 检查；新 live 路径把该字段明确标成 N/A，**不**改写为 observed=true。决策用新的 `effective_position_and_mask_verified`（或同义字段）；仅在证据齐备时为真。CPU 的旧 mock 保留，另加一个不接受/不透传 `cache_position`、只走实际 text IDs / rotary / cache API 的 v5.24 形状 mock，再用同版本的真小模型 CPU 测试一次。
2. 在 live 适配器对每个真实 forward 匹配外部计划 `[s,e)`，验证输入 token/embedding 段长和真实累计 padding bits；记录 backbone、decoder 的实际 text `position_ids`，及 rotary 模块**实际收到**的三路 position IDs。对这次纯文本/IQ embed 且无 padding 的协议逐值验证三路均是 `arange(s,e)`，核对传入 decoder/attention 的 cos/sin 来自同一次 rotary 调用。可以保留上游原生推导，不必更改模型输入；若明确传 position_ids 作为新方案，所有 full、segmented、fork、teacher forcing/生成续接路径必须一致，重新锁定契约。切勿用从测试期望 `arange` 生成的值填充观察记录。
3. 两条**实际消费**路径分别验证。Full attention：跟踪 mask 生成实际查询的 offset/size 与 attention dispatch 的实际 mask，核对 `q_len=e-s, q_offset=s, kv_length=e, kv_offset=0`（无缓存首段走独立零偏移分支）；在真正的 KV 更新点核对旧长度、追加长度和未改旧前缀；读后长度须核对实际更新而非只信计数器。对于显式 bool/additive mask，对每个位置比较允许关系 `j <= s+i` 及 padding（bool 极性和 additive 0/-inf 按已锁定 backend 解释）。若 mask 为 None，只接受当前 backend 中**有实际观测证据**的等价隐式模式，如无缓存 prefill 的因果分支、或单 token decode 能访问所有已经存在的键；未知/未观察/非平凡分段不放行，可在固定 eager 验证模式逼出显式 mask，但不能替代正式测量 backend 的验收。Linear attention：该版本 [recurrent padding mask](https://github.com/huggingface/transformers/blob/v5.24.0/src/transformers/masking_utils.py#L1494-L1529) 在本协议全 1 或单 token 时可合法为 None，不应要求 4D 矩阵。独立核对局部 padding、同一 cache 的 conv/recurrent slot 0 前态和后态、update/reset 顺序、前缀连续性和 chunk/recurrent 实际调度；不能把 attention 层的证据算作 recurrent 层的证据。
4. 修 [仓库 verifier L2774–2886](https://github.com/20171806011/EM-FloatFormer/blob/6a32feeb7605266c112863902d97832f43f93603/research/stage14_open_signal/phase1_5_host_spa.py#L2774-L2886)：按每个用例/调用/要求的层 fail closed 重算位置、mask 和覆盖率，记录明确的 first failing field。报告里的 48741＝231×95＋231×232/2，8827＝26×326＋26×27/2，仅**符合**三角可见元素计数；换一对可见位能保持相同形状和总和，不能当语义检查。CPU 故障注入至少包含：丢真实位置证据（explicit 路径丢 cp；live 路径丢 text/rotary 或实际 offset 事件）、位置加一、query 或 key 偏移/旧长度改一、保持 shape 和 sum 的 mask 换位、删一个必需层调用或改掉 cache slot、父/兄弟污染及非有限值。每类负例断言失败、正例两个顺序均通过；不要预称已捕获 100%。只有实际证据全齐且 (3,4) 继续通过，才允许 `segmented_path_only`，整段差仍单列；继续保持对跨路径互换主张的阻断。

### 2. 时限和开销：先区分累计时间与分段时间
- 在 [launcher L962–1042](https://github.com/20171806011/EM-FloatFormer/blob/6a32feeb7605266c112863902d97832f43f93603/research/stage14_open_signal/launch_modal_phase1_5.py#L962-L1042)，容器 Python 函数入口开始计时，完成 dispatch/bypass 后将 `--prior-elapsed-s` 传给宿主；[宿主 L7631–7654](https://github.com/20171806011/EM-FloatFormer/blob/6a32feeb7605266c112863902d97832f43f93603/research/stage14_open_signal/phase1_5_host_spa.py#L7631-L7654) 回拨账本起始时间，`stage_timings_s` 存累计，不是纯函数内耗时。**250.95 s 包含前置的 Python 内装载、检查/dispatch 等，不足以归因某一环，也不等于平台排队或镜像冷启动。** 把 volume reload、checkpoint hash、tokenizer 和 model load/搬运、dispatch、provenance、parity 分段打点；同步 GPU 后再报算子耗时，并保留端到端账本。核对实际 load 次数，不用删验证来挤时间。
- 当前 600 s 外墙 / 540 s 内墙、$0.40 可保留，但必须在进入四对评估前最多花 **360 s** 才能容纳 180 s 估计；要额外留 30 s，进评估前应 ≤330 s。429.45 s 不满足；609.45 s 的账本成本约 $0.3348（不是 $0.40 卡住）。CPU/模拟阶段优先把无效合约变为早停、去重复探针；若 600 s 无望且**之后另获许可**，单次非封存候选是外墙 900 s、内墙 810 s、账单增量上限 $0.45。固定费率/开销下，900 s 估算 $0.422916、810 s $0.3956244，不保证实际账单；当前配置拒绝 900/$0.45，需明确 profile 和测试，不绕过 budget/timeout。修正后按慢档测量留余量，不减四个固定分层、正对照或干预以求过门。
- 现有 clean 4200/4080 s、≤$1.50 可作为待批上限。用 Attempt 4 到 parity 的约 329.97 s 作暂时冷端估计，加 48×45 s 与 180 s 余量约 2670 s、账本约 $0.960；**Attempt 4 没有评估速率实测**，45 是下限，43 左右来自 Attempt 3。修后小测需重新做点估计/慢端及容器清理检查。只有该版本的真实通过收据、所有 oracle/invariant/donor 正对照、预算预检齐备才进入封存审批；teacher-forced 只能作为另列的部分结果。

### 3. 消除串档（不删除共享历史目录）
- 一次运行生成不可复用 `run_id`，remote 根固定到 `/vol_work/runs/phase1_5/<profile>/<run_id>/`（限制字符、拒绝路径穿越和符号链接，创建时要求目录不存在）；模型权重、输入仍共享只读路径。launcher 与 remote argv、dispatch/收据、输出、日志均携带同一 ID；本地先写新的临时目录，不覆盖上轮结果。
- 原子写出 manifest（schema、run_id、profile、commit/输入摘要、状态、允许文件名及 SHA256/大小），只有 `rc==0` 且验证 gates 与来源匹配才发布 ready；失败只允许同步该 run 的 manifest 和已知诊断文件，超时/无 manifest 标记未证实，绝不回落扫描 profile 老目录。把 `finally` 限于这个 run 的前缀，不用 mtime 代替 ID 或哈希，也不要递归清理共享卷。封存模式显式指向某个通过的 preflight receipt（绑定运行、代码/资源/配置和未启用 sealed 的 provenance），不使用共享路径上的 latest。
- CPU 测试覆盖 A 成功后 B abort、A/B 交叠、网络超时、缺 manifest、ID/profile/commit 不匹配、文件损坏与伪 ready；断言 B 不可见 A 的任何成果，且失败不产生 ready。**执行顺序：先隔离输出、修 telemetry 和 CPU 验收，再考虑一次受限验证；无需在当前阶段改表示或预约封存 GPU。**

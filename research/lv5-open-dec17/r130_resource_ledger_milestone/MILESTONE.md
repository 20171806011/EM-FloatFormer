# R130｜一个读取 deadline，不能用一个“能耗”概括
**中文摘要。** 有限智能体能否在截止前答对，取决于几种不可自动互换的
资源：先前占住的耐久字、当前可买的检查和刷新、读取得到的真实锚、
解释这些读数的计算与临时状态。我们冻结 13 个有明确标签和成本的
合成策略，完整加权枚举相同的六地址请求。两条耐久校验、四次读取时
局部方案领先；八次时密集方案反超。若三地址同组失效完全锁存，即使
每地址边际失效率不变，局部方案仍失去全部补救收益。提前知道候选组，
尤其在布置耐久副本前知道，和事后只问一个地址，不是同一个资源问题。
真实源回读能补救，过时源同价但不等于证据。没有实测能耗或实际设备。

**English abstract.** Under finite reply deadlines, installed durable words,
inspection, refresh, source recalls, local arithmetic and transient state are
different resources. A frozen six-address finite-field harness exhibits a cap
reversal between local and dense codes, a hidden same-marginal latch that destroys
the local rescue gain, and a strictly changing outcome as the demand hint is moved
across durable placement and repair. Independent scoring distinguishes lawful
evidence, stale answers, and accidental agreement. The work reports exact
synthetic accounting, not physical energy.

## Runnable paired benchmark
Run `python3 harness.py | cmp - audit.json`. It enumerates 17 deterministic
payload shifts, all six late indices, and all weighted iid/latch masks; the
payload shifts merely exercise algebra and truth, not a statistical trial sample.
All strategies processing the same hazard model share that literal latent tape
and target in the scorer. Source service is an explicitly charged synthetic API.
Truth is held by the scoring code, not passed to the planner; the simulator is
not a sandbox or security isolation benchmark. The declared reader code depends
only on its paid interface. The 13 predictions were fixed before replay. No model
was trained, no capture was made, and no physical device was used.

Read meter: each volatile fused read returns a value or one erase flag in one
attempt; status-only is explicitly charged; every durable read or source ticket
counts against the hard call cap. A refresh writes after a paid source recall
and that write is metered separately; it is not a separate read ticket. Dwell
charge k resident word-epochs is counted even for unused forms. The arithmetic
ledger meters online field multiply/subtract/invert calls only; it does not
charge synthetic source initialization, parity construction, branching, time,
or raw machine instructions. The small operand-buffer reservation records
architectural stored operands exclusive of transient scalar arithmetic/return
registers and excludes all Python heap/compiler memory, address and timing state.
Explicit indices, checks, external latent state, installation and routing bits
must be budgeted if comparing controller implementations. The tests do not
imply that two observed field operation types cost the same duration or energy.

- **Deadline reversal.** At two durable words, p=1/4: R=4 local 57/64 > dense
  3/4; R=8 dense 465/512 > local, still 57/64. At R=7 dense is 849/1024.
  Local R=4 spends expected 9/64 durable reads and 9/32 field subtractions;
  dense R=8 spends 81/256 durable reads, 1053/512 multiplies, 405/256
  subtractions and 81/512 inverses. The dense R=4 policy abstains immediately
  on erased targets rather than consume futile reads; cap 4 is not the same
  as actual worst 1. R129 separately proves that at R=4 a **properly ordered**
  overlapping local graph layout can strictly outperform every disjoint-support
  layout at the same occupancy in its p=1/2 graph model. That proof is not
  claimed to transfer to the p=1/4 matrix fixture.
- **Same marginals, different temporal/joint premise.** Each three-address
  group draws its own independent latch, then all addresses within that group
  co-erase; the two latch bits are independent, and each per-coordinate
  marginal equals p exactly. Local R=4 falls from 57/64 to 3/4, with zero
  durable reads. Its cheaper activity trace means it encountered fewer
  recoverable situations, not that it achieved a more efficient service.
- **One late answer versus sparse uncertainty before action.** Two resident
  raw copies, at most one inspection and one refresh: no hint 29/32, group
  disclosed after durable placement 47/48, group disclosed before placement 1.
  If the exact target is given before repair, no durable words are needed to
  reach 1 using a blind original-source restore and one output read. Disclosures
  are exogenous clocked inputs, not free acquired knowledge; their costs can
  differ, and no retrospective hint changes an already used storage budget.
- **Independent scorer and evidence.** Qualified means the frozen protocol
  returned a value using an allowed path and the separate truth matches. Direct
  matched source fallback at cap 2 reaches 1, with 1/4 expected paid source
  calls; stale fallback uses the identical number of tickets, gives 3/4
  qualified and 1/4 wrong claims. No-read constant guess agrees with 1/17 of
  labels but earns zero qualified credit. The toy proof tests a fresh matched
  source and exact read paths, not whether a native model uses an internal
  representation; a real score could not be supplied by the reader itself.

## What can and cannot be combined
If a decision-maker *supplies* prices, a comparison is possible. For example
with equal per-output-return price for volatile and durable, the early-group
service and advance-target blind service both score 1. The former buys 2
resident word-epochs, 1 status-only read and 1/4 each recall and volatile write;
the latter buys 1 recall and 1 write but no resident word or status read
(worst calls 3 vs 2). Before hint and initialization prices, the former costs
less exactly when its 2 occupancy units and 1 inspection cost less than 3/4 of
one recall-plus-write. Changing the strict deadline to 2 excludes the former
specific policy regardless of that accounting. These vectors order differently
under legal prices and constraints: a pooled pass or single uncalibrated
“energy” number cannot determine the cheaper interface. This does not preclude a
calibrated hardware-specific energy model; no coefficients are inferred here.

Five earlier results delimit the interpretation:
1. [R125 targeting/state](https://github.com/20171806011/EM-FloatFormer/blob/300625e554cada1ea51ce28e7d375e2a062ff180/research/lv5-open-dec17/r125_audit_target_routing_state/AUDIT_TARGET_ROUTING_STATE.md): replacing audit slots quickly uses receipt bits or locally retained routing state; prearranged batches save IDs but can delay completion. No free per-context lookup is assumed here.
2. [R126 expiry/refresh](https://github.com/20171806011/EM-FloatFormer/blob/3c50c385a4bcc7a84802dd6c643a34249c5b4a42/research/lv5-open-dec17/r126_volatile_refresh/VOLATILE_REFRESH.md): reducing recalls from linear to square-root under sparse faults still needs almost all status visits to cover every deadline.
3. [R127 demand](https://github.com/20171806011/EM-FloatFormer/blob/0f2de31f9e051769d7a2480504b0c60e901b8903/research/lv5-open-dec17/r127_demand_window_maintenance/DEMAND_WINDOW_MAINTENANCE.md): risk for one unknown late target can require maintaining most of the residual group.
4. [R128 locality](https://github.com/20171806011/EM-FloatFormer/blob/af9c3567c9f43216c1450ee808bf1f0588fa947d/research/lv5-open-dec17/r128_coded_durable_locality/CODED_DURABLE_LOCALITY.md): a dense erasure theorem does not give low local read cost.
5. [R129 overlap/order](https://github.com/20171806011/EM-FloatFormer/blob/db081b7f6c6a7a023ed03dde17853a258ee9802d/research/lv5-open-dec17/r129_overlapping_durable_anchors/OVERLAPPING_DURABLE_ANCHORS.md): sharing parity helps only when an observed anchor and its path still fit the deadline; there is an exact graph-class packing law.

Prospective admission rule only: require independently paired original labels,
separate fresh vs shared-failure roots and preregistered expiry and demand
timing. Refuse scalar cost inference if latency, arithmetic, status, recall,
write, routing, or occupancy are not metered distinctly. Passing this harness
does not establish native model use, access to true independent captures,
instrument calibration, native execution, or any result about EM signals.

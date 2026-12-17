# E4 acceptance freeze · 4B Stage A engineering only

Frozen before reviewing **this delivery's E1–E3 outputs**. Historical CPU
measurements, code and protocol are known. This is an engineering audit,
not a new scientific pass line or permission to allocate a runtime.
A missing observation is **UNTESTED**, not a pass. A failed run and a
later repair/retest are different observations. Never replace a failed
serial run with disjoint successful parts.

## Immutable inputs and execution order

- Parent: [f28fdab1](https://github.com/20171806011/EM-FloatFormer/commit/f28fdab10cb3302443b2ade5ad7f3abe882ba2da). This package adds a new directory, no edits to earlier phases. A4 is read-only and **not** a C smoke dependency. No fitting, optimizer, model training, Fresh or phase progression.
- C index audit [b01c2c7f](https://github.com/20171806011/EM-FloatFormer/commit/b01c2c7f77690303e7a69a6f6250c1a16714f682); D5 [3966fcc1](https://github.com/20171806011/EM-FloatFormer/commit/3966fcc1128ec717f37fe20eb02fd4378e53d003). Relevant parent Git blobs: C inspect_public.py 67db1a17934b0f2523da4f17b95194af116c4353; D5 d5.py 2bea843ed905c59d16b775e0c26e39b8996e064f, results.txt a407e246b98eaf9c52ce0af93a9dd4813208f0b7.
- Retain [O/N protocol](../../v2j_c_fork_followup/split/PROTOCOL.md), [raw audit](../../v2j_c_raw_index_review/README.md), [paired prerequisites](../../v2j_c_paired_cpu/READINESS.md). Parent v2j_c_paired_cpu/{qwen.complete.lock.json,wheels.candidate.json,tokens.json} SHA-256 respectively:
  `878db28c8d38b9e2fa1489d408ea3e86ba1f9ed8494e65eb4136958d122041b1`,
  `159d04a17ea97f090011c4db5e7291ed58c8d9d46fd7a508ee3cd3b980ea4e6f`,
  `af7841ba08f670e9b5298413eb79699162c91905e7a6515330c944eecee9393d`.
  No tolerance for pin, file, or identity drift.
- If admitted separately in the future, use only a single authorized Web L4 job. No allocation, connection, balance lookup, download or GPU operation as part of this audit. Before the first billable action require an authenticated **independent** binding of job, first debit, rate upper bound, deadline, stop-billing guarantee, exclusive or attributable ledger and adequate balance. Conservative total (previous settled + pending upper bound + whole new reservation through termination, latency, rounding and fees) **≤15 CU** for this order. No restart, rollover or limit reset; an uncertain debit is not zero. On loss of authority, interruption, timeout, or failed release, stop and keep unsettled until independent termination and accounting prove closure. A local flag, notebook timer, disconnect, self-issued JSON, or requested release is not sufficient.
- Real admitted hardware and runtime require single native BF16 L4 SM89, 21–24 GiB total, ≥18 GiB free before load, CUDA 13.0, no TF32, BF16 reduced accumulation, quantization, offload or unapproved fused fallback. Verify real wheel bytes, dependency closure and actual paths/kernels; 60 candidate wheel names/86 active edges alone do not suffice. No local install or import may substitute for hardware proof.

## Predeclared gates and counterexamples

|Gate|CPU test scope and hard requirement|Real evidence in addition; otherwise blocked|
|---|---|---|
|E1 / input|Public index must be exact: 738 keys, 426 language + 297 vision + 15 exact MTP; shard counts 87/651. Reject malformed/duplicate keys, replacement prefix lookalike, extra/missing item, file tampering, wrong shard. A reduced random checkpoint must actually load with the Qwen3.5 class on CPU; compare raw source, deployment values, output tie, freeze and conversions.|Qwen/Qwen3.5-4B revision `851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`, 9 config files + 2 verified shards totaling 9,319,828,096 B for shards, 9,319,737,856 B payload, exact offsets/shape/dtype/ownership. 3,840 F32 elements do not specify their locations. Zero unaccounted keys or mismatches, **no authorization to drop MTP**; raw map before filtering, actual FP32→BF16 mapping and post-load bit agreement plus output alias.|
|E2 / bypass|Plain text vs no I/Q vs wholly invalid/dark: **zero** extra signal slots/encoder calls and byte-exact logits and cache under like-for-like schedule. Valid all-zero input is not a bypass. Reject NaN/Inf in valid data.|Same on actual host and frozen frontend; prove original G2 identity, parameters and U/β, orthogonality <1e−4 and byte parity per mode/page before use. No fixture substitution.|
|E2 / O|Dense batch 1. Exactly one signal encoding for each main prefix, one root per AB or BA pair, both clones made before either branch is advanced. Compare same-question, same-partition independent root reference with both orders, inspect every layer’s KV and conv/recurrent state, mask/positions and cursor, logits at each designated step. Independent expected mask/clock or D5 hand oracle must catch a shared bug even if orders agree. No writeable storage alias; root and idle/finished sibling unchanged at every observed boundary. Zero byte drift including signed zero on same paths, no nonfinite or unknown layout. Inject alias, shared-mask corruption and cursor offset; reject all three. Replay D5 exact expected matrix separately.|Also R/R′, single-clone S, fresh AB, BA and interposed text ATB, probe fixed and separate free choices; independent empty-context whole and no-cache N. Pinned ordinary question IDs, forced 799/1330, no template. 116p slots × 2560; 8 BF16 K/V pairs [1,4,T,256] at 3,7,…,31 and 24 BF16 conv [1,8192,4] + FP32 recurrent [1,32,128,128]. Require 64 states, 51,904,512 + 32,768T logical bytes (not peak VRAM).|
|E2 / N|Different partitions are never O evidence. Use the prespecified numerical **screen** below where measured. Exact control or byte-comparison is stronger on like-for-like paths. Missing N evidence stays separate from O.|Same numerical screen at each aligned fixed position and state. Screen failures or missing evidence preclude declaring numerical agreement. A free-choice mismatch is reported at the first common-context divergence.|
|E3 / controls|Serial **1 → 4 → 8 → 16**, only after previous success. Per page record positive elapsed time, power-only and metadata-only matched twins byte-identical under their cuts, full response distinguishable on the designed twins, W-only finite nonzero gradient (L2 >0) with no optimization, frozen host/frontend byte-identical before/after, no non-W trainable gradients. Invalid data, stale state or missing evidence cannot be success.|Synchronized timing and peak allocated/reserved VRAM by operation and page plus whole-run peak, kernels and W-before/W-after durable observations; no runtime or out-of-memory exception. No performance target invented. Any sham control and free-generation coverage remain explicit.|
|E3 / stops|Default and real launch requests **fail closed** without authoritative prerequisites; reject over-budget even by a positive fraction, unbound or unsupported cutoff. Simulate interruption/failure and require no subsequent pages or automatic retry. Keep partial evidence, not a success. Do not trust fixture receipts for real launch.|External stop/release including lost client/kernel and release failure, zero rate and final attributed cost reconciliation. A completed CPU simulation proves none of these.|
|E4 / handoff|From a new directory and clean interpreter state run the actual supported commands. Preserve a redacted receipt with versions, exit codes, checks and limitations. Run independent input, negative, order and budget checks. Public source/summary only; no weights, secret, account, machine or private sample details.|**READY** requires all real admission evidence and usable end-to-end bindings. Otherwise give **BLOCKED / NO_LAUNCH** with concrete gaps, not a synthetic PASS. Actual host performance stays UNTESTED until measured.|

## Numerical screen fixed independently of new results

Retain the existing [host diagnostic](../../v2j_c_cpu_cache_fork/host/cache_audit.py), not A1's hidden-state tolerance or the later unapproved N′ candidate.
For an aligned reference x and candidate y, finite metrics on nonempty vectors:
relative L2 = ‖y−x‖₂/‖x‖₂, cosine similarity, max absolute deviation divided by RMS(x). At RMS(x) ≥ 2⁻¹⁶ require all three respectively
≤1/32, ≥0.999, ≤1/2 for logits; ≤1/16, ≥0.998, ≤1 for every state.
Below the floor instead require max absolute deviation ≤2⁻¹⁶.
Logits additionally require equal argmax; report strict margin
Δ > 2‖y−x‖∞ separately. A tie or equality at the boundary is not a certificate.
No averaging across questions, layers, positions, or pages. The relative scales
are heuristics at 8/16 BF16 roundoff units; they are not a proof, numerical
waiver, or new scientific gate. They never relax the exact bypass/O constraints.
Record incomplete fixture comparisons as such. Do not tune these thresholds
after observing outputs.

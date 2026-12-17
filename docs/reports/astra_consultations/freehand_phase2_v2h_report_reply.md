 ├─ $ cd research/stage14_open_signal/results_phase2_… +13 lines · timeout 20s
 │    phase2_v2h_s1_s2_full116_cpu_audit.json 12115252 0f313ad7ca0a97a36c178d…
 │    ['classification', 'selected_arm', 'phase3a_admitted', 'gpu_spend_usd',…
 │    {'classification': 'DIAGNOSTIC_HISTORY_ONLY', 'selected_arm': None, 'ph…
 │    … +52 lines
 │    ## 7. 裁决、复核与复现
 │    report already exists: False

 ├─ 两份 JSON 均为 COMPLETE，字节数和 SHA-256 与你提供的回执一致。我会只新增指
 │  定报告，区分归档实测、历史基线和你提供的执行回执；不重跑实验，也不接触
 │  Fresh 数据。

 ├─ $ cd research/stage14_open_signal/results_phase2_… +11 lines · timeout 20s
 │    amplitude_ordering ['slices', 'direct', 'full116', 'two_seed'] {'seed':…
 │    {'v2f_ext_c_g025': {'phase2_promotion': {'fwd': {'B': 0, 'L': 0, 'seed_…
 │    full116_qr_plus_v2h_s1_s2241900 {'probe_kind': 'shallow_with_coords', '…
 │    … +49 lines
 │    phase2_heldout_tpl fp32 267/268/264 0.031270685473137126 time 267/268/2…
 │    phase2_heldout_tpl bf16 267/268/264 0.031267516082082655 time 267/268/2…

 ├─ $ cd research/stage14_open_signal/results_phase2_… +18 lines · timeout 20s
 │    onset_and_offset ['slices', 'direct', 'full116']
 │    direct v2h_s1 {'phase2_promotion': [323, 320], 'in_dist_same_regime': […
 │    {'seed': 6100026, 'pairs_per_cell': 64, 'F': 29.60452890396118, 'D': 35…
 │    … +121 lines
 │    
 │    - T/P/H/ID 分别为 `phase2_probe_train`、`phase2_promotion`、`phase2_hel…

 ├─ $ cd research/stage14_open_signal/results_phase2_… +17 lines · timeout 20s
 │    static manifest only {'design_seal': '2265c2a8b6922e2ecd7d5e914f2b753ef…
 │    {'v': 'V2H2-design-only', 'pin': '43b7e57dd747d8151c924dd4fa50f43485161…
 │    ledger {'status': 'NO_SPEND_AUTHORIZED', 'currency': 'CU', 'total': 120…
 │    … +43 lines
 │    {'pages': 8, 'W_grad_norm': 1.4912265539169312, 'legacy92_equal': True,…
 │    {'pages': 16, 'W_grad_norm': 2.933706283569336, 'legacy92_equal': True,…

 ├─ $ cd research/stage14_open_signal/results_phase2_… +12 lines · timeout 15s
 │    manifest name count 21
 │    full116_qr_plus_v2h_s1_s2242900 phase2_promotion [(512, 0.0003756508231…
 │    P ratio of medians = 97.39541870071348
 │    … +83 lines
 │    
 │    ```sh

 ├─ $ cd research/stage14_open_signal; grep -nE 'exclusive|PINS… · timeout 12s
 │    4:its absolute executable, NOT a boolean attestation. It must hold an e…
 │    27:from .launch_colab_phase2 import (EXPECTED_STAGE14B_FULL_SHA256, L4_…
 │    37:PINS = ("weights", "tokenizer_config", "transformers")
 │    … +37 lines
 │    186:                             seed=seed, success=success, cp95_lower…
 │    187:    return dict(trials=TRIALS, rows=rows, shock=str(Q), catastrophe…

 ├─ 已核对一个会影响结论的细节：S1 @ 2242900 的幅度
 │  odd_only_both_correct=512/512 只在 P 成立，H 是 BF16 450/512、FP32
 │  451/512。三臂第二种子的幅度原始双向计数都为零，但 S1 的 C5 反而改善。报告会
 │  分开写这两项，避免把幅度失效误写成所有端点都失效。

 ├─ $ cd research/stage14_open_signal/results_phase2_… +69 lines · timeout 15s
 │    R swap totals [87, 93, 88]

 ├─ $ cd research/stage14_open_signal/results_phase2_… +76 lines · timeout 15s
 │    added characters 3027

 ├─ $ cd research/stage14_open_signal/results_phase2_… +60 lines · timeout 15s
 │    role fits, power rows 10 10

 ├─ $ cd research/stage14_open_signal/results_phase2_… +60 lines · timeout 15s
 │    steps 64 profiles 4

 ├─ $ cd research/stage14_open_signal/results_phase2_… +48 lines · timeout 15s
 │    report written astra_v2h_zero_gpu_audit.md 26936

 ├─ $ cd research/stage14_open_signal/results_phase2_v2 && cat … · timeout 12s
 │    ---
 │    classification: "DIAGNOSTIC_HISTORY_ONLY"
 │    selected_arm: null
 │    … +305 lines
 │    
 │    当前仍为 **`DIAGNOSTIC_HISTORY_ONLY`，`selected_arm: null`，`phase3a_ad…

 ├─ $ cd research/stage14_open_signal/results_phase2_… +32 lines · timeout 20s
 │    Archive cross-check OK: file hashes, execution counters, RF, timing, fa…

 ├─ $ python -B -X utf8 - <<'PY' +16 lines · timeout 15s
 │    <stdin>:13: FutureWarning: Possible set difference at position 52
 │    Traceback (most recent call last):
 │      File "<stdin>", line 13, in <module>
 │    … +16 lines
 │        raise source.error(msg, len(this) + 1 + len(that))
 │    re.error: bad character range |-- at position 51
 │    exit 1 · 1.2s

 ├─ $ python -B -X utf8 - <<'PY' +16 lines · timeout 15s
 │    Smoke table and parity checks OK; report path/credential pattern scan c…
 │    research/stage14_open_signal/results_phase2_v2/astra_v2h_zero_gpu_audit…

 ├─ 已完成报告，回读并核对了两份最终 JSON、历史基线及所提供的执行回执。本轮仅新
 │  增指定文件，未重跑实验，未访问 Fresh 数据。
 │
 │  - 文件：astra_v2h_zero_gpu_audit.md
 │    (research/stage14_open_signal/results_phase2_v2/astra_v2h_zero_gpu_audit.
 │    md)
 │  - 大小：26,936 字节
 │  - SHA-256：00418e2240a6d665ea9fe2b4c427d58a8c60ffa368a1b913e5448ca878e51730

gpt-6.3-astra · max · context 233.2K/272.0K (86%) · session in 7.8M (95% cached) out 59.2K · replied · session <USER_HOME>\.freehand\sessions\20261212-085529-16d605
已完成报告，回读并核对了两份最终 JSON、历史基线及所提供的执行回执。本轮仅新增指定文件，未重跑实验，未访问 Fresh 数据。

- **文件**：[astra_v2h_zero_gpu_audit.md](../../../research/stage14_open_signal/results_phase2_v2/astra_v2h_zero_gpu_audit.md)
- **大小**：26,936 字节
- **SHA-256**：`00418e2240a6d665ea9fe2b4c427d58a8c60ffa368a1b913e5448ca878e51730`

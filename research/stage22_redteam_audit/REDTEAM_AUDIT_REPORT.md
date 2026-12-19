# Stage 22 v2 Adversarial Red-Team Audit Report (`P09`)

**Auditor Role:** Independent Red-Team Auditor (NeurIPS/ICML Senior Area Chair + Astra 6.3 Persistent Pre-Flight Review)  
**Target Commit / Branch:** `stage22/p09-internal-redteam-audit` (based on `612a930c`)  
**Scope:** Strictly read-only audit of all **15 Stage 22 v2 packages** (`103` files: `72` Python + `31` prose/JSON) plus CRLF brittleness scan across **72 test files** (`56` `research/stage22_*/tests/*.py` + `16` `publication/stage22_*/tests/*.py`).  
**Machine-Readable Ledger:** `redteam_findings.json` (`stage22_redteam_findings_v1`, pure LF, strictly finite JSON).  
**Headline Verdict:** **`HOLD_WAVE_B_GPU / HOLD_E1 / HOLD_BLIND`** — **9 P0 Critical**, **20 P1 High**, **72 P2 Hygiene** (`101` total findings; `53` CRLF-brittleness entries included in P2).

> **Compliance & Safety Attestation:** Zero files outside `research/stage22_redteam_audit/` were modified. `research/stage22_waveb_glue/`, immutable historical directories (`stage8_*..stage21_realrf_archive`), `scripts/ci/*`, and `Stage22_CFO_NonDeg.lean` were never edited. `blind64` remains `SEALED_UNTOUCHED`; `blind128_v2` was not created. `lean`, `lake`, and `elan` were never executed locally.

---

## 1. Executive Summary vs. Dot #59 Defect Classes

| # | Dot #59 Defect Class | Automated Rule(s) | Live Repo Status |
| :-: | :--- | :--- | :--- |
| 1 | Hardcoded `0` passed to Clopper-Pearson or control-event counters | `RT01_*`, `RT10_*` | **2 P0** semantic control-counter omissions (`train_eval_s22a_v2.py:2733, 3179`); **0 P0** hardcoded CP zeros (**5 P2** reference/helper calls) |
| 2 | Boolean-to-float (`0.0 if ... else 1.0`) fed into p-value / Holm adjusters | `RT02_*`, `RT14_*` | **0 P0** bool-to-Holm hits (`paired_nonzero_inference.py:1585/1587` verified as explicit `obs_se == 0.0` guard); **1 P1** zero-diff McNemar in Holm K=2 (`eval_1bt_frozen_host_v2.py:1479`) |
| 3 | Summary-fraction reconstruction (`[1]*round(acc*n)`) replacing raw per-root arrays | `RT03_*` | **0 hits** across all 15 v2 packages (AST detector verified via unit test `test_03`) |
| 4 | Silent fallback to `"BATCHED_CACHED"`, `"base352"`, or `mock=True` in live paths | `RT04_*`, `RT15_*` | **0** silent `"BATCHED_CACHED"` fallbacks (`batch_gradient_cert.py` properly gates on `all_passed`); **4 P1** `or "base352"` fallbacks; **6 P1** live entrypoints defaulting `mock=True`; **1 P1** 3-way codec drift (`base352` / `legacy_352` / `base_352`); **1 P1 + 1 P2** mock emitting `"PASS"` |
| 5 | `CF64` aliased to `T12`, or full-root accuracy aliased to `A_exact` / `u>v ERR_A` | `RT05_*`, `RT15_B0_*` | **0** `CF64<->T12` or `A_exact` aliases in v2 packages; **1 P1** `T_B0_PHYS` proxying `g_t` (`raw_unfaded_edge_coherence`) in `eval_1bt_frozen_host_v2.py:1785` |
| 6 | File-existence shortcut bypassing receipt qualification | `RT06_*`, `RT11_*` | **3 P0** missing `codec_name` + unreceipted `a_s1_final.pt` resume paths in `train_eval_s22a_v2.py:2401, 3134, 3218` |
| 7 | Overclaimed Lean / RF / GPU prose vs. Dot #59 Clause #6 | `RT07_*` | **0** prohibited overclaims (no claim of 193-as-new, Stage-10-as-source-of-16, Lean-proved 30 dB CRT, or live RF verification where `CACHE_ABSENT`); **1 P1** internal contradiction (`FORMAL_THEOREM_MAP_V2.json:6`) + **8 P2** stale `PENDING_CLOUD_CI_RUN` / superseded-185 / `92` vs `109` private helper references |
| 8 | Windows `.gitattributes` CRLF test brittleness across `research/stage22_*/tests/` | `RT08_*` | **56/56** `research/stage22_*/tests/*.py` files on disk are CRLF (`.gitattributes` has `* text=auto eol=crlf` and only excludes `/publication/** -text !eol`); **51** test assertions catalogued (**33** `[UNGUARDED_TRACKED]` incl. 1 temp `out_file`, **6** `[GUARDED_OS_OR_GIT]`, **3** `[GENERATED_TMP]`, **2** `[GUARDED_GIT_INDEX]`, **7** `[PUBLICATION_EXEMPT]`) + **2 P2** runtime loaders rejecting CRLF |

Additional cross-package P0 blockers found during deep review:
- **P0 Ruling H6 contradiction** (`RT09_H6_FLAG_CONTRADICTION`): incompatible `(compact/p0_act, isolate_q_gate)` validation across `stage22_host_1a_v2`, `stage22_bcont_1c_v2`, and `stage22_l4_engine`.
- **P0 Wave-B E1 sign-off bypass** (`RT12_WAVEB_E1_SIGNOFF_FALSE`): `Q6` and `Q7` both default to `"requires_e1_signoff": False` and `validate_wave_b_manifest` never enforces it.
- **P0 Nyquist host false-admission omission** (`RT13_NYQUIST_HOST_UNCHECKED`): `eval_1bt_frozen_host_v2.py:2101` computes `d_host_false_adm` without gating `nyq_rej_ok` / `passed`.

---

## 2. P0 Critical Findings (9 — Must Fix Before Any Wave-B L4 Run or E1 Submission)

| ID | File:Line | Issue & Dot #59 Impact | Concrete 1-Line Fix |
| :--- | :--- | :--- | :--- |
| `RT09` | `research/stage22_l4_engine/l4_accel_primitives.py:216` | **Cross-package Ruling H6 flag contradiction.** `train_eval_s22a_v2.py:219` and `runner_1c_v2.py:189` require `(compact/p0_act=True, isolate_q_gate=True)` and reject `(True, False)`, whereas `l4_accel_primitives.validate_qproj_flags` rejects `(True, True)` and requires `(True, False)`. | Align all three validators to one canonical contract (e.g., `(True, True)` for `P0_act`, `(False, False)` for `C-QGate`, `(False, True)` for legacy masked LoRA) and add a cross-package assertion. |
| `RT10` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:2733` | **Control counter omits `b2_jump_hits`.** `_summarize_control_panel_hits` computes `total_hits = b1_hits + ab_hits + b2_comp_hits`, silently dropping `b2_jump_hits` so `B2-jump` false admissions on `power_68`/`null_68` report `0`. | `total_hits = b1_hits + ab_hits + b2_comp_hits + b2_jump_hits` |
| `RT10` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:3179` | **`cmd_run_a_d0r_v2` ignores B1, B_ABST, and B2-jump controls.** Passes `"power_68_count": ev_p68["B2"]["comp_strict_roots"]` (and line `3180` same for `ev_n68`), missing false admissions on the other three panels. | `"power_68_count": _summarize_control_panel_hits(ev_p68, count_key="power_68_count")["hit_count"],` (same for `ev_n68`) |
| `RT11` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:2401` | **Checkpoint lacks `codec_name` verification.** `save_verified_v2_checkpoint` (`:2375`) and `load_verified_v2_checkpoint` (`:2401`) neither persist nor check `codec_name`, enabling silent cross-codec resume. | Persist `"codec_name": str(codec_name)` in payload and add `if expected_codec_name and ckpt.get("codec_name") != expected_codec_name: raise RuntimeError(...)`. |
| `RT11` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:3134` | **Unreceipted `A-S1 -> A-D0R` resume.** Loads `a_s1_final.pt` directly without checking `a_s1_v2_receipt.json` (`status == "PASS_SIGNAL_GROUNDED"`, matching `codec_name`, and `checkpoint_lora_sha256`). | Call `verify_stage_receipt(out_dir / "a_s1_v2_receipt.json", required_status="PASS_SIGNAL_GROUNDED", expected_codec=codec_name, expected_sha=s1_ckpt["lora_sha256"])` before training. |
| `RT11` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:3218` | **Unreceipted `A-S1 -> A-S2` resume.** Same file-existence shortcut: loads `a_s1_final.pt` (or caller-supplied `source_ckpt`) without verifying `a_s1_v2_receipt.json` qualification and matching `codec_name`. | Enforce `verify_stage_receipt(..., required_status="PASS_SIGNAL_GROUNDED", expected_codec=codec_name, expected_sha=s1_ckpt["lora_sha256"])` before `load_s20_host_bundle`. |
| `RT12` | `research/stage22_l4_engine/wave_b_l4_plan.py:217` | **Q6 pre-authorized without E1 gate.** Stage `Q6` sets `"requires_e1_signoff": False`, contradicting docstring line `4` (`Q5 -> [E1 SIGN-OFF GATE] -> Q6 -> Q7`) and Dot #59 ruling ("Q5 后停 L4，先交 E1 六件套；不预授权 Q6/Q7"). | `"requires_e1_signoff": True,` |
| `RT12` | `research/stage22_l4_engine/wave_b_l4_plan.py:238` | **Q7 pre-authorized without E1 gate.** Stage `Q7` sets `"requires_e1_signoff": False`, allowing downstream launch without independent E1 sign-off. | `"requires_e1_signoff": True,` |
| `RT13` | `research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py:2101` | **Frozen-host Nyquist false admissions unchecked.** `nyq_rej_ok` checks `d_glrt_rej_ok` and `d_rule_false_adm` but omits `d_host_false_adm`; host false admissions on `nyquist_1p15pi` are logged at line `2111` yet leave `passed=True`. | `nyq_rej_ok = (len(d_glrt_rej_ok) == nd_eval) and all(v == 1 for v in d_glrt_rej_ok) and all(v == 0 for v in d_rule_false_adm) and all(v == 0 for v in d_host_false_adm)` |

---

## 3. P1 High Findings (20 — Strong Pre-Flight Fixes)

| ID | File:Line | Issue | Concrete 1-Line Fix |
| :--- | :--- | :--- | :--- |
| `RT04_DEFAULT_MOCK_TRUE` | `research/stage22_bcont_1c_v2/runner_1c_v2.py:316` | `load_s22r2_host_bundle` defaults keyword-only `mock=True`. | Change default to `mock: bool = False`. |
| `RT04_DEFAULT_MOCK_TRUE` | `research/stage22_bcont_1c_v2/runner_1c_v2.py:1418` | `run_r2_arm` defaults keyword-only `mock=True`. | Change default to `mock: bool = False`. |
| `RT04_DEFAULT_MOCK_TRUE` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:3066` | `cmd_run_a_s1_v2` defaults keyword-only `mock=True`. | Change default to `mock: bool = False`. |
| `RT04_DEFAULT_MOCK_TRUE` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:3122` | `cmd_run_a_d0r_v2` defaults keyword-only `mock=True`. | Change default to `mock: bool = False`. |
| `RT04_DEFAULT_MOCK_TRUE` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:3205` | `cmd_run_a_s2_v2` defaults keyword-only `mock=True`. | Change default to `mock: bool = False`. |
| `RT04_DEFAULT_MOCK_TRUE` | `research/stage22_l4_engine/parity_microbench.py:525` | `run_phase0_parity_suite` defaults keyword-only `mock=True`. | Change default to `mock: bool = False`. |
| `RT04_SILENT_LIVE_FALLBACK` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:1086` | `str(codec_name or "base352").strip()` silently substitutes `"base352"`. | `if not codec_name: raise ValueError("codec_name is required")` |
| `RT04_SILENT_LIVE_FALLBACK` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:1099` | Same `codec_name or "base352"` in state-cache constructor. | Reject empty `codec_name` with `ValueError`. |
| `RT04_SILENT_LIVE_FALLBACK` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:1165` | Same `codec_name or "base352"` in prompt builder. | Reject empty `codec_name` with `ValueError`. |
| `RT04_SILENT_LIVE_FALLBACK` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:2787` | Same `codec_name or "base352"` in evaluation dispatch. | Require validated explicit `codec_name`. |
| `RT07_FORMAL_STATUS_STALE` | `research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json:6` | Internal contradiction: `ci_gate_status` is `UPGRADED_WITH_CLOUD_CI_RECEIPT` (`193` public, `109` Unwrap private helpers), yet `dot58_note` (generated unconditionally in `sync_formal_theorem_map_v2.py:1225-1226`) says count stays strictly at `177`. | Branch `dot58_note` on `receipt["upgraded"]` and refresh snapshot. |
| `RT12_WAVEB_E1_SIGNOFF_FALSE` | `research/stage22_l4_engine/wave_b_l4_plan.py:282` | `validate_wave_b_manifest` never checks `requires_e1_signoff == True` for `Q6`/`Q7`. | `if sid in {"Q6", "Q7"} and st.get("requires_e1_signoff") is not True: errors.append(...)` |
| `RT14_ZERO_DIFF_MCNEMAR_NONZERO_MARGIN` | `research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py:1479` | `holm_k2_summary` pairs conditional zero-diff McNemar p-values (`delta=0`) with percentile bootstrap `lb > +0.20` and clean NI `> -0.05/-0.08`, diverging from `stage22_stats_v2`. | Route primary K=2 + clean NI through `paired_nonzero_inference.evaluate_primary_k2_family`. |
| `RT15_B0_PROXY_ALIAS` | `research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py:1785` | `evaluate_1bt_hol_on_frozen_host_v2` passes `g_t` (identical to `T_EDGE`, labeled `raw_unfaded_edge_coherence`) for `T_B0_PHYS` (also line `1928-1938`). | Execute the real `T_B0_PHYS` frontend path or rename arm key to `T_EDGE_PROXY`. |
| `RT15_CFO_HALFWIDTH_UNSAFE` | `research/stage22_phys_1b_v2/frontend_1bt_v2.py:564` | `abs(nu_f) > 0.05` allows `4.0744x` the alias-free safe half-width `pi/256 = 0.012272 rad/sample` (`2.0372` alias periods); `glrt_calibration_table.json` explicitly tags operating points `UNCERTIFIED`. | Tighten to `abs(nu_f) < math.pi / 256.0` or require full-burst MF unwrapping and keep GLRT `UNCERTIFIED`. |
| `RT15_CODEC_NAMING_DRIFT` | `research/stage22_l4_engine/wave_b_l4_plan.py:80` | 3-way baseline codec ID drift: `"base352"` (`stage22_codecs_v2`, `stage22_host_1a_v2`, `eval_1bt_frozen_host_v2:1653`), `"legacy_352"` (`frontend_1bt_v2:164,829,1122`, `eval_1bt_frozen_host_v2:1389,2224`), `"base_352"` (`wave_b_l4_plan.py:80,101,122,143,165`). | Standardize on `"base352"` across all packages and reject unknown aliases. |
| `RT15_DENOMINATOR_SCALING_BYPASS` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:2315` | `evaluate_a_s2_gate_v2` scales thresholds proportionally for arbitrary denominators (`1/1` passes `60/64`). | Require exact `b2_n == 64 and nd_n == 64 and t12_n == 16` for non-mock gating. |
| `RT15_FAIL_OPEN_GATE_DEFAULTS` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:2067` | `classify_a_d0r_stop_status_v2` (`:2066-2074`) defaults missing `impl_checks` keys to passing (`True`, `0`, `1.0`). | Validate required key set explicitly; return `STOP_IMPLEMENTATION` on any missing key. |
| `RT15_MOCK_EMITS_PASS` | `research/stage22_host_1a_v2/train_eval_s22a_v2.py:3300` | `cmd_run_a_s2_v2` emits `"status": "PASS"` when `mock=True` (tested at `test_stage22_host_1a_v2.py:632`). | Emit `status = "PASS_MOCK_DIAGNOSTIC"` when `mock=True`. |
| `RT15_PARTIAL_SUBPANEL_PASS` | `research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py:1656` | `max_roots_per_subpanel` allows partial evaluation (`na_eval < na_total`) while returning `"passed": True` (`:2122`). | Set `"passed": False` / `"status": "PASS_PARTIAL_DIAGNOSTIC"` whenever any subpanel is capped. |

---

## 4. P2 Hygiene & Consistency Findings (19 Non-CRLF + 53 CRLF)

### 4.1 Non-CRLF P2 Items (19)

- **Hardcoded `0` in reference/helper CP wrappers (5):**
  - `research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py:588` (`clopper_pearson_zero_upper_1s` wrapper; live call sites pass real counts).
  - `research/stage22_stats_v2/multiseed_and_power_sim.py:156, 157, 158` (static `0/64, 0/128, 0/256` lookup table).
  - `research/stage22_stats_v2/paired_nonzero_inference.py:2537` (CLI `--self-check` reference table).
  - *1-line fix:* Keep strictly labeled as reference/theoretical zero-event bounds and assert live evaluators never invoke them.
- **Stale formal-status text vs. Run `50444329180` (8):**
  - `research/stage22_formal_sync/README.md:15` (says `92` private helper lemmas; `FORMAL_THEOREM_MAP_V2.json` records `109`: `345 + 109 = 454`).
  - `research/stage22_formal_sync/README.md:16` (says all `16` remain `PENDING_CLOUD_CI` and cites Dot #58's earlier 185-total sketch).
  - `research/stage22_formal_sync/sync_formal_theorem_map_v2.py:1221` (hardcodes the earlier 185-total sketch & pending wording even when `receipt["upgraded"] == True`).
  - `publication/stage22_main_ml_v2/ARTIFACT_PROVENANCE.md:48` (`Planned additive Stage22_CFO_Unwrap.lean`) and `:95` (references the superseded 185-total sketch).
  - `publication/stage22_paper_a_v2/README.md:23` (`PENDING_CLOUD_CI_RUN`, lines `23-24`).
  - `publication/stage22_paper_a_v2/main.tex:59` (first `PENDING_CLOUD_CI_RUN`; also appears at lines `75, 87, 345, 413, 417, 529, 555, 602` — note paper-role breakdown per Dot #59 Clause #6 is `177 frozen + 16 additive = 193`, `190 theorem / 1 lemma / 2 demoted propositions`, Unwrap Run `50444329180`, NonDeg Run `50444329234`; Stage 10 CI Run `50447271747` is NOT the proof source of the 16 declarations).
  - *1-line fix:* Synchronize all status banners and README counts to `UPGRADED_WITH_CLOUD_CI_RECEIPT` (`177 + 16 = 193`, `109` private helpers in Unwrap) while keeping CRT `>= 30 dB` explicitly non-formalized.
- **Wave-B Q6 flag note (1):** `research/stage22_l4_engine/wave_b_l4_plan.py:213` sets `(compact_q_only=False, isolate_q_gate=False)` for `Q6` while `Q0-Q5, Q7` set `(True, False)`; document per-sub-arm H6 settings explicitly.
- **Diagnostic hygiene (4):**
  - `research/stage22_host_1a_v2/train_eval_s22a_v2.py:1719` (`a_for_r3 = gold_a` when `pred_a_digit is None`, later masked at `:1757` -> skip forward call and log `None`).
  - `research/stage22_host_1a_v2/train_eval_s22a_v2.py:1803` (`rescue_fraction_clamp_a` returns `1.0` when `c_err_a_free == 0` -> return `None`).
  - `research/stage22_host_1a_v2/train_eval_s22a_v2.py:3161` (`pv_diag` pools `eval_4view_sum_items + forced_b2_sum_items` -> gate on `per_view_b_given_gold_a_acc_4view`).
  - `research/stage22_stats_v2/paired_nonzero_inference.py:906` (`"certified_global_supremum": True` unconditional even if `bnb_converged == False` -> use `bool(converged)` plus separate `"valid_outer_upper_bound": True`).
- **Mock threshold hygiene (1):** `research/stage22_host_1a_v2/train_eval_s22a_v2.py:3183` sets `pass_thresh=0` under `mock=True` -> keep `S22A_V2_D0R_PASS_THRESH` and emit `PASS_MOCK_DIAGNOSTIC`.

### 4.2 Windows `.gitattributes` CRLF Brittleness Inventory (`RT08` — 2 Runtime + 51 Test Lines)

**Root cause in `.gitattributes`:** Line `7` sets `* text=auto eol=crlf`; line `17` exempts `/publication/** -text !eol`, **but `/research/**` is NOT exempted**. On this Windows checkout, **56/56** `research/stage22_*/tests/*.py` files contain CRLF on disk, whereas **0/16** `publication/stage22_*/tests/*.py` files do.

**Recommended repo-level 1-line fix (owner decision):** Either add `/research/stage22_*/** -text !eol` to `.gitattributes`, or convert every `[UNGUARDED_TRACKED]` assertion to inspect `git show :<path>` or skip worktree CRLF when `git check-attr eol` reports `: crlf` (as `test_stage22_host_1a_v2.py:659-689` does).

#### Module-level runtime CRLF rejections (`RT08_RUNTIME_CRLF_REJECTION`, 2)
- `research/stage22_ticket_v2/build_ticket_v2.py:175` — `if b"\r\n" in raw:`
- `research/stage22_r2_audit/c63_negative_control_archive.py:448` — `if b"\r" in b:`

#### `[UNGUARDED_TRACKED]` brittle assertions in `research/stage22_*/tests/` (33 entries; note `test_formal_sync.py:217` checks a freshly written `out_file`, leaving 32 tracked-file assertions)
- `research/stage22_1c_waveb_glue/tests/test_waveb_q6_1c_glue.py:404`
- `research/stage22_bcont_1c/tests/test_stage22_bcont_1c.py:547`
- `research/stage22_bcont_1c_v2/tests/test_stage22_bcont_1c_v2.py:445`
- `research/stage22_c63_forensics/tests/test_c63_forensics.py:273`, `:283`
- `research/stage22_circuit_probe/tests/test_circuit_probe.py:322`, `:363`
- `research/stage22_crossarch/tests/test_s5_crossarch.py:132`
- `research/stage22_cu_governor/tests/test_cu_governor.py:177`, `:472`
- `research/stage22_dot59_packet/tests/test_dot59_packet.py:446`, `:447`
- `research/stage22_evidence/tests/test_stage22_evidence.py:436`
- `research/stage22_formal_sync/tests/test_formal_sync.py:217` *(temp `out_file`)*, `:316` *(tracked `FORMAL_THEOREM_MAP_V2.json`)*
- `research/stage22_glrt_calib/tests/test_glrt_calib.py:320`
- `research/stage22_host_1a_compact/tests/test_stage22_compact_ablation.py:482`
- `research/stage22_parity_strict/tests/test_parity_strict.py:695`
- `research/stage22_phys_1b/tests/test_stage22_phys_1b.py:396`
- `research/stage22_r2/tests/test_stage22_r2.py:461`, `:479`
- `research/stage22_r2_audit/tests/test_stage22_r2_audit.py:400`, `:420`
- `research/stage22_repro_manifest/tests/test_repro_manifest.py:200`
- `research/stage22_scale_08b/tests/test_scale_08b.py:435`, `:454`
- `research/stage22_ticket_v2/tests/test_ticket_v2.py:487`, `:512`
- `research/stage22_track1d/tests/test_track1d.py:111`
- `research/stage22_track1d_eval_suite/tests/test_track1d_hardened.py:203`, `:204`
- `research/stage22_waveb_glue/tests/test_waveb_q0_q5_glue.py:210` *(read-only; owned by F4)*
- `research/stage22_waveb_runner/tests/test_waveb_runner.py:1017`

#### Already guarded / generated-buffer / publication-exempt entries (18)
- **`[GUARDED_OS_OR_GIT]` (6):** `research/stage22_host_1a/tests/test_stage22_host_1a.py:697`, `research/stage22_host_1a_v2/tests/test_stage22_host_1a_v2.py:689`, `research/stage22_phys_1b_v2/tests/test_stage22_phys_1b_v2.py:732`, `:734`, `research/stage22_stats_v2/tests/test_stats_v2.py:882`, `:908`
- **`[GUARDED_GIT_INDEX]` (2):** `research/stage22_host_1a/tests/test_stage22_host_1a.py:714`, `research/stage22_host_1a_v2/tests/test_stage22_host_1a_v2.py:681`
- **`[GENERATED_TMP]` (3):** `research/stage22_codecs_v2/tests/test_codecs_signed_v2.py:181`, `research/stage22_host_1a_v2/tests/test_stage22_host_1a_v2.py:625`, `research/stage22_integration_audit/tests/test_integration_audit.py:192`
- **`[PUBLICATION_EXEMPT]` (7 — protected by `/publication/** -text !eol`):** `publication/stage22_figures_kit/tests/test_figures_kit.py:117`, `:206`, `:218`, `publication/stage22_main_ml_v2/tests/test_main_ml_v2.py:70`, `publication/stage22_paper_a_theory/tests/test_paper_a_integrity.py:567`, `publication/stage22_paper_b_hardware/tests/test_paper_b_integrity.py:307`, `publication/stage22_review/tests/test_cross_paper_review.py:275`

---

## 5. Clean-Audit Highlights (Zero Dot #59 Regression Found)

- `research/stage22_codecs_v2`, `research/stage22_parity_strict`, `research/stage22_glrt_calib`, `research/stage22_ticket_v2`, `research/stage22_r2_audit`, `publication/stage22_paper_b_v2`, and `publication/stage22_companion_note` show **zero** P0 code defects (aside from the shared runtime CRLF checks noted in Section 4.2 and Paper B v2's explicit `HISTORICAL_OFFLINE_ARCHIVE` / `PRE_REGISTERED_NOT_YET_COLLECTED` disclosures).
- `batch_gradient_cert.py:818, 891, 928, 1701` properly gates `"BATCHED_CACHED"` on `all_passed`, falling back to `"SERIAL_B1_UNCACHED"` on failure.
- `paired_nonzero_inference.py:2334-2508` explicitly rejects scalar booleans in `evaluate_hol_paired_root_family`, enforces `margin == 0.0` on `exact_mcnemar_zero_diff`, and deduplicates control roots by `root_id` with logical-OR in `evaluate_independent_control_events`.
- `stage22_paper_b_v2` and `stage22_companion_note` cleanly disclose scope boundaries (`ARCHIVE_REPLAY`, `ZERO_FABRICATED_JOULES = true`, `FROZEN_INTERFACE_ONLY`, `implies_lora_impossibility = false`).
- `stage22_formal_sync/stage22_cfo_unwrap_cert.json` records `16` public declarations strictly under `{Classical.choice, Quot.sound, propext}` with `warning_as_error: true`, matching Dot #59 Clause #6.

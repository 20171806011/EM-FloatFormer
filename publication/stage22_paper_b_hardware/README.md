# Stage 22 Paper B: Real-Hardware Offline Replay, Two-Level Anti-Shortcut Auditing & Physical State Robustness

> **Provenance & Scope Guardrails (`EMFF-S22-PAPER-B-v1` / `EMFF-S20-21-A63-v1`)**
> - **Domain 1 (Real Hardware):** `HISTORICAL_OFFLINE_ARCHIVE` | `EVAL_MODE = ARCHIVE_REPLAY` | `IS_BLIND = false` | `FRESH_SHIELDED_OTA_8_4_8_PENDING` | `BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS` (**zero fresh shielded OTA claims**)
> - **Domain 2 (Synthetic Operator):** `EMFF_STAGE20_PAIR_CPU_V1` (`3,456` roots, `0.0` GPU CU, `verdict = C_READY`, **`54/54` exact `ceiling_tie`** vs `SINGER`/`EDGE` — **strictly separated from Domain 1**; zero hardware end-to-end EM-Pairformer or LLM claims)
> - **Resource Accounting:** `ZERO_FABRICATED_JOULES = true` (strictly wall time, billed read counts $k$, and sealed bit widths)

Publication-ready **Paper B** package implementing Audit Section 12.1 strictly from archived verified repository artifacts (`research/stage9a/inputs.json`, `research/stage21_realrf_archive/results/stage21_o_results.json`, and `research/stage20_pairformer_cpu/results/stage20c_results.json`).

## Package Inventory

| File | Role |
| :--- | :--- |
| [`verify_paper_b_stats.py`](verify_paper_b_stats.py) | Independent statistical & numerical re-verification engine reading only the 3 archived repo JSONs and emitting [`verified_paper_b_tables.json`](verified_paper_b_tables.json). |
| [`verified_paper_b_tables.json`](verified_paper_b_tables.json) | 100% finite, deterministically reproduced numerical & statistical ledger for Domain 1 and Domain 2. |
| [`generate_paper_b_figures.py`](generate_paper_b_figures.py) | Headless `matplotlib` (`Agg`) figure generator emitting all 4 camera-ready figures (300-DPI `.png` + vector `.svg`) strictly from [`verified_paper_b_tables.json`](verified_paper_b_tables.json). |
| [`figures/fig1_level2_antishortcut_audit.png`](figures/fig1_level2_antishortcut_audit.png) / [`.svg`](figures/fig1_level2_antishortcut_audit.svg) | Domain 1 Two-Level Anti-Shortcut Audit: Level 1 (`0.500`) vs Literal Level 2 catching receiver-level leakage vs CTTC Phase-Pure fix (`0.500`, `100%` cov) + unstripped amplitude checks. |
| [`figures/fig2_cttc_pluto_hardware_replay.png`](figures/fig2_cttc_pluto_hardware_replay.png) / [`.svg`](figures/fig2_cttc_pluto_hardware_replay.svg) | Domain 1 CTTC `f708_snr10` beat-spur AUROC (`+33.42 pp` FER), 10-bin ECE (`5.8x` / `5.1x` lower than EVM), and Pluto matched-$k$ SER vs FER triage audit. |
| [`figures/fig3_usrp_lv5_early_late_and_r27.png`](figures/fig3_usrp_lv5_early_late_and_r27.png) / [`.svg`](figures/fig3_usrp_lv5_early_late_and_r27.svg) | Domain 1 Real USRP X310 LV5 verification: R22 `0.256 ms` 2-bit sealed Early/Late reversal, R27 2-witness vs 3-witness & common-fault rejection, and R26 `9/9` Fréchet bounds. |
| [`figures/fig4_stage20c_synthetic_phase_diagram.png`](figures/fig4_stage20c_synthetic_phase_diagram.png) / [`.svg`](figures/fig4_stage20c_synthetic_phase_diagram.svg) | Domain 2 strictly separated synthetic Stage 20C 18-grid heatmaps (`54/54 ceiling_tie` vs `RAW`/`Q4`/`LAG1`/`B0_phys` collapses), linear `g/4` phase error, and Suite 5 stress boundaries. |
| [`PAPER_B_MANUSCRIPT.md`](PAPER_B_MANUSCRIPT.md) | Complete publication-ready Paper B manuscript in Markdown. |
| [`PAPER_B_MANUSCRIPT.tex`](PAPER_B_MANUSCRIPT.tex) | Compilable LaTeX companion manuscript linking the same verified tables and figures. |
| [`tests/test_paper_b_integrity.py`](tests/test_paper_b_integrity.py) | Standalone verification suite checking exact table reproduction, figure & link integrity, scientific honesty guardrails, repo hygiene (LF, UTF-8, zero host paths/emails/NaNs), and `SHA256SUMS`. |
| [`SHA256SUMS`](SHA256SUMS) | Exact LF-normalized SHA-256 manifest of every file in this package. |

## Reproduction & Verification

Run from the repository root (zero 4 GB SDR binaries and zero GPU compute required):

```bash
python -B publication/stage22_paper_b_hardware/verify_paper_b_stats.py
python -B publication/stage22_paper_b_hardware/generate_paper_b_figures.py
python -B -m unittest -v publication.stage22_paper_b_hardware.tests.test_paper_b_integrity
```

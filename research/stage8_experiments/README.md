# Stage 8 Executed Experiments: Gate 1 (`Stage 8A` CPU + Real-SDR) & Gate 2 (`Stage 8B` Colab L4 `4B` Hard-Stop Audit)

This directory contains the complete, reproducible experimental execution scripts and raw verified JSON results for the pre-registered Stage 8 Optimal Experimental Protocol (`research/stage8_math_optimal/protocol/STAGE8_OPTIMAL_PROTOCOL.md`).

## Directory Map

| Path | Contents |
|---|---|
| [`REPORT.md`](REPORT.md) | Full empirical report: Stage 8A (`110/110` primary PASS across synthetic + real `OFDM_435`, `PLUTO_850`, `CTTC_X310`), Stage 8B-0 zero-GPU multi-tap Schur/BLUE fusion, Stage 8B-1 (`4B`) strict host-advantage results across all 7 T20 arms, and honest Stage 8B-2 (`4B`) hard-stop diagnostic |
| [`stage8a/`](stage8a/) | Single-thread CPU + Real-SDR scripts (`stats_contract_s8.py`, `run_8a1_m8.py`, `run_8a2_m9_m5.py`, `run_8a3_m6_m7.py`) |
| [`stage8a/results/`](stage8a/results/) | Verified Stage 8A JSON outputs (`results_8a1.json`, `results_8a2.json`, `results_8a3.json`, `stage8a_gate_summary.json`, `0` NaN/Inf) |
| [`stage8b/`](stage8b/) | Stage 8B GPU/CPU suite (`run_8b0_preflight.py`, `stage8b_benchmarks.py`, `run_8b1_colab.py`, `run_8b2_colab.py`, `test_8b_dryrun_cpu.py`) |
| [`stage8b/results/`](stage8b/results/) | Stage 8B-0 JSON preflight (`results_8b0_json_preflight.json`) + live NVIDIA L4 `Qwen/Qwen3.5-4B` results (`stage8b1_4b_results.json`, `stage8b2_4b_results.json`) |
| [`MANIFEST.sha256`](MANIFEST.sha256) | Cryptographic SHA-256 manifest covering every file in `research/stage8_experiments/` |

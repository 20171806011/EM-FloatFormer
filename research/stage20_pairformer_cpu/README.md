# Stage 20C (`EMFF_STAGE20_PAIR_CPU_V1`) — Locked 3,456-Root CPU/PyTorch Physical Operator Pre-Audit

**Contract:** `EMFF-S20-21-A63-v1` (Sections 2.1–2.3 and 6.1–6.5)  
**Domain:** `EMFF_STAGE20_PAIR_CPU_V1`  
**Verdict:** **`C_READY`** (`0.0` GPU CU; CPU FP64/complex128, `batch = 1`, zero training, zero validation hyperparameter tuning)

> **Scope & Honesty Boundary:** `C_READY` certifies readiness of the standalone CPU physical operator in this locked synthetic domain only. It does **not** authorize Stage 20A/B GPU runs, does **not** replace A/B or act as a 3rd blind arm, and makes **no inferential superiority claim** over `SINGER` or `EDGE` where all directional arms saturate at the `64/64` ceiling (`54/54` ceiling ties under `F/MF`).

---

## 1. Package Layout

| Module / Artifact | Role |
|---|---|
| [`__init__.py`](__init__.py) | Public package exports |
| [`data_s20c.py`](data_s20c.py) | Locked `EMFF_STAGE20_PAIR_CPU_V1` SHA-256[:16] PCG64 seeding, `{7,9,12,15}` geometry, `floor(nslot/2)` CFO split, whole-page AWGN, exact `int16/2048` ADC & `rot_q4` power invariance, C1/CAB/C2+CF64 panels, dual independent oracles (O1 generator + O2 raw-IQ derotation) |
| [`operators_s20c.py`](operators_s20c.py) | Shared full-page (`F`) localizer & Parseval DFT audit, known-window (`K`) slicing, 4 locked derotators (`RAW`, `LAG1`, `Q4`, `MF`), 4 locked graph arms (`EDGE`, `SINGER`, `LOOP_ONLY`, `EM2`), unified discrete & continuous star readouts, non-competing `B0_phys` and `oracle_exact_timing_cfo` references |
| [`negatives_and_host_iface_s20c.py`](negatives_and_host_iface_s20c.py) | 5 mandatory negative/stress suites (`split=neg:*`, 64 roots each), numerical invariance fixture & fixed-branch FP64 autograd probe, frozen 12-row `307 -> 2560` BF16 host adapter tensor audit (`Qop` QR seed `20307`, `0` trainable params) |
| [`run_stage20c.py`](run_stage20c.py) | Complete 18-grid (`3,456` roots) + controls + negative suites + host audit + latency runner |
| [`tests/test_stage20c.py`](tests/test_stage20c.py) | Comprehensive `unittest` verification & repo-hygiene suite (`10/10 OK`) |
| [`results/stage20c_results.json`](results/stage20c_results.json) | Complete 100% finite JSON ledger with all 18 grids, 2x2 McNemar tables, per-edge error breakdowns, negative suites, invariance/autograd, and host audit |
| [`SHA256SUMS`](SHA256SUMS) | Exact LF SHA-256 digest manifest for every file in the package |

---

## 2. Gate Verdict & Runtime Summary

| Gate Criterion (Contract Section 6.4) | Result | Threshold | Status |
|---|---|---|---|
| Dual independent oracles (O1 + O2) across all 3,456 roots | `3456 / 3456` | `100%` | PASS |
| Exact `int64` / `FP32` / `FP64` `rot_q4` power invariance | `0` violations | `0` | PASS |
| `POWER0`, `POWERR`, `NULL` end-to-end from raw IQ (all 18 grids x 3 panels + CF) | `0 / 64` everywhere | Strict `0 / 64` | PASS |
| Mandatory Suites 1–4 + numerical invariance + autograd + 12-row host audit | All passed | All `True` | PASS |
| Primary `F / MF / EM2` min localization strict (54 cell x panel) | **`64 / 64`** | `>= 57 / 64` | PASS |
| Primary `F / MF / EM2` min joint discrete strict (54 cell x panel) | **`64 / 64`** | `>= 57 / 64` | PASS |
| Primary `F / MF / EM2` min `C2 CF` (2 base + 11 extra) strict (18 cells) | **`64 / 64`** | `>= 57 / 64` | PASS |
| **Final Verdict** | **`C_READY`** | — | **PASS** |

- **Environment:** Python `3.12.7`, NumPy `1.26.4`, PyTorch `2.12.1+cpu`, `batch = 1`, `complex128 / float64`, `0.0` GPU CU.
- **Single-thread `batch = 1` CPU latency (`64` C2 pages):**
  - Primary `F / MF / EM2`: `p50 = 35.21 ms/page`, `p95 = 40.28 ms/page`, `mean = 34.38 ms/page`
  - Full 16-arm sweep (`4 derotators x 4 graph arms`): `p50 = 92.58 ms/page`, `p95 = 105.30 ms/page`
- **Total full-suite wall time (6 workers, 3,456 roots + all controls & suites):** `680.65 s`; peak traced Python memory `32.21 MiB`.

---

## 3. Full 18-Grid Results (`3,456` Roots: `F` Joint Strict `/ 64`)

### 3.1 `EM2` vs. `SINGER`, `EDGE`, `LOOP_ONLY`, Cross-Derotators, `K`, `B0_phys`, and Oracle

| `g` (rad) | SNR (dB) | Panel | `F/MF/EM2` | `F/MF/SINGER` | `F/MF/EDGE` | `F/MF/LOOP` | `F/RAW/EM2` | `F/LAG1/EM2` | `F/Q4/EM2` | `K/MF/EM2` | `B0_phys` (ref) | `Oracle` (ref) | `C2 CF` (EM2/SNG/EDG) |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.00` | `0` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 0 / 2 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 64 / 64 / 64 |
| `0.00` | `10` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 1 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 |
| `0.00` | `20` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 6 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 |
| `0.25` | `0` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 0 / 1 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 64 / 64 / 64 |
| `0.25` | `10` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 3 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 |
| `0.25` | `20` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 3 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 |
| `0.50` | `0` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 0 / 1 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 64 / 64 / 64 |
| `0.50` | `10` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 |
| `0.50` | `20` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 5 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 |
| `1.00` | `0` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 0 / 1 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 64 / 64 / 64 |
| `1.00` | `10` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 1 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 |
| `1.00` | `20` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 8 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 |
| `2.00` | `0` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 0 / 3 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 64 / 64 / 64 |
| `2.00` | `10` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 |
| `2.00` | `20` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 0 / 3 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 |
| `4.00` | `0` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / **0** | 0 / 0 / 0 | 0 / 3 / 0 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / 64 | 64 / 64 / 64 |
| `4.00` | `10` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / **0** | 0 / 3 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / **0** | 64 / 64 / 64 | 64 / 64 / 64 |
| `4.00` | `20` | C1 / CAB / C2 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / 64 | 0 / 0 / 0 | 64 / 64 / **0** | 0 / 10 / 0 | 64 / 64 / 64 | 64 / 64 / 64 | 64 / 64 / **0** | 64 / 64 / 64 | 64 / 64 / 64 |

**Key Mechanistic Takeaways (Honest Reporting):**
1. **Exact Ceiling Tie (`EM2` vs. `SINGER` vs. `EDGE` under `F/MF`):** All three directional arms achieve `64/64` on all 54 `(grid, panel)` cells and all 18 `C2 CF` cells (both discrete star and continuous star), yielding `54/54` exact `ceiling_tie` (`[0, 0, 0, 64]`, `p = 1.0`). No superiority of `EM2` over `SINGER` or `EDGE` is claimed on this grid.
2. **Sharp Cross-Derotator Separation (`MF` vs. `RAW`, `LAG1`, `Q4`):**
   - `LAG1` fails (`0/64` on C1/C2 everywhere) because 1-sps white QPSK has zero lag-1 expectation.
   - `Q4` collapses at `0 dB` (`0/64` on C1/C2 across all `g`) due to 4th-power noise amplification, while recovering `64/64` at `10/20 dB` within its `|omega| < pi/4` principal band.
   - `RAW` collapses on `C2` at `g = 4.0 rad` (`0/64` at `0/10/20 dB`, exact McNemar `p = 1.084e-19` vs `MF`) because the half-window center offset `tau = +/-128` induces a `+/-g/4 = +/-1.00 rad > pi/4` phase bias on `h0`/`h1` (`2.00 rad > pi/2` inter-half phase shift flipping all 4 cross-CFO edges negative!). Meanwhile `MF` holds `h0` phase error flat at `0.043 / 0.013 / 0.0038 rad` (`0 / 10 / 20 dB`) across all `g in [0, 4]`.
3. **Localization & `B0_phys` Contrast:** `F/MF/EM2` matches `K/MF/EM2` (`64/64` vs `64/64`) across all 54 cells, whereas `B0_phys` fails completely at `0 dB` (`0/64` across all 18 `0 dB` entries because empty noise blocks exceed its `0.50` power threshold) and on `C2` at `g = 4.0 rad` (`0/64`).

---

## 4. Mandatory Negative Suites, Invariance/Autograd, Stress Map, and Host Adapter Audit

| Suite / Audit | Headline Quantitative Result | Status |
|---|---|---|
| **Suite 1 (`neg:suite1_algebra_gauge`, `n=64`)** | Rank-1 `|W-1| <= 7.57e-17`; C4 gauge diff `0.0`; tree fix err `6.02e-36`; tree `NO_CYCLE` `64/64`; `h1` jump & orientation-flip identical `LOOP_ONLY` inputs `64/64`; formal abstain `64/64` | PASS |
| **Suite 2 (`neg:suite2_edge_defect_01i`, `n=64`)** | Edge-space `(0,1)*i` non-IQ control: affected `|1-W| = 1.4142 > 0.5`, unaffected `0.0`; paired `LOOP_ONLY` detection **`64/64`** | PASS |
| **Suite 3 (`neg:suite3_abstention`, `n=64`/case)** | `all_zero`: `0/64`; `pure_noise` (0 & 10 dB): `0/64` (`0` valid edges); `missing_node`: `64/64` jump/comp abstain; `independent_pilots`: `64/64` abstain (`0` false edges); `wrong_clock_1slip`: `64/64` jump abstain (`0` slot-1 edges, `192/192` remaining edges); `cab_decoy`: `64/64` decoy abstain & `64/64` identifiable `(u,v)`; `disjoint_two_components`: `64/64` `SINGER` & `EM2` cross-component abstain | PASS |
| **Suite 4 (`neg:suite4_cfo_alias_clock_twin`, `n=64`/case)** | Common CFO `0.15pi, 0.35pi, 1.05pi`: `64/64` refused under `|nu| > 0.05` admission contract, alias hidden on 128-aligned (`64/64` naive) & exposed on `+i`-shifted (`0/64` naive at `0.35pi, 1.05pi`); local diff `1.15pi`: wrapped `7.99e-5 rad`, unwrapped `2pi`, `64/64` refused, naive `0/64` (half-int `pi` intercept); free-running clock (`g=4`): `UNIDENTIFIABLE`, naive `0/64` strict; twin-emitter (`+/-1/L` swap): `max_obs_diff = 0.0`, `0/64` paired | PASS |
| **Suite 5 (`neg:suite5_stress_map_no_gate`, `n=64`/case)** | **No pass gate (honest stress map):** `gap=0` & `gap=1`: `F/MF/EM2 = 64/64` vs `B0_phys = 0/64`; `single_slot_fading` (`amp in [0.25, 0.60]`): `F/MF/EM2 = 0/64` (`0` false accepts — explicit `psi >= 0.20 max_psi` gate rejects heavily faded slot), `B0_phys = 0/64`, `K/MF/EM2 = 64/64`; multiscale bank (`hop=64`, never peeks at true `W`): `half_overlap` scale+loc `42/49/36/58 / 64`, `nonoverlap` `20/20/15/20 / 64` (flat normalized `s` across equal-amplitude non-overlapping scales), **`0`** pair `(2,3)` false accepts throughout | STRESS |
| **Numerical Invariance & Autograd (`64 C2 x 8 phases`)** | `0` discrete branch changes (FP64 & FP32); FP64 max diffs: edges `1.08e-8`, EM2 `7.40e-9`, `C` `3.39e-11`, `Z_f64` `1.08e-8` (`<= 1e-6`); `Z_f32` (`c64` rot) `5.36e-7` (`<= 1e-5`); Parseval `1.11e-15`, conj `0.0`, rank-1 `7.83e-15`, tree `1.11e-16` (`<= 1e-10`); fixed-branch FP64 autograd finite & nonzero `64/64` on input and both `0.65` layers (`h0` & `full`) | PASS |
| **Frozen 12-Row Host Adapter (`Stage20CHostAdapter`)** | `Z[1, 12, 307]` FP32 -> `X[1, 12, 2560]` BF16, `0` trainable params, `Qop` seed `20307` ortho `5.36e-7 <= 1e-5`, BF16 recovery max err `1.18e-3 <= 0.05`, min CF BF16 diff `0.0286`, global U(1) BF16 diff `0.0`, `POWER0/POWERR/NULL` `16/16` byte-identical (`diff = 0.0`), unused cols `0.0`, `-0.0` count `0` | PASS |

---

## 5. Reproduction Commands

Run from the parent directory containing `stage20_pairformer_cpu/`:

```bash
# 1. Run full locked 3,456-root grid, controls, negative suites, invariance/autograd, and host tensor audit
PYTHONDONTWRITEBYTECODE=1 python -B -m research.stage20_pairformer_cpu.run_stage20c

# 2. Run unit test & repo hygiene suite
PYTHONDONTWRITEBYTECODE=1 python -B -m unittest -v stage20_pairformer_cpu/tests/test_stage20c.py
```

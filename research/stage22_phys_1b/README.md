# Stage 22B (`stage22_phys_1b`): `1B-T` Prompt-Blind EM-Pairformer Interface, CFO Identifiability & `B2-comp` Shortcut Census

**Domain:** `EMFF_STAGE22_PHYS_1B_V1` (`EMFF-S22-1B-T-V1`)  
**Primary Deployable Frontend:** `T_EM2` (Stage 20C `F/MF/EM2` mapped into the canonical `352`-token Stage 20/22A `B-Struct` table)  
**Compute:** `0.0` GPU CU (CPU FP64/complex128, offline cached `Qwen/Qwen3.5-4B @ 851bf6e8` tokenizer)

> **Honesty & Scope Boundary:** `T_ORACLE` (known exact timing and CFO) is strictly diagnostic-only and NEVER reported as a deployable system. On the 12-cell synthetic CPU audit, `T_EM2`, `T_SINGER`, and `T_EDGE` under `F/MF` all saturate at `64/64` (`100%` discrete state match); where `T_EM2` separates structurally from `T_SINGER` is on single-half non-closed loop anomalies (`(0,1)*i`), where `T_EM2` preserves non-trivial loop holonomy (`|1 - W| = 0.351`, raw `T_EDGE` `1.414`) while `T_SINGER` forces rank-1 closure (`|1 - W| = 4.44e-16 < 1e-12`).

---

## 1. Package Layout

| File | Purpose |
|---|---|
| [`__init__.py`](__init__.py) | Locked Stage 22B constants and frontend roster |
| [`b2_shortcut_census.py`](b2_shortcut_census.py) | Deliverable 1: Exhaustive 4-node directed edge-pair shortcut census (`E12`, `E16`), Stage 19/20/20C generator audit, empirical noisy discrete potential identity sweep (`0, 5, 10, 20 dB` × `g in {0, 2, 4}`), and `B2_NONDEG64` certification/builder |
| [`cfo_identifiability_audit.py`](cfo_identifiability_audit.py) | Deliverable 2: Exact `< 1e-14` CFO vs. node-gauge non-identifiability theorem, Stage 20C intra-burst `MF` gauge-breaking audit, `RAW` critical threshold (`g_c = pi`) & Nyquist/Q4 aliasing audit |
| [`CFO_IDENTIFIABILITY_SPEC.md`](CFO_IDENTIFIABILITY_SPEC.md) | Mathematical specification and Lean 4.36.0 (`mathlib4`) signature blueprint for future Cloud-CI formalization |
| [`frontend_1bt.py`](frontend_1bt.py) | Deliverable 3A: Strict runtime-isolated `PromptBlindPhysicalFrontend1BT` sealing `table_sha256` before late queries across all 5 frontends (`T_EM2`, `T_B0_PHYS`, `T_SINGER`, `T_EDGE`, diagnostic `T_ORACLE`) in exact `352`-token `B-Struct` schema |
| [`panels_1bt.py`](panels_1bt.py) | Paired physical panel & Stage 20/22A Section 2.4 late-query builders (`B1`, `AB`, `B2_JUMP`, `B2_COMP`, `B2_NONDEG64`) |
| [`run_stage22_1b_cpu.py`](run_stage22_1b_cpu.py) | Deliverable 3B: Full 12-cell CPU exact-match, real `352`-token parity, negative control, and deterministic conditional bound audit runner |
| [`eval_1bt_frozen_host.py`](eval_1bt_frozen_host.py) | Deliverable 3C: Ready-to-run frozen-host paired CLI (`--lora-ckpt` / `--mock`) computing `Delta_phys` and `Delta_robustness` on identical physical roots, noise draws, queries, and option maps |
| [`tests/test_stage22_phys_1b.py`](tests/test_stage22_phys_1b.py) | Full `unittest` verification & strict repository hygiene suite |
| [`results/b2_shortcut_census.json`](results/b2_shortcut_census.json) | Deliverable 1 machine-readable census ledger |
| [`results/cfo_identifiability_audit.json`](results/cfo_identifiability_audit.json) | Deliverable 2 machine-readable identifiability & collapse ledger |
| [`results/stage22_1b_cpu_audit.json`](results/stage22_1b_cpu_audit.json) | Deliverable 3 full 12-cell CPU & real-tokenizer audit ledger |
| [`SHA256SUMS`](SHA256SUMS) | Pure-LF SHA-256 manifest of all package files |

---

## 2. Headline Verified Results

### 2.1 Deliverable 1 — `B2-comp` Algebraic Shortcut Census & `B2_NONDEG64`
- **Exhaustive 4-node directed edge-pair spaces (`4^4 = 256` $\mathbb{Z}_4^4$ states):**
  - **12-edge no-self-loop (`144` pairs):** `72/144 = 6/12 = 50.0%` collapsible (`reverse`: `12`, `duplicate`: `12`, `telescoping`: `48`); remaining `72/144` split into `shared_node_non_telescoping` (`48`, 1-bit parity leak, max 1-edge Bayes ceiling `0.50`, MI `1.0` bit) and `four_distinct_nodes` (`24`, max 1-edge Bayes ceiling `0.25`, MI `0.0` bits).
  - **16-edge with-self-loop (`256` pairs):** `184/256 = 71.875%` collapsible (`both_self_loop`: `16`, `one_self_loop`: `96`, plus `12 + 12 + 48 = 72`); non-collapsible remainder `72/256 = 28.125%`.
- **Read-only audit of actual Stage 19, Stage 20A/B, and Stage 20C generators (`n = 64` roots each):** `comp1` is `100%` `four_distinct_nodes` (Bayes ceiling `0.25`), `comp2` is `100%` `shared_node_non_telescoping` (Bayes ceiling `0.50` via `pi[0]->pi[3]` parity leak), and `0%` are fully 1-edge collapsible.
- **Empirical discrete potential identity $k(u\to v)+k(v\to z) \equiv k(u\to z) \pmod 4$ (`n = 64` roots × `24` triples/cell across `0, 5, 10, 20 dB` × `g in {0, 2, 4}`):**
  - `EM2`, `SINGER`, `EDGE` (`F/MF`): `1.000` identity AND `1.000` truth-exact on all 12 cells.
  - `B0_phys`: collapses to `0.000` valid triples at `SNR = 0 dB` (all `g`); at `g = 4.0 rad, SNR in {5, 10, 20} dB`, `B0_phys` satisfies the discrete cocycle `1.000` while matching ground-truth edges **`0.000`** (`gauge_shifted_coboundary_rate = 1.000`).
- **`B2_NONDEG64` certification:** Verified across all `24` $S_4$ permutations × `64` $\mathbb{Z}_4^3$ quotient states × `4` deltas × `12` directed edges (`1,152` fiber audits): exact `16/64` uniform marginals, exact `4/16` uniform single-edge fibers, max 1-edge Bayes ceiling `0.25`, max 1-edge MI `0.0` bits.

### 2.2 Deliverable 2 — CFO vs. Node-Gauge Identifiability
- **Exact edge-only gauge non-identifiability (`n = 256` trials):** Under $\phi'_i = \phi_i - \delta \tau_i$, $g' = g + \delta$, edges $c_{ij}$ (clean and defective), triangle Wilson holonomies $W_{ijk}$, single-half coboundaries, and all edge-only graph arms (`EM2`, `SINGER`, `LOOP_ONLY`) are invariant with `overall_max_abs_diff = 3.54e-15 < 1e-14`.
- **Stage 20C gauge-breaking observable:** `operators_s20c.py` (`_compute_pair_cross_and_dens` + `run_derotator("MF", ...)`) breaks gauge degeneracy using the time-resolved intra-burst cross-correlation sequence $c_{ij}[t] = \overline{F_i[t]} F_j[t]$ on centered $\tau[t] = t - 255.5$ (`single_snapshot_edge_max_abs_diff = 0.0`, `mf_world_b_max_nu_err = 0.0` noiseless).
- **Stripping `MF` (`RAW` vs `MF`, `10 dB`, `n = 32`):** Sharp phase transition at exact critical threshold $g_c = \pi \approx 3.1416\text{ rad}$ (`RAW` `B2-jump`: `32/32` at `g<=2.0`, `31/32` at `3.0`, `2/32` at `pi`, `0/32` at `3.25` and `4.0`; `MF`: `32/32` everywhere).
- **Beyond-Nyquist aliasing (`dw/pi in {1.05, 1.15}`):** Half-integer centered $\tau[t]$ yields exact $e^{i 2\pi \tau[t]} = -1$ $\pi$-inversion (`0/32` naive exact, `32/32` $\pi$-flipped), while admission gating (`|nu| > 0.05`) refuses `32/32`.

### 2.3 Deliverable 3 — `1B-T` Real `352`-Token Parity & `B0_phys` Collapse vs. `T_EM2` Survival
- **Real cached tokenizer (`Qwen/Qwen3.5-4B @ 851bf6e8`):** All **`38,046`** unique tables across all 12 cells, 5 panels, 5 frontends, and controls tokenize to **exact constant length `352` tokens**, `100%` injective, `0` BPE boundary merges.
- **Prompt-blind isolation & non-erasure:** `F_phys(X, q1) == F_phys(X, q2) == F_phys(X)` verified for all deployable frontends; `POWER_68` & `NULL_68` achieve `0/64` strict pass and `100%` twin `table_sha256` byte-identity everywhere.
- **Selected `B0_phys` collapse vs. `T_EM2` survival cells (`n = 64` roots/panel/cell):**

| `g` (rad) | SNR (dB) | Panel | `T_B0_PHYS` Rule | `T_EM2` Rule | `T_B0_PHYS` State Match | `T_EM2` State Match | `T_EM2` `<=2` LSB | Exact McNemar `p` |
|---:|---:|---|---:|---:|---:|---:|---:|---:|
| `0.0` | `10.0` (Clean) | `B1 / AB / B2_JUMP / B2_COMP / B2_NONDEG64` | `64 / 64 / 64 / 64 / 64` | `64 / 64 / 64 / 64 / 64` | `1.000` all | `1.000` all | `0.56–0.77` | `1.00` |
| `0.0` | `0.0` | All 5 panels | `0 / 0 / 0 / 0 / 0` | `64 / 64 / 64 / 64 / 64` | `0.000` all | `1.000` all | `0.00–0.14` | `1.08e-19` |
| `2.0` | `5.0` | All 5 panels | `64 / 64 / 64 / 64 / 64` | `64 / 64 / 64 / 64 / 64` | `1.000` all | `1.000` all | `0.09–0.38` | `1.00` |
| `4.0` | `0.0` | All 5 panels | `0 / 0 / 0 / 0 / 0` | `64 / 64 / 64 / 64 / 64` | `0.000` all | `1.000` all | `0.02–0.13` | `1.08e-19` |
| `4.0` | `5.0` | `B2_JUMP / B2_COMP / B2_NONDEG64` | `0 / 0 / 19` | `64 / 64 / 64` | `0.000` all | `1.000` all | `0.09–0.11` | `1.08e-19` / `5.68e-14` |
| `4.0` | `10.0` | `B2_JUMP / B2_COMP / B2_NONDEG64` | `0 / 0 / 22` | `64 / 64 / 64` | `0.000` all | `1.000` all | `0.58–0.69` | `1.08e-19` / `4.55e-13` |
| `4.0` | `20.0` | `B2_JUMP / B2_COMP / B2_NONDEG64` | `0 / 0 / 19` | `64 / 64 / 64` | `0.000` all | `1.000` all | `1.000` all | `1.08e-19` / `5.68e-14` |

*(At `g = 4.0, SNR >= 5 dB`, `B2_NONDEG64` gives `T_B0_PHYS` ~`1/3` = `19–22/64` when both disjoint edges happen to land inside same-CFO pairs `{(+,+),(-,-)}`, whereas `B2_JUMP` and `B2_COMP` collapse to `0/64`.)*

---

## 3. Reproduction Commands

```bash
# 1. Full 12-cell CPU audit + Deliverables 1 & 2 JSON generation
python -B research/stage22_phys_1b/run_stage22_1b_cpu.py

# 2. Full unit test & repository hygiene suite
python -B -m unittest -v research.stage22_phys_1b.tests.test_stage22_phys_1b

# 3. Frozen-host paired evaluation (CPU --mock or GPU --lora-ckpt)
python -B research/stage22_phys_1b/eval_1bt_frozen_host.py --mock --n-roots 2 --device cpu --dtype float32
# GPU with frozen Stage 22A LoRA checkpoint:
# python -B research/stage22_phys_1b/eval_1bt_frozen_host.py --lora-ckpt <path_to_lora.pt> --device cuda --dtype bfloat16 --n-roots 64
```

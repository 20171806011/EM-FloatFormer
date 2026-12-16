# Stage 15 · Track C (Dual-Exam Segregation & LV5 RF Bridge) + Reduced Track A (Zero-Training Diagnostics)

This package operationalizes the joint **Antigravity × GPT-6.3 Astra `persistent`** postmortem decision ([research/dec16-dot-v42-v50-0p5b-postmortem](https://github.com/20171806011/EM-FloatFormer/tree/research/dec16-dot-v42-v50-0p5b-postmortem/research/dec16-dot-v42-v50-0p5b-postmortem), commit `8ddcbbf5`) with **zero new training, zero GPU compute (0 CU), zero private checkpoint substitution, and zero holdout access**.

---

## 1. Track C — Strict Dual-Exam Segregation & LV5 Controlled RF Bridge (`track_c/`)

One shared complex baseband physical world (`8,192`-sample complex I/Q pages) feeds two **strictly segregated** evaluation suites plus a finite-budget theoretical bridge. Cross-exam pooling or substitution is enforced as a hard runtime error (`assert_no_cross_exam_conflation`).

| Track | Scientific Scope | Deterministic CPU Baseline (`results/track_c_summary.json`) |
|---|---|---|
| **Exam 1 (`exam1_codeword_stress`)** | Coherent QPSK codeword identity, Edit-2 near-foil rejection vs IID foils, P↔Q swap binding, and exact `+13`-bin translation across `4..12 SPS` (`20 dB` & `8 dB`). | Independent C4 likelihood witness: **`18/18` roots** (`324/324` core, `108/108` Edit-2 rejected, `108/108` IID rejected, `108/108` swaps, `36/36` exact `+13`-bin shifts, `min |log BF| = 19.47`). `learned_host_evaluated = false` (`strict_pass_roots = 0`). |
| **Exam 2 (`exam2_physical_inference`)** | Continuous physical understanding: amplitude ratio counterfactual (`±6 dB`), signed CFO flip (`±df`), relative delay shift (`+d`), C5 relative phase chirality with **exact pointwise power-only collision pairs**, and physical unidentifiability abstention. | Analytical physical reference: **`24/24` roots** (`24/24` amplitude, `24/24` CFO flip, `24/24` delay shift with `0`-sample max error, `24/24` C5 coherent phase flip with **`24/24` exact power-only collisions**, `3/3` unidentifiable abstentions & `4/4` matched solvable controls). `learned_host_evaluated = false`. |
| **LV5 Bridge (`lv5_rf_budget_bridge`)** | Exact rational verification of `H = (a, b, s)`, `p_old = 1/10`, `B = 2` bits, `R = 0` vs `R = 1` shared noisy late read (`q* = 89/180`), mapped to controlled BPSK baseband RF (`12,000` trials/regime). | **6/6 exact rational anchors verified** (zero float tolerance). On controlled BPSK bench: `R=0` (`J = 0.410 ≤ 0.50`) vs independent fresh TX at `q=0.1` (`J = 0.726` vs exact `0.729`); same-coordinate MRC fresh TX (`96.3%` bit / `J = 0.778`) vs literal replay trap (`89.7%` / `J = 0.724`); cross-carrier common-mode interference (`ρ = 0.95`) measurably breaks i.i.d. (`J` rises above i.i.d.); post-cutoff `q = 0.495 > 89/180` confirms marginal-optimal `J = 0.0` vs joint-optimal `J = 0.411`. |

---

## 2. Reduced Track A — Zero-Training Paired Same-Input Diagnostics (`track_a/`)

Implements the exact zero-training diagnostic architecture from `CPU-DESIGN.md` with **no refitting, no threshold retuning, and no substitution of cold weights for private checkpoints**:

1. **Engineered 4-Arm Calibration (`comparator_4arm.py`)**: Nested same-input ladder `A_raw -> B_gain -> C_gain_blocks -> D_gain_blocks_phase` passes all 6 isolation regimes (`gain_only 0->4`, `blocks_only 0->4`, `phase_only 0->4`, `joint 4/4`, `joint_weak_edits` separates IID `24/24` from weak Edit-2 `0/24`).
2. **Realistic 192-Symbol (12×16 QPSK) Upstream Soft-Feature 4-Arm Audit (`results/track_a_summary.json`, 8 roots/SNR)**:
   - **`20 dB`**: `A_raw / B_gain / C_gain_blocks` all score **`0/8` strict roots** (slot rank `41–47/96`), whereas **`D_gain_blocks_phase` jumps to `8/8` strict roots** (`96/96` slot rank, `48/48` Edit-2 rejected, `48/48` IID rejected; mean MSE separable `0.0055 < 0.0234`; read-only top-2 residual `0.0418 < 1.7693`). Confirms that linear block averaging is *not* universally impossible at high SNR once gain, block order, and global C4 phase are aligned.
   - **`8 dB`**: `D_gain_blocks_phase` recovers **`95/96` slot ranking** and **`48/48` IID rejection (100%)**, yet strict core roots drop to **`3/8`** (`44/48` Edit-2 rejected; positive max mean MSE `0.0891 >` near-foil min `0.0836`; even naive read-only top-2 residual overlaps `1.5486 > 1.0255`). This directly contrasts with Exam 1's exact C4 discrete-constellation Bayes factor witness (`18/18` roots, `min |log BF| = 19.47`), isolating why `8 dB` Edit-2 verification requires exact coherent constellation likelihood rather than generic Euclidean pooling.
3. **Frozen Private Checkpoint Adapter**: `evaluate_frozen_checkpoint_adapter()` enforces `BLOCKED_NO_PRIVATE_CHECKPOINT` unless externally authorized private V49/V50 checkpoints and paired panels are explicitly supplied.
4. **3-Stage Decoupled Host Audit (`host_3stage_decoupler.py`)**: Provides a reusable Presence (`YES/NO` legal rate + logit AUROC) → Slot (`P` vs `Q` & single-slot collapse detector) → Orthogonal Address classifier for future 0.5B/4B head-to-head comparisons, alongside a transparent retrospective ledger pinned to public commits `00c7d0ce`, `3f92f6c5`, and `81475836`.
5. **Exact Comparator Gradient & Algebraic Obstruction Verification (`grad_and_algebra_checks.py`)**: Re-verifies V49/V50 analytic vs PyTorch autograd gradients (`max residual = 1.49e-8`, V50 masked bias gradient exact zero, `0.13^2` quadratic logit scaling), balanced-ray `c = 0` loss minimum, global-vs-per-block C4 `[0,1,2,3]` vs `[0,1,3,0]` irreducibility + 2-block scalar-folding XOR contradiction, `0.13*tanh` symmetric mixture collision, and aperiodic autocorrelation collision `(1,1,i,-1)` vs `(1,i,-1,-1)`.

---

## 3. Offline Reproduction & Verification

Run from the repository root (CPU-only, zero GPU, deterministic):

```bash
python -B research/stage15_track_ca/track_c/run_track_c_suite.py --lv5-trials 12000 --out research/stage15_track_ca/results/track_c_summary.json
python -B research/stage15_track_ca/track_a/run_track_a_suite.py --roots-per-snr 8 --out research/stage15_track_ca/results/track_a_summary.json
python -B -m unittest discover -s research/stage15_track_ca/tests -p "test_*.py" -v
```

Verify repository hygiene and Stage 10 immutability compliance:

```bash
python -B -m unittest discover -s scripts/ci -p "test_*.py" -v
python -B scripts/ci/verify_manifests_and_hygiene.py
```

---

## 4. Strict Scope Boundaries

- No new model training, no GPU usage (`0 CU`), no opening of sealed holdout splits, and no modification to immutable historical directories (`research/stage8_*`–`research/stage14_open_signal`, `.github/workflows`).
- Controlled baseband simulations and calibration fixtures are **not** measured field RF reliability, hardware SDR joule measurements, or replays of unretained private V42–V50 weight snapshots.

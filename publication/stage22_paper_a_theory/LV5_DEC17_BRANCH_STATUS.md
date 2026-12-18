# Independent Audit of `lv5-open-dec17 @ b4ef0414` vs. Verified `HEAD @ dad4d52c`

> **Audit Mode**: Strictly read-only inspection via `git ls-tree`, `git cat-file`, and `git show` against the local Git object store. Zero local `lean`/`lake`/`elan` execution; zero modifications to `research/`, `docs/`, or `.github/`.

---

## 1. Git Object-Store Availability & Branch Topology

| Check | Observed Fact |
|---|---|
| Target commit SHA | `b4ef0414c6b1576ae838580fe787607f4f1d5169` (`LV5 R30: prove when world switches erase the advantage of local reads`, `2026-12-17 22:33:18 +0800`) |
| Present in local Git object store? | **YES** (`git cat-file -t b4ef0414` -> `commit`) |
| Remote ref `origin/research/lv5-open-dec17` present? | **NO** (`git rev-parse --verify origin/research/lv5-open-dec17` fails; the commit is instead reachable on `origin/research/dec17-lv5-r200-law-address-milestone` and its local successor `research/dec18-lv5-r201-noisy-amortization-persistent` at `578dac7a`). |
| Ancestor of / merged into `HEAD` (`dad4d52c`)? | **NO** (`git merge-base --is-ancestor b4ef0414 HEAD` is `False`; local object store has no common merge-base because the `b4ef0414` lineage is shallow-rooted at `d4ede894`). |
| Present in `HEAD` working tree (`research/lv5-open-dec17/`)? | **NO** — `research/lv5-open-dec17/` does not exist on `dad4d52c` (`stage22/theory`). |
| Local commit chain visible in object store | 5 commits: `d4ede894` (R26) -> `74600bdf` (R27) -> `ccfb98f1` (R28) -> `1c953bbb` (R29) -> `b4ef0414` (R30). |

---

## 2. Complete Tree & Round Inventory (`b4ef0414:research/lv5-open-dec17/`)

At `b4ef0414`, `research/lv5-open-dec17/` contains **314 files** organized across four locations:

| Subdirectory | File Count | Contents |
|---|---:|---|
| `(root)` | 34 | `README.md`, `RESULT.zh.md` (Round 1 summary), `VERIFY.md`, `MenuBinaryCore.lean`, `ROUND2.zh.md` .. `ROUND30.zh.md` (29 numbered round files = 30 rounds total), and root menu checker assets. |
| `adaptation/` | 113 | `Credit.lean`, `lean.log`, online credit/accounting specs (`PROTOCOL.md`, `DRIFT_REGRET.md`, `STRONG_STOP.md`, `IQ_MARGIN.md` [R22], `IQ_PAIR_DEPENDENCE.md` [R26], `IQ_RESET_IDENTIFICATION.md` [R27], `IQ_LOCK.md`, `IQ_ONLINE.md`, etc.) + synthetic Python/JSON replays. |
| `information/` | 141 | 13 `.lean` files (including 2 duplicated files inside `matrix-chain/`), lean logs, `compound-z5/` (R26), `positive-switch/` (R27), `retrieval-locality/` (R28), `adaptive-target/` (R29), `drift-with-local-reads/` (R30), `phase-benchmark/` (R25), and synthetic Python/JSON audits. |
| `intervention/` | 26 | Menu-packing and timing-randomization specs (`AUDIT.md`, `COMPOSE.md`, `DIRECTED.md`, `FAMILIES.md`, `MARGINALS.md`, `ONLINE.md`, `REUSE.md`, `SIGNALS.md`) + synthetic Python/JSON replays. |
| **Total** | **314** | **Autonomous theoretical + CPU synthetic exploration branch (zero GPU, zero LLM training, zero real RF).** |

### Round-by-Round Topical Map (R1–R30)

- **R1 (`README.md` / `RESULT.zh.md`)**: Three-part separation across lossy single-outage storage (`information/`), deterministic menu packing & private randomized timing (`intervention/`: `< 0.29945` vs `> 0.30933` early / `> 0.33559` late bits/slot on 4 slots), and growing-credit vs fixed-state accounting (`adaptation/`: `3/4` vs `7/8` rate).
- **R2–R14 (`ROUND2.zh.md`–`ROUND14.zh.md`)**: Equal-bookkeeping separations, 3rd-order fault-statistics gaps, multi-stage deadline composition, single-reply action error (`ACTION_ERROR.md`, `JOINT_FRONTIER.md`), XOR parity bucketing (`ADDRESS_COST.md`), and row/column XOR non-localization.
- **R15–R21 (`ROUND15.zh.md`–`ROUND21.zh.md`)**: Correlated-noise subspace rank certificates, `5 / 8 / 9` known vs nonlinear vs linear seal gaps (R17), early calibration stopping (R18), dual late-query calibration conflicts (R19), chain-ordered subspace rank subtraction (R20), and `SafeTree.lean` finite tree counting (R21).
- **R22 (`ROUND22.zh.md` & `adaptation/IQ_MARGIN.md`)**: Fixed-grid `A = 0.8` early-vs-late pilot operating points at `d = 0.15` (early `<= 15.018%` vs protective late genie `>= 16.447%`, `~1.43 pp` gap) and `d = 0.50` (direction reversal, `~3.75 pp` gap).
- **R23–R25 (`ROUND23.zh.md`–`ROUND25.zh.md`)**: `XorBasis.lean` quotient transversal construction (R23), `MatrixChain.lean` 5-bit 2-mode 4-label witness (R24), and `phase-benchmark/` synthetic finite I/Q symbol menu separating lost phase from mis-referenced pilot (R25).
- **R26 (`ROUND26.zh.md`)**: Two distinct tracks:
  1. `information/compound-z5/WORLD_STABILITY.md`: $\mathbb{Z}_5$ zero-error compound channel with perturbation supports $\{0,1\}$ / $\{0,2\}$ ($\log_2(5/2) \approx 1.322$ unlabeled vs $\frac{1}{2}\log_2 5 \approx 1.161$ labeled vs $\log_2 5 \approx 2.322$ arbitrary switching; $o(n)$ switches preserve fixed-world rates).
  2. `adaptation/IQ_PAIR_DEPENDENCE.md`: Fréchet paired-error interval and conservative sample-size certificates (`2,703` and `8,689` pairs at $\alpha = 0.025$ for $90\%$ power).
- **R27 (`ROUND27.zh.md`)**: Two distinct tracks:
  1. `information/positive-switch/POSITIVE_SWITCH.md`: $\mathbb{Z}_5$ positive switching proportion $\rho$ adds $\ge \rho$ bits/record ($\ge 313$ labels on 4-record prefix/suffix family; full sealing for $\rho \ge 1/2$).
  2. `adaptation/IQ_RESET_IDENTIFICATION.md`: 2-witness non-identifiability counterexample (identical joint table at `d = 0.15` and `d = 0.50`), 3-witness skewness inversion, baseline-calibrated 2-witness recovery, and common-fault failure warning.
- **R28 (`ROUND28.zh.md` & `information/retrieval-locality/`)**: Unlabeled $\mathbb{Z}_5$ fixed-address late retrieval: $\le 2$ reads save 0 bits; $\le 3$ reads achieve exact rate $\log_2 5 - 1/3$ bits/record via disjoint triples (cyclic schedules fail).
- **R29 (`ROUND29.zh.md` & `information/adaptive-target/`)**: Paid adaptive 3-read retrieval beats all fixed 3-read menus (`125` vs `>= 313` labels on 4 records; `~1.7414` vs `1.9886` bits/record long-block upper bound; `80,000` finite calls).
- **R30 (`ROUND30.zh.md` & `information/drift-with-local-reads/`)**: Under $k$ paid reads and $k - 1$ world switches (or $k - 2$ when target must be read on $\mathbb{Z}_5$), full sealing is forced (`125` jumps to `625` labels on 4 records under 1 switch).

---

## 3. Forensic Audit of the 15 `.lean` Files on `b4ef0414`

| File (`b4ef0414:research/lv5-open-dec17/...`) | LOC | `theorem`/`lemma` | `#print axioms` | SHA-256 (12) | Toolchain & Axiom Finding |
|---|---:|---:|---:|---|---|
| `MenuBinaryCore.lean` | 24 | 1 | 1 | `706e073ee67f` | Lean 4.19.0 (`Lean` import); `[propext]` |
| `adaptation/Credit.lean` | 164 | 10 | 10 | `d522717e12e6` | Lean 4.19.0 (`Std`); subset of 3 standard axioms |
| `information/ActionError.lean` | 55 | 4 | 4 | `4772fd931d46` | Lean 4.19.0 (`Std`); `[propext]` |
| `information/ActionWidth.lean` | 32 | 4 | 4 | `21687982f85c` | Lean 4.19.0 (`Std`); `[]` / `[propext]` |
| `information/Cofailure.lean` | 104 | 9 | 3 | `80139bf2f406` | Lean 4.19.0 (`Std`); only 3/9 declarations printed |
| `information/Geometry.lean` | 73 | 4 | 4 | `48ac4ec6e67c` | Lean 4.19.0 (`Std`); `[propext]` |
| `information/JointFront.lean` | 33 | 5 | 5 | `5fc2c8f74570` | Lean 4.19.0 (`Std`); `[propext, Quot.sound]` |
| `information/Metadata.lean` | 50 | 4 | 4 | `5342ae65964d` | Lean 4.19.0 (`Std`); `[propext]` / `[propext, Quot.sound]` |
| `information/Partition.lean` | 34 | 2 | 2 | `0f39d5c9ae78` | Lean 4.19.0 (`Std`); `[Quot.sound]` |
| `information/Replay.lean` | 131 | 6 | 6 | `9432dc496c91` | Lean 4.19.0 (`Std`); `[propext, Quot.sound]` |
| `information/SafeTree.lean` | 203 | 13 | 7 | `9fbd926f4c61` | Lean 4.19.0 (`Std`); 7/13 printed, standard axioms |
| `information/XorBasis.lean` | 307 | 22 | 8 | `4bf889b92593` | Lean 4.19.0 (`Std`); 8/22 printed, standard axioms |
| `information/matrix-chain/MatrixChain.lean` | 234 | 23 | 10 | `4166dfaab960` | **FAILS 3-AXIOM POLICY**: imports `Std.Tactic.BVDecide` (`bv_decide`); 8/10 audited theorems depend on **`Lean.ofReduceBool`** (`matrix-chain/lean.log`). |
| `information/matrix-chain/SafeTree.lean` *(dup)* | 203 | 13 | 7 | `9fbd926f4c61` | Byte-identical copy of `information/SafeTree.lean`. |
| `information/matrix-chain/XorBasis.lean` *(dup)* | 307 | 22 | 8 | `4bf889b92593` | Byte-identical copy of `information/XorBasis.lean`. |
| **Total (`15` files / `13` unique)** | **1,954** (**1,444** unique) | **142** (**107** unique) | **83** (**68** unique) | — | **ZERO Lean 4.36.0 Cloud CI coverage on `dad4d52c`.** |

### Four Critical Disqualifiers Against Treating `b4ef0414` as Cloud-CI-Verified

1. **Toolchain Mismatch**: `b4ef0414` was checked on a standalone sandbox with **Lean 4.19.0 (`6caaee842e94`)**, not the repository's pinned **Lean 4.36.0 (`mathlib4 @ fc4f59e5`)** GitHub Actions CI.
2. **Prohibited Compiler-Trust Axiom (`Lean.ofReduceBool`)**: `information/matrix-chain/MatrixChain.lean` invokes `bv_decide`, causing `information/matrix-chain/lean.log` to report `Lean.ofReduceBool` on 8 theorems (`obs1_fibre`, `obs2_fibre`, `large_space_check`, `small_space_check`, `actual_kernel`, `executable_restore1`, `executable_restore2`, `arbitrary_decoder_needs_four`). Under `scripts/ci/stage12_math_lean_audit.py` and `scripts/ci/verify_lean.py`, `Lean.ofReduceBool` triggers an immediate hard failure.
3. **Explicit Unformalized Scope**: `VERIFY.md`, `ROUND26.zh.md`, `ROUND27.zh.md`, `ROUND28.zh.md`, `ROUND29.zh.md`, and `ROUND30.zh.md` all state explicitly that the asymptotic, rate-distortion, compound-channel, Fréchet, and R26–R30 results are **not formalized in Lean** on `b4ef0414`.
4. **Incomplete `#print axioms` Coverage & Duplication**: `Cofailure.lean` (3/9), `SafeTree.lean` (7/13), `XorBasis.lean` (8/22), and `MatrixChain.lean` (10/23) do not enforce the 1:1 public-declaration `#print axioms` invariant required on `dad4d52c`, and two files are duplicated under `matrix-chain/`.

---

## 4. Strict Separation: Independently Verified on `dad4d52c` vs. Exploratory Autonomous Output

| Topic / Claim | Status on `b4ef0414` | Independent Verification Status on `HEAD @ dad4d52c` | Governance Verdict for Paper A |
|---|---|---|---|
| **R27 2-Witness Non-Identifiability** (`(307,333,333,627)/1600` equal law at `d = 3/20` vs `1/2`, all `F(W1,W2)` invariant) | Written proof + Python check (no Lean) | **INDEPENDENTLY VERIFIED (Lean 4.36.0 + Numerical + USRP X310)**: `Stage21_LV5.two_witness_equal_law` (`21-A`, Run `50237236911` at `109ed661`, `-DwarningAsError=true`, strict 3-axiom whitelist); exhaustive 16-function check (`max TV = 5.55e-17`) and real USRP X310 `chi2 p = 0.556` in `research/stage21_realrf_archive/results/stage21_o_results.json`. | **ADMITTED AS CERTIFIED THEOREM** (cite `Stage21_LV5.lean` Run `50237236911`). |
| **R27 3-View Skewness Inversion & Baseline Calibration** (`4 + z^2 = 1/(d(1-d))`, `d = (1 - z/sqrt(4+z^2))/2`, `B_L = 357/32000 != 0`, `d = h1 h2/(h1 h2 + C12)`) | Written proof + Python check (no Lean) | **INDEPENDENTLY VERIFIED (Lean 4.36.0 + Numerical + USRP X310)**: `Stage21_LV5.three_view_inverse` (`21-B`, Run `50237236911`); real USRP X310 3-witness separation (`chi2 p = 0.0115`) and common-fault 3-copy rejection (`MODEL_UNKNOWN` even at `100%` agreement) in `research/stage21_realrf_archive/`. | **ADMITTED AS CERTIFIED THEOREM** (cite `Stage21_LV5.lean` Run `50237236911`). |
| **R22 / R26 Fréchet Paired-Error Bounds & Exact Variance** (`|a-b'| <= q_d <= min(a+b', 2-a-b')`, `Var(Y) = q_d - Delta^2`, sharp endpoints) | Written proof + Python check (no Lean) | **INDEPENDENTLY VERIFIED (Lean 4.36.0 + Numerical + USRP X310)**: `Stage21_LV5.frechet_paired_error` (`21-C`, Run `50237236911`); exact Pascal infimum power (`>= 0.9992`), `2,703/8,689` (`alpha=0.025`) & `3,630/11,746` (`alpha=1/600`) certificates, and 9/9 real CTTC captures (`rho_pair = +0.8289`) in `research/stage21_realrf_archive/`. | **ADMITTED AS CERTIFIED THEOREM** (cite `Stage21_LV5.lean` Run `50237236911`). |
| **Stage 21 Paid Late-Read Accounting Ledger & 2b+1 Majority / TV Transport** | Conceptual accounting lineage (`Credit.lean` Lean 4.19.0) | **INDEPENDENTLY VERIFIED (Lean 4.36.0)**: `Stage21_LV5.receipt_charge_and_budget` (`21-D`) and `Stage21_LV5.same_target_majority_and_transport` (`21-E`), Run `50237236911` (`109ed661`). | **ADMITTED AS CERTIFIED THEOREM** (cite `Stage21_LV5.lean` Run `50237236911`). |
| **R22 Within-Coherence-Time Early/Late Reversal (`A = 0.8`, `d = 0.15` vs `0.50`)** | Written derivation + synthetic Python check | **INDEPENDENTLY NUMERICALLY & ARCHIVE VERIFIED**: `research/stage21_realrf_archive/lv5_identifiability_and_frechet.py` reproduces exact risks (`0.149975 / 0.212251` and `0.250687 / 0.212251`, `d* = 0.366428`) and real USRP X310 2-bit `SealedMemoryChannel` reversal (`f433_snr0`, `f708_snr10`). Note: `ARCHIVE_REPLAY`, NOT fresh OTA (`FRESH_SHIELDED_OTA_8_4_8_PENDING`). | **ADMITTED AS NUMERICAL / ARCHIVE VERIFICATION ONLY** (not a Lean theorem, not fresh OTA). |
| **R1–R21 & R23–R25** (lossy outage asymptotics, menu packing, randomized timing `< 0.29945`, `Credit.lean`, `SafeTree.lean`, `XorBasis.lean`, `MatrixChain.lean`, `phase-benchmark`) | Autonomous exploration (Lean 4.19.0 structural lemmas + CPU scripts; `MatrixChain` uses `Lean.ofReduceBool`) | **NOT PRESENT / NOT RE-VERIFIED ON `dad4d52c`** | **EXPLORATORY BRANCH OUTPUT ONLY** — excluded from Paper A certified theorem claims. |
| **R26–R30 $\mathbb{Z}_5$ Zero-Error Compound Channel, $\rho$-Switching, Retrieval Locality (`log2(5)-1/3`), Adaptive 3-Read (`125` vs `313`), Drift Erasure (`125 -> 625`)** | Hand proofs + finite Python/JSON checks (`ROUND26..30` explicitly note zero Lean formalization) | **NOT PRESENT / NOT RE-VERIFIED ON `dad4d52c`** | **EXPLORATORY BRANCH OUTPUT ONLY** — cited strictly as uncertified separate-branch frontier problems in Paper A Section 6, never claimed as Lean-verified or main theorems. |

---

## 5. Summary Audit Conclusion

The `lv5-open-dec17 @ b4ef0414` commit is a valuable autonomous theoretical exploration archive, **not** a Cloud-CI-certified mathematical release. Paper A enforces a bright, verifiable provenance line:

1. Every LV5 theorem claimed as **machine-checked** in Paper A (`21-A` through `21-E`) was independently formalized from scratch in **Lean 4.36.0 (`mathlib4 @ fc4f59e5`)** inside [`research/stage20_rcg_rnd/formal/Stage21_LV5.lean`](../../research/stage20_rcg_rnd/formal/Stage21_LV5.lean) and passed GitHub Actions Run `50237236911` (`109ed661`) under `-DwarningAsError=true` and strict `{propext, Classical.choice, Quot.sound}` auditing.
2. Every LV5 **numerical and real-USRP archive** check cited in Paper A comes from [`research/stage21_realrf_archive/results/stage21_o_results.json`](../../research/stage21_realrf_archive/results/stage21_o_results.json) (`00ef62a4`, explicitly labeled `HISTORICAL_OFFLINE_ARCHIVE` / `ARCHIVE_REPLAY`, `FRESH_SHIELDED_OTA_8_4_8_PENDING`).
3. All other results in `b4ef0414` (including all 15 Lean 4.19.0 files and the $\mathbb{Z}_5$ compound-channel / R28–R30 retrieval-locality proofs) remain explicitly quarantined as **unverified exploratory branch material** until independently ported to Lean 4.36.0 without `Lean.ofReduceBool` and verified by Cloud CI.

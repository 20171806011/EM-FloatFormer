# Stage 22 Cloud-CI Lean 4.36.0 Theorem Map & Axiom Provenance Synchronizer

Strictly additive static Python tooling under `research/stage22_formal_sync/`. It never runs `lean`, `lake`, or `elan` locally, never calls network/GPU APIs, and never modifies frozen `research/stage22_evidence/FORMAL_THEOREM_MAP.json` or any `.lean` file.

## Files

- `sync_formal_theorem_map_v2.py`: Pure Python static parser, banned-token auditor, declaration `kind` classifier (`theorem` / `lemma` / `proposition` / `hardware_assumption`), `CRT(256, 255)` algebraic-vs-noisy policy splitter (Dot #58 #6), and fail-closed Cloud-CI upgrade gatekeeper.
- `FORMAL_THEOREM_MAP_V2.json`: Deterministic snapshot generated from read-only repository inputs (pure LF, UTF-8 without BOM, finite JSON, POSIX-relative paths). Currently holds verified public declaration count at **`177`** with every `Stage22_CFO_Unwrap.lean` declaration set to `ci_status = "PENDING_CLOUD_CI"`.
- `tests/test_formal_sync.py`: Unit tests covering banned-token auditing, `#print axioms` parity, refusal to bump `177` without a valid green receipt, clean upgrade with a mock green receipt (URL-only and with `stage12_math_lean_audit.py` certificate JSON), `CRT(256, 255)` separation, and byte-level hygiene/reproducibility.
- `SHA256SUMS`: POSIX-sorted pure-LF SHA-256 manifest covering all files in `research/stage22_formal_sync/` (excluding `SHA256SUMS`).

## Provenance & Counting Policy

- **Frozen baseline (`research/stage22_evidence/FORMAL_THEOREM_MAP.json`):** `177` public Lean declarations (`11` files, `345` private helper lemmas) with `VERIFIED_IN_CLOUD_CI` provenance, including `5` public declarations from `Stage22_CFO_NonDeg.lean` (`4` theorems + `1` companion demoted proposition `deterministic_frontend_host_bound`).
- **Additive module (`research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean`):** `16` public Lean declarations (`6` Paper A flagship theorems `T1`–`T6`, `1` flagship lemma `T1b`, `8` Hardware Appendix theorems `HW1`–`HW8`, `1` demoted `Proposition 1`) plus `92` private helper lemmas.
- **Note on Dot #58 #6 (`177 -> 185`):** Dot #58 cited `177 -> 185` for an earlier 8-headline `T1`–`T8` sketch. The landed `Stage22_CFO_Unwrap.lean` contains `16` public Lean declarations (`108` total declarations including private helpers). All `16` remain `PENDING_CLOUD_CI` until a valid green Cloud-CI receipt upgrades the verified public declaration count from `177` to `193` (broken out separately by `kind`, excluding `6` explicit `hardware_assumption` entries).
- **`CRT(256, 255)` separation (Dot #58 #6):** `Stage22_CFO_Unwrap.dyadic_ladder_unwrapping` proves noiseless algebraic coprime CRT uniqueness (`Nat.Coprime 256 255`, `1*256 + (-1)*255 = 1`). Practical AWGN reliability (`HIGH_SNR_ONLY >= 30 dB`, Bézout margin `pi/256 ~= 0.01227 rad`) is tracked separately as `NOT_FORMALIZED_EMPIRICAL_NOISY_HYPOTHESIS` and is **not** upgraded by a green Lean CI receipt.
- **Banned-token audit:** Scans comment-stripped code for `sorry`, `admit`, `axiom ` (and standalone `axiom`), `native_decide`, `bv_decide`, `implemented_by`, `unsafe`, `Lean.ofReduceBool`, and `sorryAx`, and verifies 1:1 `#print axioms` parity on public declarations.

## Usage

Generate/refresh the default pending snapshot (holds count at `177`):

```bash
python -B research/stage22_formal_sync/sync_formal_theorem_map_v2.py
```

Upgrade `Stage22_CFO_Unwrap.lean` **only after** a green GitHub Actions Cloud-CI run (optionally attaching the downloaded `stage22-cfo-unwrap-lean-cert` JSON to verify exact per-theorem axioms against `{Classical.choice, Quot.sound, propext}`):

```bash
python -B research/stage22_formal_sync/sync_formal_theorem_map_v2.py \
  --unwrap-ci-url "https://github.com/<owner>/<repo>/actions/runs/<run_id>" \
  --unwrap-ci-conclusion success \
  --unwrap-ci-run-id "<run_id>" \
  --unwrap-ci-commit "<commit_sha>" \
  --unwrap-ci-cert-json "<path_to_stage22_cfo_unwrap_cert.json>"
```

Run unit tests:

```bash
python -B -m unittest -v research/stage22_formal_sync/tests/test_formal_sync.py
```

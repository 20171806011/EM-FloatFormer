# Stage 10: Observation-to-Operator v2 (`research/stage10/`)

Branch: `research/stage10-obs-to-operator-v2` (branched from `origin/research/stage9-cloud-integrated` at `9a5e05c5da2464c98fa47371024408b27bb398bc`).

## Frozen Dependencies & Immutability Contract

All upstream commit pins, Lean toolchain version (`leanprover/lean4:v4.36.0`), pinned Mathlib4 revision (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), and packet specifications are locked in [LOCKFILE.json](LOCKFILE.json).

- **`research/stage9a/` is strictly immutable.** Its Git tree OID must remain identically `3ea7965fe6fc6add59525401cccd5c1f39ff05e5` (`9a5e05c:research/stage9a`).
- **`research/observation_to_operator/`** is imported via path-allowlist checkout from `330c452f9d0c7e4f237b981796f853c7df2bf5af` as the historical baseline reference.
- **Zero-leak hygiene (`HYGIENE_HITS = 0`)**: no drive paths, private directories, personal identifiers, credentials, non-finite JSON values, or broken relative links.

## Shared Primitives (`research/stage10/common/`)

[contracts.py](common/contracts.py) provides zero-dependency (stdlib + NumPy) canonical primitives shared across all Stage 10 tracks:

- **34-byte physical record packet codec** (`pack_record_packet`, `unpack_record_packet`, `erase_record_packet`, `apply_diagonal_operator`):
  - Bytes `0..15`: 8 complex old-window `U3` quotient coordinates (`16 x int8`, interleaved `[re0, im0, ..., re7, im7]`).
  - Bytes `16..31`: 8 complex safe/new-window `U3` quotient coordinates (`16 x int8`, interleaved `[re0, im0, ..., re7, im7]`).
  - Byte `32` (`flags_0`): public bitfield (`valid_old`, `valid_new`, `cone_pass`, `residual_pass`, `update_accepted`, `fallback_used`, `low_anchor_flag`, `reserved`).
  - Byte `33` (`flags_1`): low 4 bits = quantized `alpha_safe` level in `0..15` (`level / 15.0`); high 4 bits = 4-bit public mode code.
  - Frozen dev-calibrated quantization scale `QUANT_SCALE = 32.0`, clipped symmetrically to `[-127, 127]` (`[-3.96875, +3.96875]`), exact dyadic float decode `int8 / 32.0`.
- **`U3` quotient helper**: `compute_u3_quotient(h, anchor_idx=0, eps_anchor=1e-3)`.
- **Canonical hashing & emit manifests**: `canonical_sha256`, `file_sha256`, `json_sha256`, `build_emit_manifest`, `validate_emit_manifest`.
- **Integrity & hygiene guards**: `verify_stage9a_frozen`, `check_hygiene`.

## Directory Ownership (Zero-Collision Write Boundaries)

| Path | Owner Role | Scope |
|---|---|---|
| `research/stage10/LOCKFILE.json`, `research/stage10/common/`, `research/stage10/formal/`, `.github/workflows/` | `formal-integrator` | Branch foundation, shared contracts, Lean 4.36.0 5-theorem suite, CI & hygiene gates |
| `research/stage10/csi/` | `csi-worker` | Step 1A: Intel 5300 Wi-Fi CSI multi-anchor ($K=1..4$) safe-fallback shrinkage & dual scoring |
| `research/stage10/sdr/` | `sdr-worker` | Step 1B: Strict causal `visible_view` + emit/truth isolation on 435 MHz OFDM, Pluto 850 MHz, CTTC X310 |
| `research/stage10/qwen/` | `qwen-worker` | Step 2: `EM-FloatFormer 2.0` on frozen `Qwen/Qwen3.5-4B` internal dynamic read port & Gates 0–3 |
| `research/stage10/verdict/` | `blind-auditor` | Independent SHA-256 emit sign-off, numerical kernel checks, exact statistical verdict & gray-zone control |

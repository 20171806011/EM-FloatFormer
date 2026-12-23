# Stage 23 Next-Generation Architecture Prototype (`research/stage23_nextgen_proto`)

Strictly isolated R&D prototype tagged **`STAGE23_NEW_ARCH`** (non-comparable to
frozen Stage 20/22 `B-Struct`, `B-Cont`, or pre-correlated `Z_corr` `Track 1C`).
Does not modify any historical directory, Lean proof, or sealed `blind64` split.

## Files

- [`__init__.py`](__init__.py): Lazy PEP 562 package exports and locked tags
  (`STAGE23_NEW_ARCH`, `BiPrefix-GDN-v1`, `Track 1C-Raw`, NoPE `[64:128]`).
- [`biprefix_gdn_emff.py`](biprefix_gdn_emff.py): Modular PyTorch `BiPrefix-GDN-v1`
  stack featuring:
  - `EMFFBypassLatch`: Byte-exact zero-touch bypass (`return x`, `max_abs_diff == 0.0`)
    when `latch is None` or `mode in ("frozen", "clean_bypass")`.
  - `BiPrefixAttentionLayer` (`L0-L2`): Bidirectional attention strictly inside
    the contiguous signal-prefix span (`sig_mask == True`); preserves `S_sys`
    immutability (`dS_sys/dtheta == 0`), query-blindness (`table_sha256` safe),
    and pure-causal fallback when `sig_mask` is absent or all-`False`.
  - `SkewBilinearNoPEAttention` (`L3`): Augments symmetric `q^T k` addressing with
    an explicit antisymmetric skew-bilinear kernel `(q_nope @ J) @ k_nope^T / sqrt(d_skew)`
    on NoPE slice `[64:128]` using `J = [[0, I], [-I, 0]]` (`J^T = -J`, `J^2 = -I`,
    computing `x1^T y2 - y1^T x2` directly). `skew_gate` initializes at `0.0` while
    retaining non-zero step-1 gradient on `Z2_rev`-odd targets; `symmetric_only=True`
    ties `W_K = W_Q` and disables skew completely.
  - `StreamingCausalGDNLayer` (`L4+`): Streaming `O(L)` causal Gated DeltaNet
    with optional 4-tap causal depthwise conv (`conv_state`) and FP32 recurrent
    matrix state (`recurrent_state`), matching full-sequence execution chunk-by-chunk.
  - `UnslicedHolonomyInjector`: Smooth `(1 - |W_c|, Re W_c, Im W_c)` injector
    with `bias=False` projection, tagged `STAGE23_NEW_ARCH` / `Tier-2-Explicit-Holonomy`.
    Explicitly rejects `dd_unit` hard slicing and unsigned-only `|1 - W_c|` / `atan2`
    branch-cut bottlenecks.
- [`track1c_raw_karatsuba.py`](track1c_raw_karatsuba.py): `Track 1C-Raw` raw
  un-correlated complex I/Q pair benchmark (strictly distinct from pre-correlated
  `Z_corr` `Track 1C`). Inputs carry raw per-token `[I, Q]` pairs with zero
  `np.vdot` / `torch.vdot` pre-correlation and zero holonomy injection. Labels
  use exact 3-product Karatsuba conjugation (`p1 = xu*xv`, `p2 = yu*yv`,
  `p3 = (xu - yu)*(xv + yv)`). Evaluates `ACTIVE` exact `Z2_rev` paired swaps
  `(u, v) <-> (v, u)` alongside matched zero-chirality `POWER_68` (matched RMS
  burst power, colinear `v = +-u`) and `NULL_68` (zero-energy) control twins.
  Reports `biprefix_skew`, `sym_only_ctrl` (`W_K = W_Q`), and transparently
  reports `unconstrained_dot_ctrl` (`W_K != W_Q` without explicit `J`).
- [`tests/test_stage23_proto.py`](tests/test_stage23_proto.py): Single-threaded
  (`torch.set_num_threads(1)`) CPU verification suite covering bypass identity,
  prefix/query-blind masks, symplectic `J` / wedge-product exactness, streaming
  GDN chunk parity, `3blk-QPSK` `CURVED(+/-)` holonomy witness, Karatsuba source
  purity, and the `Track 1C-Raw` `Z2_rev` saddle-breaking check.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF SHA-256 manifest covering all
  package files except `SHA256SUMS`.

## Scope & Scientific Caveats

- `Track 1C-Raw` isolates the Level-1 raw-I/Q wedge product (`x_u y_v - y_u x_v`)
  and is distinct from pre-correlated `Z_corr` `Track 1C`.
- In `readout_mode="attn_kernel"`, `sym_only_ctrl` (`W_K == W_Q`) is strictly
  `Z2_rev`-even and stays near `50%` `ACTIVE` chance, whereas `biprefix_skew`
  breaks the odd-parity saddle from `skew_gate=0.0` at step 1 and generalizes
  cleanly across held-out `Z2_rev` swaps and matched `POWER_68`/`NULL_68` twins.
- Unconstrained `W_Q != W_K` dot-attention (`unconstrained_dot_ctrl`) is included
  as an honest diagnostic because free `W_Q^T W_K` can itself approximate
  antisymmetric `J` inside the softmax logit (and `SwiGLU + GDN` in
  `readout_mode="full_biprefix_gdn"` introduces cross-token degree-2 products).
- Promotion of `BiPrefix-GDN-v1` beyond prototype status remains gated on Stage 22
  `1A -> 1B-T -> E1` completion and open-spec `Track 1D` evaluation vs `RuleHost`.

## Quick Verification Commands

```bash
python -B -m unittest -v research.stage23_nextgen_proto.tests.test_stage23_proto
python -B -m research.stage23_nextgen_proto.track1c_raw_karatsuba
python -B scripts/ci/verify_manifests_and_hygiene.py
```

# V2-J A2: CPU-only, zero-update follow-up

Work order: V2J-1619bded-20261213 · A2-continuous-51d1948.
The original guarded archive at commit 51d194876ac71d5f1c89833770cd68c8719ac413
and its historical decision are unchanged. **Historical decision: NO_GO.**

| Subpackage | Verified result | Does not establish |
|---|---|---|
| basis | Linux loads the archived basis tensors; isolated stage trace ends at the same Linux U digest as R5. | First Windows/Linux divergence, which requires matching Windows intermediate receipts. |
| admission | On synthetic inputs, both 116 slots and a true 92-slot crop pass the patched parity path with zero optimizer updates. | 92-vs-116 fitted performance, independent scientific confirmation, or a historical admission pass. |
| geometry | Written results on an optimal orthogonal change of basis and on one coordinate rounding per branch, with independent exact synthetic replay. | Lean verification, end-to-end hardware errors, or real host results. |

The archived inputs were used only for the authorized basis trace. This release contains file identifiers/hashes and permitted aggregates, not raw waveforms, checkpoint weights, or tensor bytes. No new historical fits or optimizer steps, Fresh access, GPU runs, or Phase 3A. Core receipts were frozen before integration; any separately labeled strict verifiers are additional checks and do not replace the originals.

Replay with a local Python 3.12 installation:
```sh
(cd basis && sha256sum -c SHA256SUMS && python3.12 -I -B -S test_compare.py)
(cd admission && sha256sum -c SHA256SUMS && python3.12 -I -B -S verify_a2.py synthetic_parity.json && python3.12 -I -B -S test_offline.py)
(cd geometry && python3.12 -I -B -S verify.py)
```

The immutable originals can be replayed alongside two strict sidecars. These
are evidence-integrity tools, not permission to release a future experiment.
From this directory:
```sh
root=$(pwd -P)
(cd basis_strict && sha256sum -c SHA256SUMS && python3.12 -I -B -S strict_compare.py --release "$root/basis" && python3.12 -I -B -S test_strict.py --release "$root/basis")
(cd admission_strict && sha256sum -c SHA256SUMS && python3.12 -I -B -S verify_strict.py --release "$root/admission" && python3.12 -I -B -S test_strict.py --release "$root/admission")
```

`basis_strict_v2` adds the reverse check for fixed FP32 column
concatenation and preserves the earlier sidecar for reproduction. It does not
infer pre-correction Q from corrected Q without independently verified floating
point modes on both platforms. Neither verifier changes the historical
decision.
```sh
(cd basis_strict_v2 && sha256sum -c SHA256SUMS && python3.12 -I -B -S strict_compare.py --release "$root/basis" && python3.12 -I -B -S replay_split.py "$root/basis" "$root/basis_strict" && python3.12 -I -B -S test_strict.py --release "$root/basis")
```

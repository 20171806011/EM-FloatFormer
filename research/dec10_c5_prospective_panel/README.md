# A prospective C5 panel that an antipode-only reader cannot pass

The native C5 task compares two pulses. The earlier [causal criteria](https://github.com/20171806011/EM-FloatFormer/tree/0433fdd18fc3e64a9cc122f88d7ea85c924811cb/research/dec10_c5_causal_criteria) showed that successful transplantation on antipodal twins does not distinguish decoded phase from a rule that only chooses between the original angle and its antipode. This directory turns that distinction into CPU-executable, prospectively generated inputs. It does **not** benchmark any trained checkpoint.

## Six cases at fixed recipient

Take the 8 forward-time and 8 reversed-query public waveform geometries from the [pinned generator](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase2_eval.py#L240-L274). Use fresh primitives for each geometry, not the official holdout files or their outputs. In each panel the complete legacy waveform L, metadata, query intervals and mask convention are identical in all cells. Donors have an independently drawn initial carrier phase and amplitude fixed within that panel. Cross:

- donor residual relative phases **φ, φ+π, φ+π/2**;
- common baseband CFO **+f and −f**, with a fresh magnitude per parent (0.2401–0.3499 cycles/sample).

The first two phases form the original two-by-two donor rectangle under true phase and named non-target factor. The orthogonal phase is crossed with the same two CFO levels. Each waveform can be written as two disjoint envelopes on a common complex carrier, with a phase offset on the pulse requested second. Shared clock-origin derotation removes the same carrier from both pulses, so changing CFO changes the samples, spectrum and required correction without changing the separately set calibrated relative phase. In the generated panel at least **1,792 IQ samples** change in each same-truth CFO flip; the smallest signed frequency gap is **0.498620** cycles/sample (minimum periodic distance **0.325259**). This is a physically meaningful waveform control realized synthetically, not validated invariance to arbitrary radios, offsets, or clock mismatch.

## Custodian / reader protocol

1. **Commit, then reveal inputs.** The custodian runs `prepare` with a fresh nonpublic seed. The program writes `reader/inputs.npz`, private `custodian/truth.json`, and `commitment.json` (two SHA-256 digests and frozen criteria reference). Commit the digests before running the candidate. The reader receives only `reader/inputs.npz` and protocol information. It does not get the seed, truth sheet, phase bins, absolute targets, actual CFO labels, or source run data. Trial order is randomized and IDs are opaque 128-bit values. The truth table is saved separately in an independently ordered file with a nonce. Hiding the seed and truth is an operational separation, not a promise that a single privileged host cannot read both.
2. **Freeze and predict.** The candidate processes each trial using legacy data from the recipient and learned summary computed from the donor. Do not feed donor IQ to the full candidate reader outside the encoder, and do not refit after seeing donor results. `native_wiring.py` demonstrates where the replacement is performed in the pinned full frontend. The control reader in `predict` is deliberately allowed donor IQ to serve as a physical positive control; it is not a neural candidate.
3. **Commit predictions, then unblind.** `judge` accepts a JSON document `{"schema":"c5-angle-predictions-v1","input_sha256":"…","predictions":{"<opaque id>":0.375,"<another opaque id>":null}}`. It uses the published `score_panel` only after validating both data hashes, truth hash, prediction schema and full ID coverage. A `null` is invalid/abstained, not a hit. Report rectangle hits (of 64), third-phase hits (of 32), complete panels (of 16), and outcomes per parent. The cutoff here is prospectively **π/6** to keep all three truth bands strictly disjoint; it does not replace the native C5 promotion criterion.

The public seed below is for exact artifact replay, **not** a genuinely secret-seeded candidate test. No official/archived sealed output was opened. Real future tests should randomize the seed and keep the custodian and candidate separated.

## Observed CPU controls

| Frozen reference | Two-phase × two-CFO (64) | Third phase (32) | All six right (16 panels) |
|---|---:|---:|---:|
| Direct donor coherent-angle DSP | 64 | 32 | 16 |
| Donor-informed but restricted to recipient angle or antipode | 64 | 0 | 0 |
| CFO-tag-only flip | 32 | 0 | 0 |
| Recipient-only DSP | 32 | 0 | 0 |

The second row is a **strong** negative control: it estimates the donor's full angle from IQ, but is allowed to return only the closer of the recipient's angle and its antipode. The first row's worst wrapped error is 1.8×10⁻⁸ rad in this clean simulation. A high rectangle score **alone** demonstrably does not show continuous-angle transfer. Group empirical replication/error bars at the 16-parent level, not the 96-cell level.

All 96 inputs were also run through actual **CPU Torch** full-width native encoders with random initial values, with the same `rho=0.5` orthogonal mixer as Phase 2A. In both FP32 and BF16, there were 96/96 exact identity replays, 96/96 swaps preserving all pre-mix L inputs and protected raw/meta bytes, and 96/96 recovered h closer to the substituted donor than the recipient. The 2,304/2,304 mixed spectral rows changed. Maximum change to the *inverted* base spectrum at fixed L was 2.781×10⁻⁴ in BF16, 8.94×10⁻⁸ in FP32. The wiring script reads no truth and does no physical angle scoring. No training, external weights, or GPU compute was used; the native branch remained eff5d5f and no Stage 14B/Phase 2A checkpoint with verifiable provenance was accessible. None of these checks establishes trained model accuracy.

## Reproduce

Commands from the repository root with both predecessor studies present. Use Python 3.12, NumPy 2.3.5, and CPU-only Torch 2.8.0 for the wiring check; the blind data/controls/judge use only NumPy.

```sh
P=research/dec10_c5_prospective_panel
J=research/dec10_c5_causal_criteria/verify.py
N=research/dec10_phase2a_native_crossover/verify_native.py
T=$(mktemp -d)
git archive eff5d5f research/stage14_open_signal | tar -x -C "$T"
SRC="$T/research/stage14_open_signal"
D="$T/demo"
python "$P/panel.py" prepare --source-dir "$SRC" --out "$D" --seed dec10-c5-nonsealed-demo-039271
python "$P/panel.py" predict --input "$D/reader/inputs.npz" --pred "$D/predictions.json"
python "$P/panel.py" score --input "$D/reader/inputs.npz" --truth "$D/custodian/truth.json" \
  --pred "$D/predictions.json" --commitment "$D/commitment.json" --criteria-file "$J" --out "$T/repro.json"
OMP_NUM_THREADS=2 MKL_NUM_THREADS=2 python "$P/native_wiring.py" --source-dir "$SRC" --native-helper "$N" \
  --input "$D/reader/inputs.npz" --out "$T/native-repro.json"
diff -u "$P/cpu-result.json" "$T/repro.json"
diff -u "$P/native-result.json" "$T/native-repro.json"
(cd "$P" && sha256sum -c SHA256SUMS)
```

On a different NumPy/BLAS build the exact digest of synthesized floating-point IQ or final reduction digits can differ; check each run's commitment-to-input matching, all counts, and physical-error scale. The previous Lean criteria are unchanged; no new general theorem is claimed. The repository includes no generated secret, reader input blob, label sheet, or CPU dependency package.

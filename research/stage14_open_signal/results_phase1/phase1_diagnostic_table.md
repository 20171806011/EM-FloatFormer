# Phase 1 Frozen-Token P0/P1 Legibility Diagnostic Table

- **Verdict**: `UNLOCK_PHASE2_RELATIONAL_ENCODER`
- **Reason**: P0 preservation passed; QR shallow legibility failed on ['amplitude_ordering', 'onset_and_offset', 'continuous_c5_phase']
- **Modality Label**: `IQ_ONLY` (Typed-CSI status: `NOT_RUN_PENDING_MASKED_TILER_ADMISSION`)
- **External Readers Ship With Candidate**: `False`

| Row | amplitude_ordering | open_signed_frequency | onset_and_offset | continuous_c5_phase | bf16_degradation_pp (max) |
|---|---|---|---|---|---|
| `raw_dsp_reference` | 100.00% | 100.00% | 100.00% | 100.00% | - |
| `bf16_inverted_reference` | 100.00% | 100.00% | 100.00% | 100.00% | - |
| `qr_linear_probe` | 82.42% | 7.23% | 0.00% | 0.00% | - |
| `qr_shallow_probe` | 0.00% | 79.30% | 0.00% | 0.00% | +0.00 pp |
| `power_only` | 0.00% | 50.39% | 0.00% | 0.00% | - |
| `metadata_only` | 0.00% | 0.00% | 0.00% | 0.00% | - |
| `swap` | 0.00% | 1.76% | 0.00% | 0.00% | - |

## Promotion LCB90 Summary (`qr_shallow_probe` BF16)

| Endpoint | BF16 Acc | LCB90 (>=75%) | Stronger Ctrl | Lead LCB90 (>=15 pp) | BF16 Drop (<=2 pp) | Pass |
|---|---|---|---|---|---|---|
| `amplitude_ordering` | 0.00% | 0.00% | `swap` (0.00%) | +0.00 pp | +0.00 pp | `False` |
| `open_signed_frequency` | 79.30% | 77.15% | `swap` (1.76%) | +75.20 pp | +0.00 pp | `True` |
| `onset_and_offset` | 0.00% | 0.00% | `swap` (0.00%) | +0.00 pp | +0.00 pp | `False` |
| `continuous_c5_phase` | 0.00% | 0.00% | `swap` (0.00%) | +0.00 pp | +0.00 pp | `False` |

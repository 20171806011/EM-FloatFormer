# Stage 12 Pilot Summary

- **Status**: `STOP_FLAG_OR_FORMAT`
- **Promote to Seed 2**: `False`
- **Seed**: `12001` | **Mock Tiny**: `False`
- **Total Wall (s)**: `1384.798`

## Gates (G0-G5)

| Gate | Pass |
|---|---|
| G0 | `True` |
| G1 | `False` |
| G2 | `False` |
| G3 | `False` |
| G4 | `False` |
| G5 | `False` |

## Four-Arm Results

| Arm | Provenance | Dev Exact | Challenge P1/P2/P3_ANS | W-Flip Both | Q-Flip Both | W=0 L (LCB95) |
|---|---|---:|---:|---:|---:|---:|
| A | full_basis_control | 0.344 | 0.262/0.219/0.461 | 0.021 | 0.010 | 5.110 (4.861) |
| O | oracle_query_diagnostic | 0.398 | 0.148/0.270/0.430 | 0.042 | 0.083 | 4.204 (4.024) |
| B0 | end_to_end_control | 0.254 | 0.113/0.180/0.344 | 0.000 | 0.016 | 4.155 (3.984) |
| B+ | supervised_query_grounding | 0.309 | 0.160/0.223/0.402 | 0.073 | 0.042 | 4.198 (4.027) |

## Zero-Training Text-Numerical Diagnostic
- Free generation exact_acc: `0.0273`, legal_rate: `0.0547`
- Legal log-odds exact_acc: `0.5820`, mean_margin_nat: `0.1479`

## 2x2 Replacement Attribution (B0 & B+)
### Arm B0
- `(p*, C*)`: `1.0000` | `(p*, C_theta)`: `0.2201` | `(p_hat, C*)`: `0.5221` | `(p_hat, C_theta)`: `0.2109`
- Fixed by true query: `67` | Fixed by exact comparator: `315` | Wrong under both: `293` | Cert-verified errors: `41`
### Arm B+
- `(p*, C*)`: `1.0000` | `(p*, C_theta)`: `0.2279` | `(p_hat, C*)`: `0.5221` | `(p_hat, C_theta)`: `0.2617`
- Fixed by true query: `69` | Fixed by exact comparator: `293` | Wrong under both: `288` | Cert-verified errors: `20`

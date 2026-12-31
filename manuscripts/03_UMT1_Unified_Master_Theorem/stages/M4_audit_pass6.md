# M4 · Pass 6 — eliminating two structural simplifications

The two questions are whether cheap bank mistakes can be silently assigned to the difficult pilot records, and whether a table of responses is necessary for the editing upper bounds. At this point both are model choices, not implicit privileges.

| Review | Scope, verdict and action | Independent check |
|---|---|---|
| [All deployment reserves](AUDIT_pass6_allreserve.md) | ZR1–5 passed for one fresh panel and independent potential pilots. Fixing the latent frame in the filtration argument would be wrong; only nonpilot primitives independent of the entire frame experiment are fixed. The fixed-positive-reserve simplification is for the untruncated minimum. The reviewer verified a strict example showing why rescaling a tail probability at fixed depth is not an admissible shortcut. | [check_referee_allreserve.py](../repro/check_referee_allreserve.py) |
| [A real update shared across all records](AUDIT_pass6_locked.md) | SL1–4b passed. Explicitly require real-linear rows, common permutation symmetry including auxiliary marks, and all-complex sites for the doubled direction count. The update never sees the realized tape. SL2b now exhibits a specific simultaneous service that loses feasibility under a shuffle. A rank bound alone is not sufficient on heterogeneous clipped sites. | [check_referee_locked.py](../repro/check_referee_locked.py) |
| [Heterogeneous acquisitions](AUDIT_pass6_heterogeneous.md) | LH1–5 passed. The zero posterior row is fixed to zero. The finite-dimensional optimization does not exchange the design and price extrema. Factor four in LH5 is not claimed optimal. | [check_referee_heterogeneous.py](../repro/check_referee_heterogeneous.py) |
| [Finite memory with fixed updates](AUDIT_pass6_finite.md) | SL5–7 passed. SL5b distinguishes fixed-parameter zero price from vanishing price along a sequence. SL6 keeps the separate deployed and endpoint caps and covers the small-block fallback. Two further calculations SF1–2 suggested by this referee were incorporated only after review in pass 7. | [check_referee_finite.py](../repro/check_referee_finite.py) |

The replay covers both source and reviewer checks. In particular, the order law at a clean asymptotic intercept is not used to round an unknown remainder to a fixed width.

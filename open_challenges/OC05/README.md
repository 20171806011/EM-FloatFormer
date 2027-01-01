# OC05 — Robust Low-Rank LoRA Intervention vs. Convex Nuclear-Norm Feasibility

- **Classification:** `OPEN_FRONTIER` · **Track:** `PUBLIC_OPEN` · **Law:** [Law V (M01)](../../laws/05_robust_intervention/README.md)

## Precise Target
Consider simultaneous multi-objective parameter intervention with non-leakage constraints $C(\Delta W) = 0$, trust-region radius $\|\Delta W\|_F \le R$, and explicit **rank-$r$ bilinear LoRA factorization** $\Delta W = B A$ ($\operatorname{rank}(\Delta W) \le r$) under nonlinear Taylor remainder envelopes. Characterize exact necessary-and-sufficient algebraic/geometric conditions under which convex nuclear-norm / SOCP feasibility implies genuine rank-$r$ robust feasibility, or construct an explicit tight family quantifying the worst-case **convex-to-rank-$r$ relaxation gap** as a function of $(m_{\mathrm{obj}}, m_{\mathrm{prot}}, r)$.

## Reported Known Results
- Deterministic conic kink gap closed unconditionally in full-rank coordinates (**Theorem 1C**, `m01_v21_cert.json`).
- Coupled Depth-3 fixed-mask ReLU-LoRA local recovery proved (**Theorem 6D.1–6D.4**, `m01_v21_cert.json`).

## Documented Dead Ends (Forbidden Shortcuts)
- **DE-01:** Convex feasibility does not imply rank-one or rank-$r$ feasibility ([Museum M-010](../../museum/INDEX.md#m-010)).
- **DE-02:** Convex combinations (averaging) of rank-$r$ matrices generally increase rank.
- **DE-03:** PSD matrix-completion rank bounds cannot be imported without checking the exact lifting structure.
- **DE-04:** Failure of a local numerical solver to find a rank-$r$ solution is **not** a proof of infeasibility ([Museum M-015](../../museum/INDEX.md#m-015)).

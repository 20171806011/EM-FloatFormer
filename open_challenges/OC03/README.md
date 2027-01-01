# OC03 — Convergence vs. Oscillation of the Finite-Length Archive Residual $R_n$

- **Classification:** `OPEN_FRONTIER` · **Track:** `PUBLIC_OPEN` · **Law:** [Law III (R304-L2)](../../laws/03_adaptive_recovery/README.md)

## Precise Target
For the finite-length R304-L2 dual-bank archive optimization problem, let $R_n$ denote the normalized second-order finite-length residual sequence after subtracting the established leading term. Decide rigorously between:
- **Outcome A (Convergence):** Prove $\lim_{n \to \infty} R_n = R_\infty$ exists (and characterize $R_\infty$, e.g., via phase-flatness of the optimized dual-bank kernel); **or**
- **Outcome B (Persistent Oscillation):** Prove $\liminf_{n \to \infty} R_n < \limsup_{n \to \infty} R_n$ by constructing explicit arithmetic/nonarithmetic phase-envelope oscillations surviving unrestricted optimization.

## Reported Known Bounds
- Boundedness of $R_n$ and exact lattice/rectangular phase comparisons derived in Capsule 3 Part VI–VII (`blitz_03_capsule3_l2_theory_b_duality_part2.md`).

## Documented Dead Ends (Forbidden Shortcuts)
- **DE-01:** Boundedness does not imply convergence ([Museum M-011](../../museum/INDEX.md#m-011)).
- **DE-02:** Vanishing one-step increments $|R_{n+1} - R_n| \to 0$ do not imply convergence ($\sin(\log n)$, [Museum M-012](../../museum/INDEX.md#m-012)).
- **DE-03:** First-order subadditivity does not settle a second-order residual.
- **DE-04:** Empirical regression over finite $n$ is not an asymptotic proof.

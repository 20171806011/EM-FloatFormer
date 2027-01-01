# OC01 — Archive Recovery Without Column-Multiplicity Caps

- **Classification:** `OPEN_FRONTIER` · **Track:** `PUBLIC_OPEN` · **Law:** [Law III (R304-L2)](../../laws/03_adaptive_recovery/README.md)

## Precise Target
In the R304-L2 memory-vs-reread model, let an archive $S = E(X)$ sit within slack $\varepsilon > 0$ of the optimal compression floor, and let $\pi$ range over **all unrestricted adaptive read policies** (arbitrary overlap, reuse, and arbitrary column multiplicity without structural caps). Determine the sharp asymptotic order of the minimum expected adaptive reads $K^*(\varepsilon, \tau)$ in the critical regime $\tau \to \tau_{\mathrm{1-read}}$:
- **Positive resolution:** Prove an explicit matching lower bound (eliminating or tightly certifying any $\log(1/\varepsilon)$ factor) valid over **unrestricted** adaptive read trees; **or**
- **Negative resolution:** Construct an explicit sequence of archives and unrestricted adaptive policies strictly beating the column-capped lower bound.

## Reported Known Results
- **Formalized (`KERNEL_VERIFIED_REDUCTION`, Run `52555646103`):** Finite-length leading-term structure and matching bounds under structured adaptive tree caps (`formalization/r304-l2-lean4-full`).
- **Proved Conservation (`EXACT_CERTIFICATE_VERIFIED`):** Exact adaptive conditional-TC peeling identity $\mathrm{TC}(Z\mid S) = \mathbb{E}[\sum_{t<L}\mathcal{J}(S,H_t)] + \mathbb{E}[\mathcal{C}(S,H_L)]$ (Capsule 3 Theorem 1).

## Documented Dead Ends (Forbidden Shortcuts)
- **DE-01 (Marginal averaging):** Marginal KL bounds cannot control adaptive concentration onto rare histories ([Museum M-005](../../museum/INDEX.md#m-005)).
- **DE-02 (Importing capped lower bounds):** Restricted-policy lower bounds do not transfer to unrestricted policies due to reversed feasible-set inclusion ([Museum M-006](../../museum/INDEX.md#m-006); Capsule 3 No-Go Theorem on unrestricted additive KL charging).
- **DE-03 (Finite numerical extrapolation):** Fitting curves over small finite $n$ does not certify uniform critical scaling.

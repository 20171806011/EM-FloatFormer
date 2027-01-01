# OC04 — Quantitative Archive-to-Information Transfer Under Adaptive Selection

- **Classification:** `OPEN_FRONTIER` · **Track:** `PUBLIC_OPEN` · **Laws:** [Law III](../../laws/03_adaptive_recovery/README.md) $\leftrightarrow$ [Law IV](../../laws/04_information_acquisition/README.md)

## Precise Target
Given an archive $S = E(X)$ of capacity $b$ bits and an adaptive acquisition policy $\pi$ of depth $L \le K$ obeying $I(\Theta; H^\pi \mid X, S) = 0$, establish the **sharpest valid quantitative transfer inequality** relating the adaptive transcript KL divergence / conditional-TC peeled budget to downstream decision-value discrepancy $\mathfrak{R}_{\mathcal{I}}(b, K) - \mathfrak{R}_{\mathcal{I}}(\infty, K)$ for a explicitly specified loss class (such as Bayes bit-error or log-loss), and identify the exact channel/loss assumptions needed to prevent the BEC-vs-BSC obstruction ([Museum M-004](../../museum/INDEX.md#m-004)).

## Reported Known Results
- Exact conditional-TC peeling conservation $\mathrm{TC}(Z\mid S) = \mathbb{E}[\sum_{t<L}\mathcal{J}(S,H_t)] + \mathbb{E}[\mathcal{C}(S,H_L)]$ verified to $1.11 \times 10^{-16}$.
- Explicit BEC vs. BSC counterexample proving unconditional MI-to-bit-error transfer is false (`theorem_xt1_and_museum_cert.json`).

## Documented Dead Ends (Forbidden Shortcuts)
- **DE-01:** Transcript KL does not directly equal decision-value discrepancy.
- **DE-02:** Arbitrary unconstrained KL perturbations violate the Markov archive construction.
- **DE-03:** Single-read ($K=1$) instances cannot witness adaptive multi-step dependence.
- **DE-04:** Full acquisition collapses the adaptive-vs-nonadaptive separation.

# OC02 — The Greedy-Information Critical Constant

- **Classification:** `OPEN_FRONTIER` · **Track:** `PUBLIC_OPEN` · **Law:** [Law IV (Theory B-1780)](../../laws/04_information_acquisition/README.md)

## Precise Target
For sequential greedy mutual-information acquisition under $\delta$-KL distributional perturbations around tie-breaking boundaries, determine the **sharp universal worst-case ratio constant** governing the $\Theta(\sqrt{\delta})$ perturbation degradation across the exact Theory B-1780 experiment class, together with a complete proof of both the upper bound and an explicit attaining adversarial tie-breaking family (or a verified counterexample disproving universality across the declared class).

## Reported Known Results
- Existence of explicit $\Theta(\sqrt{\delta})$ sensitivity at greedy tie boundaries (`THEORY_B_1780_DIGEST.md`).
- Explicit obstruction proving weak $L^\infty$ approximation $\Pi_{C_M} \to \Pi_{U(1)}$ does not automatically preserve adversarial greedy ties (Capsule 2).

## Documented Dead Ends (Forbidden Shortcuts)
- **DE-01:** Continuity of mutual information does not imply linear perturbation stability ([Museum M-007](../../museum/INDEX.md#m-007)).
- **DE-02:** Generic Pinsker / KL stability bounds without greedy selection structure are too loose.
- **DE-03:** Ignoring adversarial tie-breaking invalidates the worst-case quantifier.
- **DE-04:** Finite-grid numerical agreement does not prove universal constant equality.

# When a reference is indispensable but the exact filter need not be stored

**A finite, strictly stable experiment with one fixed unknown mechanism.** For every real reference accuracy $1/2\le w\le1$ and every allowed excess $\varepsilon\ge0$, require one deterministic, time-homogeneous encoder to work at **every finite observed word**. Risk is conditional Bayes risk, averaging the hidden mechanism, current truth, fresh reference and late question given that word. The baseline is the best full-history policy with one reference. There is no minimax over the two modes, no clock and no free old record.

The important split is between **what an intervention identifies** and **what must stay in memory to use it**.

* No passive record, however long or accurately represented, distinguishes the mechanisms. With $g=2w-1$, a controller can dispense with the reference **if and only if**
  $$\varepsilon\ \ge\ \Gamma(w)=\frac18\max\{g/3,\ g-1/3\}.$$
  This is the supremum of *pointwise* excesses, not a difference of worst risks. Even finite memory attains that passive frontier. For $w>1/2$ and $\varepsilon<\Gamma(w)$, the intervention is necessary. At positive tolerance it is sufficient with finite memory.
* With the reference and **zero** excess, a finite online encoder exists **if and only if $w$ is rational**. If $d$ is the least positive integer with $dw$ integral, its minimum pre-read width $M$ obeys
  $$d^2/256\ \le M\le (12d)^2+1.$$
  In contrast, a one-time compression of a fully available word always needs **at most nine** pre-read names. Three post-read names suffice, and are necessary for $\varepsilon<1/96$ even with unlimited pre-read memory.
* For every $w$ and $0<\varepsilon\le1$ there is an online encoder with $M\varepsilon\le5777$. At $w=1/\sqrt2$ every such encoder satisfies $M\varepsilon\ge2^{-26}$. These constants certify the exponent, not a tight numerical approximation. We do **not** assert the lower rate for every irrational.

A concrete cross-check: with $w=3/4$ the passive gap is $1/48$. At exact active risk, the 9 current response tables refine to **51, 135, 185** classes as one, two and three future letters become relevant. Refinement stops at **185 pre-read names (8 bits)**; 3 post-read names (2 bits) suffice. With $w=1$ only 9 pre-read names are necessary. Both filters have the same $1/2$ contraction throughout. More accurate observation does not have a monotone cost for realizing its **own** optimal decision table.

[Experiment and passive price](MODEL.md) · [Exact quotient and sharp rates](PROOF.md) · [Lean, CPU, related work and replay](COVERAGE.md)

Run `bash verify.sh --cpu` for the independent integer/rational checks, or `bash verify.sh --fresh` with the pinned Lean environment. This is a synthetic two-mechanism identification and realization theorem. It assumes calibrated probabilities, an independent reference intervention, and a specific late binary loss. It is not a hardware claim or a characterization of arbitrary filters.

# Equal guarantees do not make two resources interchangeable

Take four independent uniform letters from a three-letter alphabet. A controller tries to put the final word in an event of **exactly 27 out of 81** words. It can sometimes replace the current letter, with success probability $\lambda$. A **pre** opportunity commits before seeing this letter. A **post** opportunity can be saved after inspection. An attempt costs one even if unsuccessful; both types cannot be used on the same position. The controller knows the event. [Exact rules and recursion](MODEL.md).

At half strength, the best guarantee against the hardest event is **29/54** for two pre opportunities and also **29/54** for one post opportunity. They are not substitutes. Consider two explicit events of the same size:

| Event, $\lambda=1/2$ | Two pre | One post | Better for controller |
|---|---:|---:|---|
| Twin | **29/54** | 91/162 | One post |
| R | 65/108 | **29/54** | Two pre |

Bold entries attain the separate minima. The table entries come from exact rational recursion. The strict reversal holds for these same events at **every** $0<\lambda\le1$, including certain replacement. Moreover, no single event attains both minima. [Event definitions and proof](CROSSING.md) · [Lean comparison](Twin.lean).

Write $W_n(r,s)$ for the minimum controlled probability over events of fair probability $1/3$, with pathwise budgets $r,s$. The exact difference is

$$
W_4(2,0)-W_4(0,1)=\lambda(2\lambda-1)/27.
$$

Thus a comparison made *after minimizing over events* even changes sign with strength. Choosing the event first yields both orderings at any fixed positive strength. This is a finite counterexample to a task-independent exchange rule, not an asymptotic claim.

## When does one hardest event exist?

* At depths one and two an event works for **every** pair of budgets. At depth three this holds exactly when $\lambda=0$ or $\lambda\ge1/4$. For $0<\lambda<1/4$ just comparing $(0,1)$ with $(1,1)$ already rules it out. [Exact transition and complete depth-three values](TRANSITION.md).
* At depth four no single event minimizes even $(1,0)$ and $(0,1)$ together at any positive strength. The exact Pareto frontier of these two gains over $1/3$ is $\lambda/81$ times $(15,36),(18,34),(21,33)$. Selecting the mode before rather than after seeing a public draw of the event changes optimal worst regret from $\lambda/27$ to $\lambda/45$. [Frontier, lottery and proof](FRONTIER.md).
* Having $r+s\ge n$ makes the split irrelevant on each fixed event. For **all** strengths the saturated minima agree at depths three and four. At half strength the values at depths one through five are $2/3,2/3,47/72,47/72,211/324$; the last is CPU-only. [Full-budget proof](TRANSITION.md#saturation-is-not-a-depth-invariance-law).

## A prediction that failed

[FORECAST.md](FORECAST.md) was fixed before the exhaustive calculation; depth four was the held-out extrapolation. This was an internal prediction, not an externally timestamped registration. The digest was recorded before running the search. The strength transition, complete frontier, regret values and two-pre crossover are **post-forecast** findings.

| Item | Observation | Verdict |
|---|---|---|
| F1 | At depth three and half strength, the forecast event gives minima $4/9,5/9,47/72$ at $(1,0),(0,1),(3,0)$. | Matched |
| F2 | That same event minimizes all budget pairs there. | Matched |
| F3 | At depth four and half strength, the three designated budgets have no common optimizer; minima $23/54,29/54,47/72$. | Matched |
| F4 | At depth four, common optimality still fails at full strength. Even the two one-opportunity minima, $14/27$ and $20/27$, are incompatible. | **Refuted** |
| F5 | At depth four, the ratio of the two separate one-opportunity minimum gains, post to pre, is $11/5$ rather than $2$ for every positive strength. | Matched |

The ratio in F5 is **not** the post/pre ratio on any presumed common minimizing event. A four-position result cannot establish or disprove a limiting exchange rate. The binary full-strength joint extremal law motivated F4; it is not an assumption in the proofs. [Prior work and scope](MODEL.md#what-is-and-is-not-borrowed).

## Reproduce

[Proof coverage and setup](COVERAGE.md) · [Lean entry point](Replay.lean) · [exact CPU record](EXACT.json) · [module audit](LEAN.txt) · [fresh replay](FRESH.txt) · [manifest](SHA256SUMS).

Run `bash verify.sh --cpu` with Python 3.10+ or `bash verify.sh --fresh` with a prepared Lean 4.36.0 / mathlib toolchain. No network or external data is needed. This is an abstract finite probability game, not a result about hardware or a universal cost metric.

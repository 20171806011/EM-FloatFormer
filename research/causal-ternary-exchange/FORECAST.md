# Frozen forecast: a fair three-letter tree

The following is an internal, pre-computation forecast, not an independently time-stamped registration. It is made after seeing the two-letter study and working through one and two letters by hand. The three-letter-depth forecasts below are informed by hand calculations on particular trees, **not** by a completed exhaustive search. Depth four is the held-out extrapolation. An incorrect prediction stays in the record.

## Fixed rules

An event has exactly $3^{n-1}$ successful words out of $3^n$. At any prefix, pre may spend one opportunity to output a chosen letter instead of a fair one with probability $\lambda$, before seeing a proposal. Otherwise a fair proposal is revealed, and post may keep it free or spend one opportunity to replace it by any chosen letter with probability $\lambda$ (failure retains the proposal). Never both on one position, and no retries. Cap each budget pathwise at the specified number. A controller knows the event and maximizes membership probability. Compare **minimum controlled success** over this fixed class of events. A common optimum means the *same event* minimizes each listed controller value, not that different events give the same number.

## Forecasts locked before running the enumerator

* **F1:** At depth three and $\lambda=1/2$, the exact minima for $(1,0),(0,1),(3,0)$ are $4/9,5/9,47/72$, simultaneously attained by an event whose root success counts are $(4,4,1)$ and whose four-success children have counts $(2,2,0)$. The fully supplied value is then strictly below the single-coordinate benchmark $2/3$.
* **F2:** At depth three and $\lambda=1/2$, this same tree also minimizes **all** budget pairs $0\le r,s\le3$. This is more stringent than F1.
* **F3 (held out):** At depth four and $\lambda=1/2$, no event simultaneously minimizes the three values at $(1,0),(0,1),(4,0)$. This asks if an apparent low-depth pattern persists.
* **F4 (held out):** At depth four and $\lambda=1$, there is still a common optimum for all pairs $0\le r,s\le4$, as there is in the binary full-control theorem.
* **F5 (held out):** At depth four the ratio of the two **one-opportunity minimum gains over $1/3$**, post divided by pre, is different from $2$. This is a finite comparison, not a prediction about a limiting coefficient.

For the held-out tests compute minima over all trees up to permutation at each node. Exact merging at fixed mass or coordinatewise dominance pruning is permitted; verify independently on smaller instances. Check common optimality by membership of the componentwise minimum in the realizable set, or by an equivalent exact feasibility test. Failure of any one forecast is a mathematical finding, not a reason to tune the prediction.

# One controller for an unknown horizon

Independent autonomous-realization result. The previous decoder-workspace release is unchanged. This package uses a different question, stationary source and proof mechanism.

**Main theorem.** At a fixed label and observation budget, if the admissible **autonomous** controller class is compact and the finite-prefix obligations are nested and closed, feasibility at every finite prefix implies one controller passing every prefix. The minimax value is the increasing limit of the prefix values and is attained by that same controller. Put all bounded stopping tests into the obligations to cover every allowed almost-surely finite stop. No horizon-known initializer, public clock or persistent free random seed is implicit.

**Three exact boundaries.**

1. **Announced versus unknown horizon.** A stationary positive-reset process on the binary field cycle has strictly noisy one-time calibration and a fixed linear target. For every announced horizon a one-bit autonomous controller matches Bayes. A common controller needs **exactly $d$ bits** to be within $1/16$ of the Bayes risk at all horizons; the same $d$ bits are optimal for both an unknown uniform stop over the first full dual cycle and all deterministic horizons in that cycle at absolute risk $3/16$. The lower bound even grants elapsed time at output. A $d$-bit homogeneous rotation construction attains the bound.
2. **Free clock versus autonomy.** In a stationary cycle with an anchored two-valued target, a free phase clock gives exact Bayes with two labels. Without it, $2m$ labels are necessary and sufficient for periods $m\ge3$, including stochastic controllers. At $m=5$, that is 10 versus 2. The degenerate period $m=2$ has only two distinct signatures.
3. **Independent versus adapted stopping.** On a stationary iid noisy flag source the exact optimum is $1/8$ for every deterministic horizon or independent stop, but $3/10$ for the almost-surely finite first-high stop. At bounded $T$ the robust optimum is $3/10-(1/5)(7/8)^T$. These are matched with one controller and no clock.

See [PROOF.md](PROOF.md): model, value theorem, fixed per-prefix budgets, noncompactness counterexample, stationarity repair, and factorizations. The simple positive-exploration example also shows why *closed* parameter and risk constraints cannot be dropped.

### Transfer to finite-resource realization

The removed assumption is that optimal terminal policies, individually redesigned with foreknowledge of their horizons, can be reused unchanged. What transfers is a **closed prefix test on the same implementation coordinates**. At each fixed memory/observation budget, intersections of prefix-feasible resource regions give the all-horizon region, provided the predicates test the actual autonomous interface. Stationary joint initialization can eliminate terminal transients if physically attainable; stationarity of the source by itself cannot. Computation, model precision, energy and unbounded action budgets are not inferred from these proofs. No physical performance or priority claim.

### Replay

Python 3.10+ standard library, x86-64 Linux Lean 4.36.0 release binaries first on PATH. No external dependencies or network calls during replay.

```sh
set -eu
sha256sum -c SHA256SUMS
out=$(mktemp -d)
for t in shift_replay stop_replay; do
  python3 -B "$t.py" > "$out/$t.json"
  cmp "$t.json" "$out/$t.json"
done
python3 -B verify.py > "$out/lean.log"
cmp lean.log "$out/lean.log"
```

* **Exact CPU:** Both JSONs were generated twice and byte-compared. The shift checks 4,336 direct posterior cells, 308 conditional risks, complete dual cycles for $d=2,\ldots,12$ and 4,140 old-beacon partitions at $d=3$. The small exhaustive partition table intentionally allows a time-aware decoder at output; it is not an autonomous-policy enumeration. Stopping/phase checks include 16,382 flag traces, 45,904 latent cells, and explicit finite near-boundary cases.
* **Lean:** 76 named statements in five source modules, 13 successful commands, warnings-as-errors trust-zero builds, named axiom audit, ordinary checker per module and one full import-closure fresh replay. See [lean.log](lean.log). Only the standard logical axiom subset (`propext`, `Classical.choice`, `Quot.sound`) is accepted by the verifier. See [official checker source](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/LeanChecker.lean); this is Lean's kernel, not an independent verifier.

| Module | Kernel-checked content |
|---|---|
| Compact | Finite-pool nested exclusion/feasibility; sequential cluster plus closedness implies nested feasibility; closed threshold and conditional denominator algebra |
| Energy | Uniform binary-character coefficients, Parseval, removing constant mode, exact rational Cauchy–Schwarz and the width/energy bound for shared stochastic encoders |
| Shift | Rational risk threshold $3/16$ forces more than half the phase alphabet; posterior mixture recursion; explicit length-seven dual cycle and eight distinct signatures in the $d=3$ case |
| Phase | Shared homogeneous support concatenation, generic continuation-signature argument instantiated at period five, exact ten-state clock construction and horizon-known binary labeling |
| Stop | Closed rational prefix-risk formula, one- and 16-tick witnesses, finite positive-hazard feasibility and large-prefix obstruction |

**Written bridges:** Finite transcript polynomial continuity; Euclidean compactness of stochastic kernels and value interchange; coupling and convergence for bounded/adapted stops; general finite-field existence/primitive cycle, exact Bayes/risk interpretation and physical observation law; asymptotic hazard and arbitrary-period phase argument, and assembly of those model statements into the implementation conclusions. These are not end-to-end formalized. The programs exercise finite models, not hardware.

Stationary finite-state stochastic controllers have a long history in partially observable control; see [Hansen and Feng, Sparse Stochastic Finite-State Controllers for POMDPs](https://www.auai.org/uai2008/UAI_camera_ready/hansen.pdf) for context. The arguments here are self-contained; the specific contribution is the quantifier distinction and exact examples, not claiming invention of compactness or stochastic automata.


# Exact finite deadline search (M4)

From the project root on Linux, run

```sh
python3 -B exact/check.py
python3 -B exact/solve.py exact/diamond.json --threshold 17/3 --clocks
python3 -B exact/solve.py exact/unsupported.json --threshold 11/2 --clocks
```

The tested dependency is the Z3 shared library 4.13.3.0 with CPython 3.12.16. Python uses `ctypes` directly. A Linux system with a discoverable `libz3` and the `qfnra-nlsat` tactic is required. The Debian/Ubuntu runtime package is usually `libz3-4`. The CLI executable and Python Z3 package are optional. To save each polynomial query, add `--audit NEW_DIRECTORY`. Each numbered file is standard SMT-LIB 2 with `check-sat`; its filename includes the observed verdict. An independent QF_NRA solver can recheck the files. The exact energy and clock values reported by `--clocks` use Z3's SMT notation, including rational terms and, when necessary, indexed real roots of integer polynomials. The reported `pe` is energy, `pl` is the fixed-path multiplier, and each entry of `duration_symbols` belongs to the corresponding edge.

## Input and mathematical guarantee

The input describes the complete legal state graph after any history-dependent state has been included in its vertices. `start` and `goal` are string vertex IDs. States at both endpoints are assumed admissible. A directed transition is a step whose positive duration is freely selectable. Each edge has `alpha>0` and `b>=0`, with holding power `b = gamma*m`. Defaults give undirected transitions with equal labels in both directions. Use `"directed": true` and separate edge records for asymmetric labels. An optional `cap` filters out every edge with `peak > cap`. When using a cap, provide `peak` on every edge, including both endpoint occupancies and any internal peak. The graph builder must check any vertex-only constraint, including the occupancy of an empty path. Positive finite deadlines, labels, and caps use integers or exact rational strings such as `"1/3"`. Costs and time are additive; stopping early is permitted. Parallel edges are distinct, with IDs equal to their zero-based input indices.

**Theorem.** Given such a finite graph and rational inputs, all globally minimizing paths and their unique clocks are exactly computable. If the goal is unreachable the feasible set is empty. The implementation enumerates vertex-simple paths and compares their optimal energies by real algebraic decision. Its result includes every minimizing path, distinguishing parallel edge IDs.

1. A repeated vertex encloses a nonempty closed subwalk. Dropping it from a timed path keeps both endpoints and all subsequent state-dependent labels, preserves the deadline and cap, and strictly reduces energy because each removed edge has positive cost. Thus every optimum is simple. The admissible empty path has time and energy zero.
2. Fix one nonempty path. Its clock optimization has a minimizer since the upper bound on total time bounds each duration, and each positive inverse-duration term diverges at zero. The objective is strictly convex. Strict feasibility holds at a sufficiently small positive common time for all steps. The nonnegative time multiplier `l`, positive durations `t_i`, and optimum energy `e` obey precisely
   ```text
   (b_i+l)*t_i² = alpha_i       for each i
   sum t_i <= D,    l*(D-sum t_i) = 0
   e = sum (2*b_i+l)*t_i .
   ```
   Stationarity gives the first equations. Substitution into `alpha_i/t_i + b_i*t_i` gives the energy expression. Convexity and complementarity make a solution globally optimal on this path. With any zero holding power the equations force `l>0` and a binding deadline. Durations with the same pair of labels coincide, so the code groups them with exact multiplicities. The energy and clock are uniquely specified. Rational input makes these existential formulas quantifier-free nonlinear real arithmetic satisfiability queries with rational coefficients. All solutions for the energy and clock coordinates are real algebraic.
3. To compare two paths, use their independent copies of the equations plus `eP < eQ`. A satisfiable strict comparison decides order. If that comparison fails, test `eP > eQ`; failure of both proves a tie by existence and uniqueness on both paths. Identical label multisets give identical minima directly. A running minimum with all tied paths thus gives a finite deadline certificate. The same construction decides any rational threshold and extracts an exact algebraic model for each winner. For algebraic input specified by isolating intervals and defining polynomials the argument extends by adjoining variables with those constraints. The JSON parser implements rational inputs.

The DFS uses an explicit stack. The number of simple paths can grow factorially with the vertex count and multiplicatively with parallel edges. The number of path comparisons is linear in the number enumerated. Exact real decisions can be expensive. This is an audit algorithm for small instances. Resource exhaustion or solver failure leaves an instance unresolved. The tests exercise the CPU implementation and the Z3 decisions. The separate Lean development has its own stated theorem coverage. The numerical line-9 certificate uses a specialized method in the project. For the decision method see [Jovanović and de Moura, Solving Non-Linear Arithmetic (2012)](https://www.microsoft.com/en-us/research/publication/solving-non-linear-arithmetic/).

## Two finite counterexamples to multiplier-only search

The graphs are reversible undirected state graphs with edge-specific operation coefficients and holding powers. Their paths describe macro-transitions. They are distinct instances from the normalized single-toggle line. If integer memory charges are desired in both examples, take `gamma=1/4`. The three branches then have edge memory charges 32, 4, and 17, respectively. These witnesses require precisely the edge labels in the JSON files.

Each branch consists of two equal-labelled steps. At fixed total duration $T$, strict convexity gives equal durations $T/2$. Write $A=4α$. The branch cost is $A/T+bT$. Under a common price $λ≥0$, its minimal augmented cost before subtracting $λD$ is $2\sqrt{A(b+λ)}$.

| Branch | Coefficient on either edge | Holding power | Effective $A$ | Energy at $D=1/3$ |
|---|---:|---:|---:|---:|
| U | 1/4 | 8 | 1 | 17/3 |
| V | 4/9 | 1 | 16/9 | 17/3 |
| W | 49/144 | 17/4 | 49/36 | 11/2 |

For each branch $A/b>D^2$, so each uses the full deadline. In `diamond.json`, only U and V occur. Their squared half augmented costs are the lines $8+λ$ and $(16/9)(1+λ)$, crossing at $λ=8$ with value 16. Thus the lower envelope follows V up to 8 and U afterwards. The left and right derivatives of the augmented cost $2\sqrt{A(b+λ)}$ at 8 are $4/9$ and $1/4$. After subtracting $λD$, the left derivative is positive and the right negative. The dual function is concave because it is an infimum of affine functions of $λ$. Its maximum equals $8-8/3=16/3$. The exact primal optimum $17/3$ exceeds it by $1/3$. The returned pathwise multipliers are 1 and 15, respectively.

In `unsupported.json`, W adds a third route. Its line $(49/36)(17/4+λ)$ has a slope strictly between those of U and V, and at their crossing its value $2401/144$ exceeds 16. For $λ<8$ its difference from V increases as $λ$ decreases. For $λ>8$ its difference from U increases as $λ$ increases. Therefore W lies strictly above the lower envelope at every price. It is the unique deadline-optimal route and attains $11/2$ with $t_1=t_2=1/6$. A search minimizing the price-weighted path cost over any set of prices misses W. The dual value stays $16/3$, a gap of $1/6$. Positive cycle costs ensure the simple-route comparisons in both graphs exhaust the optimum, including for the augmented route problem.

## Regression coverage

`check.py` checks the two diamond routes at deadlines 1/4, 1/3, 1/2, the unsupported third route, exact ties, strict irrational-value comparisons, a mixed zero/positive holding-power clock with unequal durations, all-zero holding power, capacity filtering, directed reachability, equal parallel edges, an empty route and an undirected chain of 1,100 edges. It also checks rational line-crossing, slope and gap calculations. The analytic proof above supplies the global dual bound.

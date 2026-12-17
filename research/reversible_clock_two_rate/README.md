# Two clocks are enough to isolate a clock benefit, but the nine-node path benefit does not require dynamic clocks

**Start with the negative control.** The 19-move path can beat the 17-move path even if every move on both runs uses the very same clock. With τ=1/2 the two path costs are 73.75 and 74.25 (time 9.5 and 8.5, respectively, both within D=12). A two-path comparison alone therefore does not identify a causal advantage from dynamic clocking. Conversely, on the *same fixed 17-move path*, an attainable two-rate program costs 72.5 at zero switching overhead, less than even the best arbitrary real-valued **constant** clock, √5474 ≈ 73.9865. This second comparison isolates a genuine clock-flexibility advantage under the toy assumptions.

## Contract

Free persistent base 0, all other pebbles initially absent; toggle i only if i−1 is present, ending with only 9. No erasures, no randomness or failures. Peak capacity at least 9. Load m is mean of occupied counts immediately before/after an event, excluding 0. α=γ=1 throughout. Normalized operation energy is 1/τ+mτ. Short path: +1,…,+9,−8,…,−1. Long path: +1,+2,−1,+3,…,+9,−8,…,−3,+1,−2,−1. Python independently checks legality and goal. Sum m = 161/2 (short) or 143/2 (long). At a common constant τ the difference long minus short is 2/τ−9τ. Long therefore wins for τ>√2/3 if feasible on both (τ≤12/19). Optimal independent constant clocks for the two paths are not needed for this claim.

## What finite clock access changes

Lock a physical-style but **illustrative** two-mode interface: fast τ=1/3, slow τ=2/3. Each event takes one unbroken mode; no averaging/pulse-width mixing inside a move. The first mode is free, no reset-to-initial fee, every interior change costs c≥0 in normalized energy and zero time. Hard deadline 12, no idle leakage after completion. No cost figures here are empirical device measurements. In units of one-sixth energy and one-third time a step of weight u=2m has fast cost (18+u,1) and slow cost (9+2u,2); a schedule with s slow events on L moves satisfies L+s≤36.

| Fixed pebble path | Best base energy: zero switches | Exactly one | At least two | Attaining cut indices (one; two) |
|---|---:|---:|---:|---|
| Short (17) | 467/6 | 447/6 | 435/6 | 4; 4,13 |
| Long (19) | 485/6 | 453/6 | 433/6 | 6; 6,13 |

Cuts are zero indexed: 4 means switch before the fifth move. Zero-switch witnesses start fast. One- and two-switch witnesses start slow. The shortest total cost on each *specified* path at any c≥0 is the minimum of the three displayed base costs plus 0, c, 2c respectively. Proof: zero and one switch need only enumeration over both start modes and the legal cut; the sum of per-step cheapest charges lower-bounds *every* trace, even ignoring the deadline. Two switches already attain that bound within the deadline on each path: slow/fast/slow durations by number of moves are 4/9/4 and 6/7/6. Thus all counts k≥3 are dominated when c≥0. All six witnesses meet the deadline; no assumption of an optimal number of switches was built in. A mode trace gives exactly its ordered interior cut set, and vice versa.

The optimizers on the short path use two switches up to c=2, one from 2 through 10/3, then none; long uses two up to 10/3, one through 16/3, then none. Both adjacent winners tie at each own breakpoint. Comparing full envelopes: long wins iff c<7/3, ties at 7/3 (each costs 461/6) and short wins iff c>7/3. At this exact crossing short uses one switch, long two. This is a threshold between *these two fixed paths under this specific two-rate interface*; it is not an optimality proof over all legal pebblings, all rate pairs, or an estimate of an actual switch price.

## Independent clock-only control

For the short path at any continuous constant τ the cost is 17/τ+(161/2)τ≥2√(17·161/2)=√5474; equality at τ=√(34/161), with total duration <12. Its two-rate cost of 435/6+2c is achieved by an explicit trace of total duration 25/3, without changing memory path. In particular it beats all constant clocks at c=0. In fact it continues to beat even the best continuous constant up to the **strict** break-even c=(√5474−435/6)/2 ≈0.74324: that break-even lies in (0,2), where the two-switch solution is optimal, and all the other envelope pieces afterwards are ≥√5474. This is a different threshold from 7/3. For orientation the ideal arbitrary-per-move optimum on that path is ≈70.80157 at zero switching cost, from τ_i=1/√m_i with deadline slack. The three meaningful comparison levels on the *same path*, at c=0, are 70.80157 (continuous per-move), 72.5 (two modes), 73.98649 (best constant).

## Verification and limits

Run `bash reproduce.sh` with Python 3.9+, Lean 4.36.0 (`lean` and `leanchecker` on PATH) and matching built mathlib on LEAN_PATH. The standard-library CPU checker enumerates every mode word (2^17+2^19): 131,072 and 524,268 are deadline-feasible respectively; it reports the cheapest trace at each exact switch count, recomputes legal pebble paths and both calendar rankings. Lean checks all cut families for the registered two trace-load lists, global per-step lower bound, witnesses, real-valued envelopes and crossing, the constant-clock costs, and strict dominance of the two-mode witness over every continuous constant on the short path. Mapping the physical pebble moves to those input loads, unrestricted continuous one-path minimization by AM–GM, and the policy semantics are explained here; no circuit or physical-temperature claim, actual clock experiment, or theorem about hardware energy. No additional fees paid.

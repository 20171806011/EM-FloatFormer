# Reproducibility and claim boundaries

## Kernel record

Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Namespace `Gate`. The [record](LEAN.txt) has 121 named theorem reports, **63 in the new files and 58 inherited**, not a count of independent scientific results.

The first seven modules (`Market`, `Strategy`, `Water`, `Allocation`, `Certificate`, `Deterministic` and `Switch`) are unchanged from the [prior two-read experiment](https://github.com/20171806011/EM-FloatFormer/tree/b948d1241923473f5030db456e4999b208906818/research/causal-binary-exposure). They define the market, centered Brier gains, branch and root plans with voluntary stops, public nonnegative fees, the informed optimum, arbitrary finite lottery and exact unrestricted value. They are included to make the verification independent of that checkout.

| Added source | Reports | What the kernel checks |
|---|---:|---|
| [Toll](Toll.lean) | 9 | Price pair and sign-tilted prior, leftover member, valid probabilities, summed spacing inequality with $1/3600$. |
| [Slots](Slots.lean) | 5 | A quote on the actual finite menu, padded branch labels, informed lower value and weighted gain bound for every whole plan and arbitrary real reports. |
| [Counts](Counts.lean) | 5 | Uniform seed cells, their count spacing, and the direct all-price lower bound `tape_gap`. |
| [Round](Round.lean) | 4 | Existence of top-score selection, floors and integral tickets, support preservation, rounding error and nonnegative weighted shift. |
| [Compensate](Compensate.lean) | 5 | Continuous full strip, adjusted forecast and per-ticket gain on an actual informed purchase pattern, including zero counts. |
| [Tape](Tape.lean) | 5 | Ticket replication and summation, `uniform_sandwich` with upper constant 16. |
| [Seats](Seats.lean) | 5 | Active-cell amplitude, interleaving two branch assignments while charging their joint entrance, choice of lower-fee orientation, existence of a covering cell map. |
| [Strict](Strict.lean) | 4 | Assembled uniform controller, margin $U/(4N^3)$ for $s\le N$, embedding into a bounded-support lottery. |
| [Capacity](Capacity.lean) | 4 | Omitted-member obstruction, eligibility threshold for both resources, impossibility of exact finite uniform sampling. |
| [Catalog](Catalog.lean) | 5 | Arbitrary fixed finite catalogue, positive spacing, weighted plan test and a strictly positive price-uniform excess. |
| [Matching](Matching.lean) | 9 | Reserve identity, pair penalty, telescoping and crossing inequalities, outlier bounds and validation of a paid root on a zero-value branch. |
| [SwitchedTape](SwitchedTape.lean) | 3 | `switched_threshold`, `bit_price` and `finite_menu_of_seeds` specialized to a subgroup of the unchanged ambient switched menu. |

[Replay](Replay.lean) imports the entire proof chain. The formal uniform contract is, with $K>0$,
$$
\forall c,\ \exists p:\mathrm{Fin}(K)\to\mathrm{Plan},\
\forall i,\quad W_i(c)-\epsilon\le K^{-1}\sum_{k=1}^K\mathrm{net}_i(c,p_k).
$$
Here physical gains in Lean retain the factor $U$; `chunk K` is $1/(2K)$. The construction is a common plan table, not one table per actual history. The support contract `limited` quantifies a new finite lottery of cardinality at most $K$ for each quote. The finite catalogue contract permits selecting a distribution and a new assignment per quote, not new probability masses. The bit ceiling is connected to the finite uniform source by the written pre-sampling and padding argument.

**Written, not end-to-end Lean:** derivation of the physical joint law from centered Brier expectations; clipping and compactness; the closed form for the private free quote at arbitrary $K$; the improved upper constant 4 by pairing $N$ rounded tickets; the complete alternating matching construction, active-count bookkeeping and hence exact odd support; old-name partition counts; countable-seed, sampling-time and entropy statements. The stronger constant 4 and the odd-support result are not inferred merely from finite tests.

## Independent exact CPU

[oracle.py](oracle.py) uses Python integers and fractions, no theorem code, no floating-point optimization or Monte Carlo. [Reference output](EXACT.json).

- **6,965 uniform occupancy vectors** over 16 size/source settings, including unused slots. At the re-priced singleton test the checker optimizes continuous reports by matching an explicitly fitted table with an independent prior bound at every occupancy. For positive $q_i$ it sets $\lambda_i=(t-d_i)_+/(2q_i)$ until total mass one, capping $t$ at the cheapest zero-occupancy price and assigning residual there if needed. It checks equality between the primal minimum saving adjusted for $d_i$ and the prior expression (4). Because entry is free and the two menus have identical private prices, any such integer allocation can be packed into plans. Paid non-key actions are dominated by stopping.
- **5,076 distinct occupancy vectors** from three small fixed catalogues. The checker enumerates all atom/receipt maps to private keys or stop, computes the minimum positive spacing on the padded full assignments, and checks the strict gap against the true best fixed-quote value.
- **2,148 rational water-fill profiles**, including 178 odd full-support profiles. It compares the prescribed alternate pairings by their actual compensated gain, and checks 6,444 integer ticket roundings. These algebraic tests include profiles not required to arise from physical prices.
- **Direct physical checks:** rational price lists with known strip profiles, oriented pairings and explicit plans. The checker reconstructs the four sign/target atoms for $u=1/4$, evaluates forecasts from Brier loss, and independently optimizes the informed branches. It checks 328 paired plans, 483 entered uniform policies and 829 uniform root stops, including seven cases with zero informed values in the paired suite. A separate strict-threshold suite covers 396 entrances and 72 immediate stops, with both singleton and complement actions available at nontrivial fees.
- **51,440** steps of the geometric reassignment algorithm on rational demand vectors, checking nonnegativity and exact residual at every step. Infinite convergence is a written argument.

## Replay instructions

Run `bash verify.sh --cpu` from this directory with Python 3.10+ and assertions enabled. It checks [SHA256SUMS](SHA256SUMS), reruns the independent checker, and requires the exact JSON bytes to match. `bash verify.sh` also recompiles the Lean files with `--trust=0 -DwarningAsError=true` in a fresh temporary directory, compares the logged theorem reports and runs `leanchecker -v` on each of 20 modules. Only `propext`, `Classical.choice` and `Quot.sound` are allowed in named theorem axiom reports. `bash verify.sh --fresh` additionally runs `leanchecker --fresh -v Replay` on the full transitive import closure. At preparation all module replays and the fresh import replay passed; the latter is checked by exit status and is not appended to the fixed ordinary log.

Use `M2_TOOLS` pointing at the parent of `lean-4.36.0-linux` and prepared `mathlib4`, or supply `PATH` and absolute `LEAN_PATH` entries. The scripts install nothing, access no network and write no generated Lean objects into this directory.

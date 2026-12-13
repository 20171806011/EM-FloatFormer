# Reproduction and formal scope

## Reproduce

Use Python 3.12 (tested 3.12.16), standard library only. From this directory:

```sh
bash verify.sh --cpu
```

For Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, use a built [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its dependencies. Set `M2_TOOLS` to the absolute parent of `lean-4.36.0-linux` and `mathlib4`, or supply absolute `PATH` and `LEAN_PATH` entries. No downloads or package installation.

```sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh --fresh
```

The ordinary verifier checks the SHA-256 manifest, regenerates [EXACT.json](EXACT.json) byte for byte, and builds clean copies of the Lean sources in a temporary directory. Each module is elaborated with `--trust=0 -DwarningAsError=true`. Named theorem axiom lists must use only `propext`, `Classical.choice` and `Quot.sound`. Each module is replayed with `leanchecker -v`. The output record must match [LEAN.txt](LEAN.txt) byte for byte. The second command also runs `leanchecker --fresh -v Replay` on all transitive imports. That additional replay was run to completion. `--emit-lean` generates the Lean record only; it is not a substitute for the audit command.

There are **257 named Lean theorems: 109 new and 148 reused**, not 257 new results. The first 23 modules through [Frontier.lean](Frontier.lean) are verbatim from the [pinned cyclic-clock release](https://github.com/20171806011/EM-FloatFormer/blob/2d33f285c9cb381783b36f4a3e80346ea1d7d511/research/causal-cyclic-clock-memory/README.md), including its earlier imports. [Replay.lean](Replay.lean) is the new import root. The 15 substantive new modules are grouped below. No output from the Python oracle enters a formal proof.

## Common formal model (14)

[Private.lean](Private.lean) defines `Dist` as a finite nonnegative real vector summing to one. A `Private M` consists of an initial law, a fixed row `step : Input → M → Dist M` and a deterministic table `stop : M → Plan`. No time index or historical argument is exposed to the controller. Lists are newest-first so `i::w` means append letter `i` in physical time. `world` uses inverse age at gap zero. The imported physical law and risk identity link this coordinate and the sign-indexed answer tables to the noisy experiment, not just a chosen distance proxy. `sameAnswers` is the common signed answer convention used by both constructions. The lower proofs allow the full plan type.

## Fixed-word expectation: arbitrary protocols (37) and realization (42)

* [Stairs.lean](Stairs.lean), [Discount.lean](Discount.lean), [Projection.lean](Projection.lean), [Flow.lean](Flow.lean) and [MarkovPrice.lean](MarkovPrice.lean) prove `Marginal.markov_price` for the arbitrary homogeneous one-letter chain of `Private M`. It includes finite weighted projection, exact cancellation, an adjacent-gap potential and a finite-horizon bound without requiring a common estimator table across horizons.
* [Proxy.lean](Proxy.lean) and [PrivateLower.lean](PrivateLower.lean) transfer the bound from the discounted target to actual plans. `private_obstruction` takes the unary risk guarantee alone. `stream_obstruction` takes `admissibleRisk`, the raw physical loss averaged over the current name law at **each** finite input word.
* [Bands.lean](Bands.lean), [Segments.lean](Segments.lean), [Neutral.lean](Neutral.lean) and [Reload.lean](Reload.lean) build one finite name type, select fixed transition rows for all letters, and prove the quadratic potential bound by induction over all words. `private_realization` returns the resulting writer with `sameAnswers`, `admissibleRisk` and the name count. No cutoff based on the true hidden state is allowed. These are mathematical existence proofs over exact reals, not verified samplers for a bounded number of coin flips.
* `cutAt` is a positive inverse root, `cut_law` states $a^p a^2=\delta^2$, and `targetSize` is $1/a^p$. Thus the actual formal bounds correspond to the written exponents without relying on numerical approximations.

## Simultaneous tape: finite survival and realization (16)

* [Escape.lean](Escape.lean) defines `passes` with the physical loss at the fixed current name and proves the collision along any deterministic successor map after a load. [Tapes.lean](Tapes.lean) defines `commonPass` by a finite recursion on the **same** sequence of actual writes: draw the load name, test, then draw and test each of $H$ idle writes, repeating for $n$ blocks. It is not a product of separately averaged prefix probabilities. `repeated_failure` proves the geometric upper bound, and `no_common_tape` gives one block length for which finite survival falls below every positive threshold. `simultaneous_lower` needs only a positive lower bound on survival uniform in $n$ for each $H$; that lower bound may even depend on $H$.
* [Simultaneous.lean](Simultaneous.lean) specializes the previous deterministic construction to period 1, proves that its actual states equal `world`, and embeds it by point-mass kernels. `simultaneous_realization` yields a deterministic witness passing on every word with the claimed cardinality and signed answer table. `simultaneous_blocks` gives survival exactly 1 at every finite block count.
* The infinite iid tape sample space and counterfactual couplings are **not** constructed in Lean. The written step is that a simultaneous success event of probability $r>0$ is contained in every tested finite-prefix event and therefore forces `commonPass` at least $r$ for all $H,n$. Conversely, the deterministic witness needs no random tape. No selection of a favorable measure-zero tape is used.

## Independent exact CPU checks and written steps

[oracle.py](oracle.py) imports no project code and uses integer, rational and sign-safe squared comparisons. See [EXACT.json](EXACT.json).

1. The small $p=2,\delta=3/10$ [two-versus-three result](TAPES.md#an-exact-two-versus-three-example) is a **written proof with exact arithmetic checks**, not a Lean specialization. The oracle checks 16 convex endpoints, the tail constant, all three deterministic error ranges, the early/late chord constants and all 9 modal-map/start combinations on one or two states.
2. The independent finite-chain test enumerates every transition row and initial law with weights in multiples of $1/2$ on 1, 2 or 3 names at $q=1/2,3/4,7/8,15/16$: **5,296** chain/start/discount cases. It uses horizons $3,8,16,43$ reaching $q^L\le\min(1-q,1/8)$, direct powers of the laws, zero-mass conventions and sorted gap sums. It checks the exact cancellation identity and both bounds on the discounted bill. It does not optimize over real stochastic kernels.
3. Six $p=2$ constructions with $\delta=1/s^2$, $s=2,3,4,6,8,12$, enumerate the high cells and low grid, generate all four rows per name, and check nominal high-cell propagation, conversion, support and reachability. There are **28,437** names in aggregate (27,788 reachable), **113,748** rows, 148,692 support edges, 78 high-to-low rows and 34,936 rows with irrational low-grid probabilities. For the latter, with $D=1/h$ and $X=Dj/\sqrt{D^2+j^2}$, the neighbors are $k=\lfloor X\rfloor$ and $k+1$ with upper probability $X-k$. The scaled variance bound $(2k+1)X-k(k+1)-X^2\le j-X$ is checked by squaring nonnegative sides. Hashes record **support**, not probabilities. These counts are not optimal widths. The full invariant for arbitrary true states and words is in Lean, not inferred from the graph tests.

The asymptotic notation, conversion from names to bits, orientation via the reachable closure and comparison to other counting objectives are written consequences or context. This package does not formalize an iid bit generator, the cost of random sampling, empirical performance or a general lower bound for all analytic dynamics.

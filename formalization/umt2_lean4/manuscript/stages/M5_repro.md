## Appendix C. Proof and code map

### C.1 Directions of dependence

* The model and elementary tools of §1 give finite covers and the all-posteriors criterion. The finite-test gap S uses the outside game theorem **only** in §2.1. H uses S, not P or F. Ordinary induction and an effective local rule compiler give both directions of H.
* P uses §§1, 3–5 for **arbitrary** test values $v$, without invoking their computability or hardness. The interface is two inequalities and a construction when $v=1$. F changes the buffer and adds a passive column, using the entropy arguments and the **linear** extraction estimates before substituting the square root. The exact lower bounds in §7 need H and F; the strict hardness and approximation proofs there need only S and a quantitative gap. The approximate binary transfer in §7.3 does not establish equality.
* §§8–9 are positive mathematics independent of S. §10 uses the price and entropy estimates of §§3–6, **localized** to a possibly very thin subset of positions, the gap S, and the finite bridge of §8. §11 needs §§1, 8–9 only. §12 is a second route to gap hardness from S with a price restriction not achieved by F; it reuses elementary permutation and rounding arguments, not the correctness of the F reduction.
* Appendix B gives the U route, not a hidden premise of P. The original E metric argument is rederived in §12. The ancillary outside hypotheses for M are not premises of these reductions. Inspect the four source ledgers for the other source statements, and the two full audit reports for the independent assessment of the assembled work.
* W uses S in its precise gap-$1/2$ form for a **single** test value with a specified degree. The discounted counter and finite-clock estimates in §§13.2–3 themselves require no S. V (§§14–16.4) uses §§1, 3–6, 8 and the projection argument of §10.3, and applies to **any** finite rational score. Combining W and V gives §16.5. The interval variant uses the same exact entropy contact.
* S₁ and the counter compiler (§17.4) are elementary. The fixed-shape proof X applies the weighted version of V and a further entropy estimate, using S₁ for the strict section and S₂ (which needs S) for second-level hardness. §18.7 uses S₁, not S; the stronger margin guarantee of §18.8 uses S. The exact binary transfer Y works at every block size, preserving the earlier hardness statements with growing dimensions. Its proof from §§1, 4 and 8 does not require any hardness result. The direct three-action example in §19.5 requires only §§1, 8–9.
* Z uses **exact size** in V. The stopped-tree argument, finite-block recognition hardness and least attaining block obstruction are independent of S. The mixed-index sparse-digit construction, the combined line of §20.7 and the third-level lower bounds use S. The proofs do not require empirical regularity in an unknown sequence of larger finite models. The scaled-guard construction in §20.8 is an exact rational extension of any finite table, using §18.7 (without S) for its $0'$ critical-scale lower bound.
* `Metr` (§21) embeds general normalized tables via §19 (for fixed two-price metrics) and §1 (independent tags) at $0<L<D<H\le 2L$, preserving the respective S-dependencies of the underlying §7, §18, §19 and §20 reductions; §21.2 uses §19 at $d=1/2$ and §7 (requiring S for fixed-error hardness when $\sup_t t\eta(t)=\infty$); §21.3 omits the binary lift to embed fixed-dimension reductions of §18 and §20 in $[L,H]$-metrics and derives the critical-scale $1/2$-error threshold from §18.7 without S. For the fixed-vs-input cutpoint separation below $L$ (§21.5, $0<D<L<H<2L$), fixed-$r$ decidability and $D=0$ use only §8.1/§21.1, while the input-cutpoint $\Sigma^0_1$/$\Pi^0_1$-completeness and constant-error unapproximability embed the §7.5 source curve (Theorem F, conditional on S via §2.1) through §19.1's sharp balanced fiber size `(19.2a)` and an asymmetric two-scale metric construction verified by §§1, 8.

### C.2 One command, offline

From the workspace root in Windows PowerShell, using CPython 3.12:

```powershell
python -IB -X utf8 repro/run_all_umt2.py
```

The runner requires assertions. The child processes use isolated imports, disabled bytecode and UTF-8. It runs all 40 verification stages: the release inventory, both deterministic monograph builders (`build_umt2_monograph.py --check` and `build_umt2_html.py --check`), the v2 dependency atlas (`729` nodes, `1,601` edges, `27` slices, `21` side sinks), the local certificates and promoted §19.6/§20.8/§21 checkers, and **regenerates** the supplier's fifteen mathematical outputs under the adapter documented in Appendix A. It does not call a network API. Temporary children use fresh directories inside the workspace. The validation is deterministic; timings, host names and paths are not proof data. The developer option `--review` runs the same numerical, proof-input and replay checks without requiring final release seals from the two reviewers; it is **not** the release command.

```powershell
python -IB -X utf8 repro/build_umt2_monograph.py --check
python -IB -X utf8 repro/build_umt2_html.py --check
python -IB -X utf8 repro/check_dependency_graph.py
python -IB -X utf8 repro/check_reduction_compiler.py
python -IB -X utf8 repro/check_game_bridge.py
python -IB -X utf8 repro/check_cutpoint_separation.py
```

The manuscript is built in numeric order from `stages/M2_*.md` and `M3_*.md` (through `M3_99_metric.md`, §§1–21), with the staged title and appendices explicitly listed in the builder; `build_umt2_html.py` deterministically renders `UMT2_DECIDABILITY_MONOGRAPH.md` into the self-contained offline reader `UMT2_DECIDABILITY_MONOGRAPH.html` with zero external URLs or scripts. Each builder's `--write` is a separate regeneration action. The offline certificate checks do not overwrite expected examples. The outer `UMT2_SHA256SUMS.txt` binds the delivered artifacts (not itself or launcher-owned files). Hashes check reproducibility, not authorship.

### C.3 Running examples

A finite test is JSON. Signed integers denote one-based generator names or their formal inverses. The first fix bit is the most significant bit of the truth-table index. Use literal multiplication, with the rightmost letter acting first. The following examples print to stdout and need no files.

```powershell
'{"generators":1,"words":[[1],[1,1]],"accept":[0,1,0,0]}' | python -IB -X utf8 repro/umt2_core.py
'{"generators":1,"words":[[1],[1,1]],"accept":[0,0,1,0]}' | python -IB -X utf8 repro/umt2_core.py
'{"generators":2,"words":[[1,2],[-2,-1]],"accept":[0,1,1,0]}' | python -IB -X utf8 repro/umt2_core.py --fixed 7/8 3/5
'{"bits":[1,1,1],"edges":[{"x":0,"y":1,"allowed":["10"]},{"x":1,"y":2,"allowed":["10"]},{"x":2,"y":0,"allowed":["10"]}]}' | python -IB -X utf8 repro/game_to_test.py --risk
'{"c":[[[0,1]],[[1,0]]],"D":"1/4"}' | python -IB -X utf8 repro/finite_cuts.py 1 1/5
```

The last line returns `<` since $1-h_2(1/4)<1/5$. It compares $R_b/b$, not an arbitrary $R_J$. The exact solver is exhaustive and intended only for small cases. Its table axes are input, question, action. If supplied, `divisor` divides prices but not the normalized budget. Prices may be exact rational strings. Subtracting the row minima is built in.

For a game list the answer length at each vertex and the positive-support edges, indexed from zero. An allowed string concatenates the two answers. On a loop the answer is used twice. The default output of `game_to_test.py` is a conjunctive normal form on the listed fixed-point bits; a negative literal negates the bit. `--test` expands the Boolean table (potentially exponential). `--risk` selects the dense chart of §7.4 if its coverage guard holds, otherwise the finite-test compiler. The finite games here are **explicit**, not an implementation of the outside Turing-machine-to-game theorem.

The default `umt2_core.py` selects the two finite-test dense charts when applicable and otherwise gives an indexed F table. `--general` forces F; `--fixed D r` forces the interior-budget chart at a positive rational comparison, using §6 for $1/4$. `CompilerF.expand_F()` is a finite nested enumeration rule for the full table, **not a practical command** at those sizes. In the general case the CLI returns an exact generator specification: the source, coding constants, buffer-count expressions and rational $L_F$. The code supplies the row-order and per-cell functions. A cell uses the buffer indices only through the comparison $(x-y)\bmod N\ge Np_0$. Its evaluation conditional on that bit does not approximate either price. Even writing the integer $N$ in binary can be impractical. The general case must not be confused with the small dense outputs, or an impractical finite code with a succinct-input hardness assumption. The reductions prove impossibility even for algorithms taking **expanded** matrices.

**Counter programs and rational scores.** The following are Windows PowerShell pipelines. The first two emit fully expanded rational risk matrices on a halting and a nonhalting program. The next two test a loop with and without termination, without a forward-jump guard. The final command returns only the small fields of a rational-score descriptor for $D=1/4$ (the fractions for the two tiny coefficients in the full JSON use hexadecimal numerators and denominators). Use the case-sensitive JSON reader below: Windows PowerShell 5's `ConvertFrom-Json` conflates the distinct parameters `H` and `h`.

```powershell
'{"registers":2,"program":[["inc",0,1],["dec",0,4,2],["dec",0,3,4],["halt"],["sink"]]}' | python -IB -X utf8 repro/check_reduction_compiler.py --counter
'{"registers":2,"program":[["inc",0,1],["dec",1,4,2],["dec",0,3,4],["halt"],["sink"]]}' | python -IB -X utf8 repro/check_reduction_compiler.py --counter
'{"registers":1,"program":[["inc",0,1],["dec",0,2,1],["halt"]]}' | python -IB -X utf8 repro/check_reduction_compiler.py --counter --clock
'{"registers":1,"program":[["inc",0,1],["dec",0,2,0],["halt"]]}' | python -IB -X utf8 repro/counter_to_risk.py --clock
'{"generators":1,"words":[[1]],"numerators":[3,1],"d":3}' | python -IB -X utf8 repro/value_embedding.py 1/4 | python -IB -X utf8 -c "import json,sys; d=json.load(sys.stdin); print({k:d[k] for k in ('chart','q','l','P0')})"
```

Counters start at zero. Use `["inc",j,dest]`, `["dec",j,zero,positive]` (decrement only on positive), `["go",dest]`, `["halt"]` or `["sink"]`; all indices are zero-based. The option `--clock` forces the general chart even on ranked examples. No unknown termination answer is supplied to it. In the paired loops counter zero progresses through $0,1,0$; the YES control branches at zero to halt at time 3, whereas the NO control alternates increments and decrements forever. Their score suprema differ by exactly $4^{-3}/(K+1)$ by §17.4.

In the general chart `FixClock.kernel()` builds a `FactoredV` object with the complete finite word predicate and rational arithmetic recipe. Both `cell_form` (full role list) and `prototype_cell` (§17.4, compressed family) specify normalized cells by triples. Buffer match bits, tuning zero-set membership and auxiliary mismatch class suffice; no comparison against a floating point threshold is made. These are executable **indexed** outputs, not a dense table. The unrestricted `expand_score`, `expand_risk`, `expand_F` and `expand_V` implement the mathematical enumeration rules; finite in the computability proof does not mean executable to completion in a bounded Windows process. Even an intermediate integer or tuple may exceed a machine's address or index space. Do not run these expansions at theorem sizes. Use the guarded dense charts for complete materialization. CLI modes that remove the decimal integer conversion limit are for trusted local input; when importing, the caller is responsible for any such conversion limit.

### C.4 Certificate inventory

| Program in `repro/` | Finite evidence |
|---|---|
| `check_sources.py`, `platform_io.py` | SHA-256 and Git IDs, archive CRC and checksums, replay in fresh trees; Appendix A |
| `check_dependency_graph.py`, `source_graph.py` | v2 proof-unit coverage and DAG (`729` nodes, `1,601` edges, `27` slices, `21` side sinks, `1,090` citations to `1,729` targets), continuation and external-dependence checks |
| `build_umt2_monograph.py`, `build_umt2_html.py` | deterministic UTF-8/LF assembly of `UMT2_DECIDABILITY_MONOGRAPH.md` and self-contained offline reader `UMT2_DECIDABILITY_MONOGRAPH.html` |
| `check_audit_repairs.py` | posterior and symmetry counterexamples; M/J corrections; Fourier, Hall and rounding tests |
| `check_game_bridge.py` | syntactic compilation vs walk calculations, loops and both triangular games |
| `check_reduction_compiler.py` | full dense columns and noncommuting cosets, mixed-word F strata, exact normalization and amplification |
| `check_rigidity.py` | all empirical profiles at $q=32$; 512 masks of a three-point noncommuting action; deliberate word, color, inverse and copy corruptions; weighted load repair |
| `check_exact_lp.py`, `finite_cuts.py` | rational vertices, algebraic comparisons, common roots and endpoint cases |
| `check_graph.py` | primal and dual fractional covers, tensor inequalities, ultrametric rescaling and a hypergraph obstruction |
| `check_boundary.py` | archived 3,888 two-site decoder checks, integer length-480 comparison, three-input rational joint mixtures and two-price inequalities |
| `check_inherited_cover.py` | reproduces the disjoint-triangles failure, verifies the in-memory repair and the smaller-size exclusion |
| `check_counter.py`, `counter_to_risk.py` | two dense ranked matrices, actual loops, 96,926 clock roots at finite depths, illegal wraps and fabricated halt states |
| `check_value_embedding.py`, `value_embedding.py` | exact reciprocal constants, score and mode checks, full masks on three sites and normalized cells |
| `check_factored.py` | direct loop-to-risk kernels, $2^{138}$-role compressed probes and a cross-check at 32 roles |
| `check_dimensions.py` | selector controls, outer absorption, normalized fixed-cut and finite-visibility inequalities, computable margins |
| `check_binary_lift.py` | coupling defects, balance and every price of the 24-input example |
| `check_binary_direct.py` | 5,700 triple separations, 4,500 joint responses and an exact rational cut in §19.5 |
| `check_two_prices.py` | $50\times 18\times 2$ two-price witness (`two_prices_50.json`), 450 ordered mark separations, 500 protecting sets, 1,620 joint strategies and 197 integral split candidates in §19.6 |
| `check_two_questions.py` | the §11.5 decoder, exact polynomial identities, interval bounds and price control |
| `check_recognition.py` | cancellation events, all 4,845 count partitions on 16 points, stopped trees, sparse dates and adverse stopping |
| `check_guard.py` | 6 upper columns, 104 posterior vertices, full $3\times 3\times 6$ scaled guard path (`guard_path.json`) and `--path s` extension in §20.8 |
| `check_metrics.py`, `metric_extension.py` | two $54\times 54$ distance matrices (`metrics_54.json`), 314,928 triangles, 2,970 quarter laws, 54 two-site comparisons, indexed two-price cells and bandwidth/guard thresholds in §21.1–§21.4 |
| `check_cutpoint_separation.py` | fixed-cutpoint cutoff, metric triangle axioms, (21.5)–(21.9) rational convexity and Gibbs bounds, uniform-cloning collapse and `finite_cuts` separation in §21.5 |
| `check_referee_copies.py` and `check_referee_*.py` | fourteen independent supplementary blocks, matched to the reports and run separately; E/J from the source ledgers, H/P/F/N/boundary/sparse/W/V/X/Y/Z/R from the topical reviews |

The codes on the referee files are identifiers, not a second theorem numbering. In particular Y and Z discuss the binary examples and Z also covers §11.5; R reviews recognition (Theorem Z). Those reports include background checks and exploratory refinements outside the main claims.

In `certificates/` the dense paired outputs are `game_yes/no.json` (each $6\times1\times48$), `power_yes/no.json` ($6\times1\times24$), `orbit_yes/no.json` ($6\times1\times768$) and `counter_yes/no.json` ($6\times1\times30$). Names with “yes/no” abbreviate two separate filenames. `mixed_yes/no.json` contains indexed F data and exact price slices, and `loop_yes/no.json` gives the general counter kernel descriptors and actual symbolic cell strata. `boundary_tables.json` includes the A example, §11.3 and a one-price control. For this control the zero pattern is unchanged but the budget is set to $1/4$; §§11.4–5 separately keep **both** zero pattern and budget fixed. `two_questions.json` includes §11.5 and its control, while `guard_path.json` stores the full $3\times3\times6$ scaled guard endpoints at $s\in\{1/2,1\}$ (`H=10**16`, normalized `D=991/(100H)`). `binary_24.json` and `binary_100.json` are the full $24\times105\times4$ and $100\times30\times3$ binary tensors, `two_prices_50.json` stores the $50\times18\times2$ two-price witness and its one-price control, and `metrics_54.json` stores the two $54\times54$ reconstruction metric matrices of §21.4.

The status of each claim and the limits on interpretation are in `UMT2_ACCEPTANCE_MATRIX.md` and `STATUS.json`. No sample size turns the checks in this appendix into proofs of all-length or undecidability statements. Those use the quantified arguments above.

# UMT-2 Final Closure Report (`Theory A` Undecidability & Sharp Decidability Boundary)

**Mission:** Independent Mathematical Audit, Gap Closure, Cutpoint-Separation Extension, and Sealed Release of `UMT-2`  
**Verdict:** **Outcome A, with local precision repairs and `§19.6 / §20.8 / §21` extensions (`21` chapters + `3` appendices, `40/40` verification stages passed, `0` skipped, assertions ON)**  
**Pinned Review Target:** `REVIEWED_SHA256: d5637ade466b844a16c22eac4cd0642687f57f3063330339b461c8757d9315ff`

---

## 1. Executive Summary & Hard-Guardrail Compliance

Following the clean shutdown of the prior Codex session at `2026-12-29T12:03:24Z` (99% weekly quota limit), all remaining mathematical proofs, referee triage, v2 source dependency-graph promotion, offline HTML reader generation, two-pass independent adversarial audits, and final sealing were executed natively to closure.

Every non-negotiable guardrail was strictly respected:
- **Zero external LLM/Codex API calls:** `codex`, `freehand`, and OpenAI APIs were never invoked (`0%` usage).
- **Zero Lean/Lake runs:** `lake` and `lean` were never executed on Windows (`proof_assistant_formalized: false`).
- **Source & sibling workspace immutability:** `source_archive/` (`10` pinned blobs + `MANIFEST.json`, SHA-256 `afa1fab37ef65ca1567f5373a8d40047ce98f45d7b857049474fc90a214821b9`) and `EM-FloatFormer` were never mutated.
- **Brutal scientific honesty:** Every proof gap, quantifier constraint, ceiling slack, and external-premise dependency (`S`) was surfaced and either rigorously closed or explicitly excluded from the theorem statements.

---

## 2. Complete Verified Decidability / Undecidability Dichotomy

The monograph (`UMT2_DECIDABILITY_MONOGRAPH.md`, `438,312` bytes; offline reader `UMT2_DECIDABILITY_MONOGRAPH.html`, `973,658` bytes) establishes the complete frontier for the minimum asymptotic whole-string delayed-query memory rate $R_J(T, D)$ over finite rational risk matrices $(T, D)$:

### 2.1 General Classification & Oracle Strength (`§§1–7, §§13–18, §20`)
- **Exact Arithmetical Hierarchy at Fixed Positive Rational $0 < D < 1$ and $r > 0$ (`§7.1`):**
  - $R_J < r$ is $\Sigma^0_1$-complete; $R_J \ge r$ is $\Pi^0_1$-complete.
  - $R_J \le r$ and $R_J = r$ are $\Pi^0_2$-complete; $R_J > r$ and $R_J \ne r$ are $\Sigma^0_2$-complete.
- **Approximation & Promise Boundaries (`§7.2`, `§18.6–18.8`):**
  - Uniform constant-error approximation on growing alphabets has exact halting-oracle degree $0'$.
  - Promised constant-gap separation with **input** threshold is undecidable; fixed cut with fixed shape and supplied shrinking margin is undecidable (`§18.8`, conditional on `S`).
  - Conversely, at bounded input alphabet size and fixed interior budget, each fixed positive accuracy admits a **nonuniform** finite-net algorithm (`§18.6`, without `S`).
- **Fixed Dimensions (`§17–§18`) & Individual Degrees (`§§13–16`):**
  - Suitable fixed dimensions under unbounded rational precision already realize all six exact cut classifications, strict-advantage detection, and c.e. degrees (using `S_1` / counter compiler `§17.4` without `S` for strict $\Sigma^0_1$ cuts, and `S` / `S_2` for second-level exact equality cuts and individual degree realization).
- **Attainment & Rate Recognition (`§20`, `§20.8`):**
  - Testing whether some finite aligned information block attains $R_J$ (`R_J = R_b/b`) is $\Sigma^0_2$-complete with no computable upper bound on the least attaining block (`§20.3`, `§20.6`, independent of `S`).
  - Recognizing whether $R_J$ is computable, rational, or algebraic yields three $\Sigma^0_3$-complete problems (`§20.7`, conditional on `S`).
  - **Scaled Guard Critical Scale (`§20.8`, `§21.3`):** Adding one scaled guard question $g_s = \max(g, s\widehat{g})$ preserves all one-letter data and strict gaps through explicit thresholds ($s=1/2 < s_L = \frac{67H-252}{105H-810} < a$ on the `§11.5` witness at $H=10^{16}$, raw $d=991/100$, normalized $D=991/(100H)$). Computing $a$ has degree $0'$ and a sharp uniform absolute-error threshold of $1/2$ (`§21.3`, via `§18.7` without `S`).

### 2.2 Positive Decidable Subclasses & Sharp Small Witnesses (`§§8–12, §19`)
- **LP, Finite Cuts & Graph Formulas (`§§8–9`):** $r=0$, $D=0$, $D=1$, and per-position guarantees reduce to finite LPs / fractional covers. Causal (`R_C`), positional (`R_L`), and one-letter (`R_1`) rates coincide (`R_C = R_L = R_1`), and fixed aligned block comparisons $R_b/b \bowtie r$ reduce to finite LP bases and univariate polynomial signs. Two-action one-price conflict graphs satisfy the exact fractional coloring rate formula for every budget (`§9.1`).
- **Smallest Non-Additivity Witnesses (`§11`, `§19.4–19.6`):** Two actions are always additive for binary losses (`§19.4`), while three actions permit strict separation (e.g., transitive $100\times 30\times 3$ at $D=1/3$, `§19.5`, not claiming three-action undecidability). On two actions with **two** positive prices $\{1/2, 1\}$, `§19.6` constructs a $50\times 18\times 2$ witness (`two_prices_50.json`, distinguishing `92` polytope split vertices from `197` integral grid candidates) preserving $R_1$ and strict separation $R_J \le R_2/2 < R_C$ across $17/1000 \le D < 28/75$, while its one-price control is additive ($R_J=R_C=\tfrac13\log 24$).
- **Exact Binary Transfer & Sparse Metric Bandwidth (`§12`, `§19`):** Exact block-by-block transfer (`§19`) carries the full hierarchy to binary loss tables; cyclic sparse metric tables on $2^t$ with prices $1/2 \pm \eta(t)$ at $D=1/4$ admit a uniform finite-error estimate iff $\sup_t t\eta(t) < \infty$ (`§12`).

### 2.3 Reconstruction Metrics & Fixed- vs. Input-Cutpoint Separation Below $L$ (`§21`)
- **One Price vs. Two Prices (`§21.1–§21.4`, `Theorem Metr`):** When all wrong answers incur cost from $\{L, H\}$ ($0 < L < D < H \le 2L$) on symmetric zero-diagonal metrics, one price gives Hamming loss (always decidable and additive), whereas two fixed prices reproduce the full complexity, approximation, degree, and recognition hierarchy (`§21.1`). Prescribed prices $D \pm \eta(t)/2$ on alphabet $2^t$ satisfy the exact bandwidth threshold $\sup_t t\eta(t) < \infty$ (`§21.2`), and fixed-dimension $[L,H]$-metrics embed `§§18, 20` (`§21.3`).
- **Fixed- vs. Input-Cutpoint Separation Below $L$ (`§21.5`, New Closure Theorem):** For fixed rational $0 < D < L < H < 2L$ on $\mathcal{M}_{L,H}^{\mathrm{metr}}$:
  1. **Fixed cutpoint $r > 0$:** Every comparison $R_J(T,D) \bowtie r$ ($\bowtie \in \{<,\ge,\le,=,\ne,>\}$) is **decidable** (nonuniformly, unconditional on `S`) via the one-price lower bound $R_J \ge (1 - D/L)\log |X| - 1$ (`§21.1`), which simultaneously forces any optimizing slope $s^* \to \infty$ and defeats uniform tag cloning ($2^{-s^*(H-L)} \to 0$).
  2. **Input cutpoint $(T, r) \in \mathcal{M}_{L,H}^{\mathrm{metr}} \times \mathbb{Q}_{>0}$ (conditional on `S` via `§7.5`):** Using `§7.5` (Theorem F at $d_0=1/10$ with constant gap $\lambda > 0$), `§19.1`'s sharp balanced fiber size `(19.2a)`, and an asymmetric two-scale metric $X^+ = (X_{\mathrm{bin}}\times[K]\times[M_1]) \sqcup (A_{\mathrm{bin}}\times[K])$ verified by a 1-letter Gibbs + entropy subadditivity converse (`(21.5)`–`(21.9)`), **$R_J < r$ is $\Sigma^0_1$-complete**, **$R_J \ge r$ is $\Pi^0_1$-complete**, and **constant-error $e>0$ approximation has exact halting-oracle degree $0'$**.
  3. **Boundaries:** At $D=0$, even input-cutpoint $(T, r)$ is uniformly decidable ($R_J(T,0) = \log |X|$); allowing off-diagonal zeros (`{0,L,H}` non-metrics) makes even fixed-$r$ comparisons hard via scaled `§19`.

---

## 3. v2 Source Dependency Atlas Closure (`stages/M0_dependency_graph.{md,json}`)

All findings from `dag_review_tmp.md` were reconciled and promoted into `repro/source_graph.py` and `repro/check_dependency_graph.py`:
- **Coverage:** `222` proof units (`41` U, `32` E, `87` M, `58` J + `4` front matters), `4,138` nonblank physical lines (every line SHA-256 verified), `123` printed statement/proof anchors, **`729` DAG nodes, `1,601` directed edges, `27` named slices, `21` side-application sinks, and `1,090` citation expressions expanding to `1,729` targets**.
- **Repaired critical edges & isolation invariants:** `M11 -> M39 -> M37 -> M04` (acyclic), `!M68 -> M69`, `E07 -> E04`, `U30 -> U18.q` (S-free), `U41 -> U20.limit` (S-free), `PROOFS["U36"]="37"`, `+U:327`, `+M:1958`, `+E:582`, `+E:768`, `J11.pair`, `GREEDY`, `J39.bound`, `!J43`, `ADUAL`, strict exclusion of `S`/`QE` from all `J`/`!J` units, and strict exclusion of `CHEN`/`DGK`/`ZUCK` from `U18, U29, E28, M49, M81, M82, J50`.

---

## 4. Two-Pass Independent Audit & Remediation Record

Two independent cold-start Gate 2 auditors (`stages/M4_audit_pass1.md` and `stages/M4_audit_pass2.md`) reviewed the complete 21-chapter release candidate without reading each other's passes:
- **Defects caught and fixed prior to sealing:**
  1. **S-dependency attribution (`§21.5`):** Initial `stages/M5_title.md:53` and `stages/M5_repro.md:12` erroneously claimed `§21.5`'s input-cutpoint lower bounds did not require `S`. Fixed across `M3_99_metric.md:126,140`, `M5_title.md:53`, and `M5_repro.md:12` to attribute `§21.5` part 2 to `S` via `§7.5` while keeping fixed-$r$ / $D=0$ and `§20.8`/`§21.3` (`§18.7`) unconditional.
  2. **Step-2 gap & sharp fiber sizing (`M3_99_metric.md:140,146,169`):** Replaced `NO (v=0)` with `NO (v <= 1-\lambda)`, explicitly fixed $(s_0, h)$ large before choosing $t$, and selected `§19.1`'s sharp `(19.2a)` fiber size ($K_{19}^{(t)} \le t K_{19}$) so $L_{\mathrm{scale}} = \Theta(t)$.
  3. **Step-5 ceiling-slack accounting (`M3_99_metric.md:196–201,207,216`):** Explicitly retained $\log N_{\mathrm{live}}$ against ceiling slacks $\log K - c_K L_{\mathrm{scale}} \ge 0$ and $\log M_1 - c_M L_{\mathrm{scale}} \ge 0$ with nonnegative net coefficients in Case A and Case B, reinforced by an explicit regression test in `repro/check_cutpoint_separation.py`.
- Both independent passes verified all `40/40` stages, exact `REVIEWED_SHA256: d5637ade466b844a16c22eac4cd0642687f57f3063330339b461c8757d9315ff`, and appended matching closing receipts (`digest(Pass1) != digest(Pass2)`).

---

## 5. Honest List of Proved, Re-Scoped, and Open / Excluded Claims

| Claim / Area | Status | Honest Qualification / Boundary |
|---|---|---|
| General `§7`, `§18`, `§19`, `§20` hierarchies & `§21.1–21.4` `Metr` | **Proved** (within stated hypotheses) | Conditional on `S` (`BCV II Thm 2.31`) where indicated; `S_1` (`§17.4`), `§18.7`, `§20.3`, `§20.6`, `§20.8`/`§21.3` critical-scale $0'$ threshold are unconditional on `S`. |
| `§21.5` Fixed- vs. Input-Cutpoint Separation ($0 < D < L < H < 2L$) | **Proved** | Fixed-$r$ & $D=0$ unconditional on `S`; input-$(T,r)$ $\Sigma^0_1$/$\Pi^0_1$ & $0'$ unapproximability **conditional on `S`** via `§7.5`. |
| Endpoint $H = 2L$ in `§21.5` | **Open / Explicitly Excluded** | Asymmetric two-scale factor $(1+1/d_0)$ forces $c_M < 0$ at $H=2L$; not claimed. |
| $\Pi^0_2$-completeness of $R_J \le r, = r$ below $L$ (`0 < D < L`) | **Open / Explicitly Excluded** | Mode 1 / Mode 2 slack ($\pm 5$ bits) does not yield exact rational equality on $v=1$; not claimed. |
| Fixed positive cut + fixed positive margin on unbounded shapes (`§7.2`, `§18.8`) | **Open / Not Settled** | Hardness proved for input threshold (`§7.2`) or shrinking margin (`§18.8`), not fixed cut + fixed margin simultaneously. |
| Three-action binary undecidability (`§19.4–19.5`) | **Not Claimed** | `§19.4–19.5` proves 3 actions are necessary and sufficient for **non-additivity**, not undecidability at 3 actions. |
| Machine-checked formalization (`Lean 4`) | **Deferred (`false`)** | `proof_assistant_formalized: false`; Python `check_*.py` suite verifies finite algebra, certificates, and witnesses rather than replacing infinite-blocklength quantifier proofs. |
| Upstream native wrappers (`check_bundle.py`) | **Failed unmodified (`false`)** | CRLF/POSIX `resource` issues on Windows (`native_wrappers_pass: false`); `15/15` mathematical outputs match byte-for-byte via `repro/platform_io.py` (`3,938,338` calls). |

---

## 6. Verification & Sealed Artifact Inventory

- **Verifier Command:** `python -IB -X utf8 repro/run_all_umt2.py`
- **Assertions & Negative Guard:** Mandatory (`python -O repro/run_all_umt2.py` exits non-zero).
- **Stage Count:** `40/40` stages (`check_release.py`, `build_umt2_monograph.py --check`, `build_umt2_html.py --check`, `check_dependency_graph.py`, `21` domain/promoted `check_*.py` scripts, `14` `check_referee_*.py` scripts, `check_sources.py`), `0` skipped.
- **Sealed Key Artifacts:**
  - `UMT2_DECIDABILITY_MONOGRAPH.md` (`438,312` B, `d198ad3806c9dbd57fbd6c008664f59ffe51e55e34a3dd1e2424ca94f42afdc4`)
  - `UMT2_DECIDABILITY_MONOGRAPH.html` (`973,658` B, `fbfcca6d88e48c1cd41f73bc1282bc9e90eb07fad5ef2b18849d3610aa2bf30b`)
  - `stages/M0_dependency_graph.json` (`1,105,989` B, `1e3e60fc8257075e61a249a889752776885580dbfe5a0dad455862aa21fe6423`)
  - `stages/M4_audit_pass1.md` (`488,896` B, `28fa12938a32de911ed491ed4bc0ecb5e4e0527bf4f622995177658238dc2fc4`)
  - `stages/M4_audit_pass2.md` (`572,217` B, `9e143360402908f7cc827aad9bf6f11ae35418ed95434af71570285db6764889`)
  - `UMT2_ACCEPTANCE_MATRIX.md`, `STATUS.json`, `REPLAY.json`, `README_UMT2.md`, `codex_final_report.md`, `FINAL_CLOSURE_REPORT.md`, and `UMT2_SHA256SUMS.txt`.

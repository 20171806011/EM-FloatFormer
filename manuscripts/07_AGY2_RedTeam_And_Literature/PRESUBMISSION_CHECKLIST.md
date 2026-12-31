# Executive Pre-Submission Checklist — EM-FloatFormer Grand Unified Monograph

**Checklist Version:** `AGY2-CHECKLIST-2026-12-29`  
**Audit Authority:** Mission AGY-2 Independent Red-Team & Literature Priority Audit  
**Companion Artifacts:**
- [`REDTEAM_AUDIT_REPORT.md`](./REDTEAM_AUDIT_REPORT.md)
- [`LITERATURE_PRIORITY_MATRIX.md`](./LITERATURE_PRIORITY_MATRIX.md)
- [`unified_references.bib`](./unified_references.bib)
- [`repro/check_bib_and_links.py`](./repro/check_bib_and_links.py)

Use this checklist as a **hard release gate** before submitting the Grand Unified Monograph to *Annals of Mathematics*, *IEEE Transactions on Information Theory*, *FOCS*, *STOC*, or archiving as a flagship Zenodo/arXiv monograph. A single **BLOCKER** unchecked is a mandatory NO-GO.

---

## Gate 1: Notation, Units & Quantifier Hygiene (`BLOCKER`)

- [ ] **1.1 Single Canonical Logarithm Base:** All analytic theorems, KL divergences, mutual informations, and LLR bounds use **nats ($\ln$)** uniformly; any discrete state/register width in **bits ($\log_2$)** carries an explicit conversion factor $\lceil\cdot/\ln 2\rceil$ (reconciling `R304L_84_blind_review.md` $\log_2$ vs. `R304_L2_FINAL_CLOSURE.md` $\ln$, and `Theory A` bits vs. `Theory B` nats).
- [ ] **1.2 Collision-Resolved Symbols:** All 15 overloaded base letters ($b, p, q, \varepsilon, \tau, \eta, k, n, \Lambda, \Delta, H_0, \mathcal{U}, L, R, G$) strictly follow the disambiguated glossary (`b_bits` vs. `b_L2` vs. `b_lin` vs. `b_tgt`, etc.).
- [ ] **1.3 Mandatory Quantifier Header Above Every Theorem:** Every main theorem explicitly declares:
  1. Risk aggregator (`worst-case` $\sup_{x,q}$ vs. `average-case` $\mathbb{E}$ vs. `mixed`: worst-path depth + average error);
  2. Randomness regime (`deterministic` vs. `private decoder` vs. `private both` vs. `public shared tape`);
  3. Exact limit order (e.g., fix $(k,\varepsilon)$ $\to \liminf_{n\to\infty}$ $\to \varepsilon\downarrow 0$, with finite-$n$ non-emptiness $\varepsilon > g_n^{\min}$);
  4. Domain quantifier (e.g., `R304-L2` `T2.2b` explicitly restricted to per-column multiplicity $\le C_0 k$ on **all $x\in\{0,1\}^n$**, never merely true-support words).
- [ ] **1.4 Non-Commuting Limit Guardrails:** Explicitly state both $\lim_{\varepsilon\downarrow 0}\lim_{k\to\infty} L_k(\varepsilon)=0 \ne \delta_* = \lim_{k\to\infty}\lim_{\varepsilon\downarrow 0} L_k(\varepsilon)$ (`R304-L2`) and non-commutation of $\alpha\uparrow 1$ vs. $H_*\to\infty$ (`Theory B` `Brief BI`), plus the explicit quantization schedule $\Delta(\varepsilon)$ for continuous $U(1)$ lifting (`UMT-3`).

---

## Gate 2: Quarantine of Unverified, Interrupted & Errata-Bearing Drafts (`BLOCKER`)

- [ ] **2.1 Zero Dependency on `EMFA_U/E/M` in Mainline Proofs:** `EMFA_U/E/M` undecidability is decoupled from Pillars 1–4 main theorems, framed strictly as a **Conditional Reduction Theorem** assuming `[@bowen2024aldous1]` / `[@bowen2025aldous2]`, and admitted only after `UMT-2` completes independent line-by-line audit + executable gadget-compiler checks.
- [ ] **2.2 Quarantine of Known Dec 27–28 Errata & Interrupted Files:** Confirm ZERO main-text lemmas depend on:
  - `theory/T07-R005` ($n=3$ equality gap at $S=192$ in `NC-4(c)`) or interrupted `T07-R006`;
  - Uncorrected `readout/C04` burst counterexample table (caught by `readout/R02`);
  - Interrupted retention drafts `astra/A07, A08, A10, A11`;
  - Unaudited Dec 28 addenda `astra/A12` and `theory/T04-R002`.
- [ ] **2.3 Zero Placeholders Remaining:** Eliminate line 147 `[PROVISIONAL_PLACEHOLDER]` and §7 placeholder in `EMFF_Unified_Prep/M01_UPGRADED_THEOREMS.md` via verified deterministic `s17` `N=2^24` replay (`repro/verify_m01_upgrades.py`).
- [ ] **2.4 Explicit $b_2$ vs. $b_{\mathrm{small}}$ Separation:** Confirm no theorem substitutes fixed-support second-order slope $b_2(\alpha)$ for the true small-information slope $b_{\mathrm{small}}(\alpha)$ on non-uniform priors ($p_* < 1/2$, `Theory B` Thm 338).

---

## Gate 3: Mathematical Tightness & Open-Frontier Honesty (`BLOCKER`)

- [ ] **3.1 Genuine Irreducible Cross-Pillar Centerpiece:** Main monograph theorem non-trivially couples $G$-equivariant quotient compression, active read depth, stopping/correlation slack, and safe editing cone radius (passing the Kill Shot 1 irreducibility check), rather than merely concatenating four pillar surveys.
- [ ] **3.2 Log-Loss $\leftrightarrow$ Decision-Risk Bridge Verified:** Any coupling between `Theory B` (`nats`) and `Theory A` / `R304-L2` (`0-1` / refusal risk) uses explicit variational transfer bounds + geometric margin hypotheses (never tacitly equating MI gain with classification accuracy, respecting `B73` and `M01` §9.3 counterexamples), and uses **one-sided** row-ratio caps whenever zero-probability observations exist.
- [ ] **3.3 Conic & Vector-PEP Claim Narrowing (`M01` Upgrades):**
  - Upgrade 1 reports exact certified sandwich $[v_{*,\mathrm{low}}, v_{*,\mathrm{up}}]$ + the 4 zero-gap sufficient conditions (explicitly acknowledging the interior cone-kink strict gap);
  - Upgrade 2 restricts exact global $C^{1,1}$ witness tightness (Thm 2B) to scalar outputs ($m=1$) and labels multi-output ($m\ge 2$) direction-wise PEP strictly as a **valid outer envelope**;
  - Upgrade 3 reports locked-split ($t_{\mathrm{eff}}=17$) and uniform-over-simplex SOCP bounds separately without conflating covering-net union-bound penalties.
- [ ] **3.4 Dedicated Open Problems Section:** Explicitly tabulate all unclosed frontiers without overstatement:
  - `R304-L2`: `T1.2b` ($[.00005784, 1]$), `T2.1b/T2.2c` (unrestricted midband), `T3.2b` ($R_n$ limit vs. oscillation);
  - `Theory B-1780`: `TB-OPEN-1..7` ($R_{\mathrm{greedy}}=R_c$ for $m\ge 4, k\ge 4$; $5\le k\le 45$ equality boundary; $k\ge 3$ critical exponent);
  - `Bridge`: `CONJ-DUAL-1..4`.

---

## Gate 4: Epistemic Honesty, DPI Discipline & Monograph Scope (`HIGH`)

- [ ] **4.1 Four-Tier Provenance Badges on Every Result:** Every theorem, table, and numerical claim is explicitly badged `[LEAN4_VERIFIED]`, `[WRITTEN_PROOF_PLUS_FINITE_CERT]`, `[SYNTHETIC_CHANNEL_BENCHMARK]`, or `[REAL_SDR_EMPIRICAL_CONTRAST]`.
- [ ] **4.2 Protocol Inclusion / DPI Honesty (`R02-CLOSE`):** Explicitly acknowledge that deterministic $G$-invariant / cohomological summaries add zero mutual information beyond raw inputs ($I(Y;S\mid X)=0$); attribute gains strictly to identifiability obstructions, sample-complexity reduction, restricted streaming state/compute classes, and bit-exact pure-text isolation (`byte_equal=true`).
- [ ] **4.3 Terminology Hygiene:** Never describe finite Python verification scripts as "proofs of asymptotic theorems," never describe same-author dual-algorithm checks (`A72`, `B73`) as "external blind peer review," and never present synthetic 8 dB QPSK simulations (`M01`) or summary-count recalculations (`CTTC`) as live RF hardware validation.
- [ ] **4.4 `G01–G08` Anti-Bloat Integration Discipline:**
  - Integrate **only `G05` & `G07`** as core monograph lemmas;
  - Condense **`G01`, `G03`, `G08`** into short, targeted technical appendices;
  - Keep **`G02`, `G04`, `G06`** outside the monograph as cited standalone auxiliary notes.

---

## Gate 5: Authoritative Bibliography & Reproducibility Verification (`BLOCKER`)

- [ ] **5.1 Zero-Hallucination Bibliography Locked:** All classical references use the web-verified entries in [`unified_references.bib`](./unified_references.bib) (including the corrected separation of `[@mazumdar2014update]`/`[@mazumdar2015local]`, `[@chandran2014luldc]`, and `[@woodruff2007ldc]`, and exact DOIs such as `10.1109/JSAC.2014.140517` and Wald 1945 Vol. 16 No. 2).
- [ ] **5.2 Six-Pillar Priority Matrix Embedded:** Section 1.4 / Related Work embeds all six 3-column priority tables from [`LITERATURE_PRIORITY_MATRIX.md`](./LITERATURE_PRIORITY_MATRIX.md).
- [ ] **5.3 Automated Verification Scripts 100% PASS (Assertions Enabled, No `-O`):**
  - `python -B repro/check_bib_and_links.py` $\to$ **PASS** (0 malformed BibTeX, 0 duplicate keys, 0 orphan/dangling citations, 0 broken links);
  - All Lean 4.36.0 root kernels (`universal_math_toolkit` 24 theorems + `UnifiedCore.lean`) pass `#print axioms` audit (`{propext, Classical.choice, Quot.sound}`, zero `sorry`/`admit`/`native_decide`);
  - All pillar rational/interval Python verifiers (`EMFA_verify.py`, `Theory B` core 7 checkers, `R304-L2` closure suite, `M01` `audit.py`/`exact_cost.py`/`phase_certificate.py`, `UMT-1/2/3`, `AGY-1`) exit `0` cleanly on clean replay.

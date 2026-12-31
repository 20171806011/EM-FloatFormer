# EM-FloatFormer Theory B-1780 Complete Digest (`THEORY_B_1780_DIGEST.md`)

> **Source Package**: `<workspace>/EMFF_Unified_Prep\theory_b_1780\EM-FloatFormer-B-Checkpoint-1780\`
> **Deliverable Scope**: Milestone `P0-1` (`SPEC.md` §0, §1.2, §3.1). Pure finite-target, discrete-alphabet mathematical proofs & rational/integer-interval certificates in natural logarithms (`nat`). **No external peer review claimed; finite witness checks verify specified finite identities/enclosures only and do NOT substitute for reading universal asymptotic proofs.**
> **Canonical Notation**: Uses disambiguated symbols per `SPEC.md` §1.2 (`p_prior`, `q_min`, `n_col`, `k_read`, `L_rat`, `B_log = ln L_rat`, `Q_ref`, `O_opt`, `G_greedy`, `R_greedy`, `R_c`, `b_lin(alpha)`, `b_small(alpha)`, `b_2(alpha)`, `E_alpha(delta)`).

---

## 1. Live Package Integrity & Executable Verification Receipts

All integrity and certificate scripts below were executed directly on Windows CPU (`Python 3.12.7`, standard library only, assertions enabled — **never** `-O` or `-OO`) inside `theory_b_1780/EM-FloatFormer-B-Checkpoint-1780/`.

| Check Command (`python -B ...`) | Exit Code | Exact Verified Output Summary | Coverage / Scope |
|---|---:|---|---|
| `verify_package.py` | `0` | `PASS 62 SHA-256 digests` | Verifies all 62 tracked files in `SHA256SUMS` (total 63 files in dir incl. `SHA256SUMS` itself). |
| `finite_witnesses.py --check` | `0` | `PASS 36 exact witness blocks` | Byte-for-byte replay against `frontier-witnesses.json` across 36 witness keys (`scale_checks`, `sec08`..`sec894_small_branch`) using exact `Fraction`, integer powers, rational linear combinations of prime logs, and outward rounding. |
| `order4.py --check` | `0` | `PASS 125 rational dual certificates` | Sec 905 (`k_read=4, n_col=5` order-switching): 125 parameter boxes, `max depth 16`, `max number of weights 219`, `sum weights 20251`, `max residual 42457` (per $10^{12}$), min lower/box `(310166258699, 23, 181, 15, ...)`, cert sha256 `3249ad92089db6c22409981f41e1fc09eafcd426ab0797773e8a5a07b38102ec`. |
| `first0.py --check` | `0` | `PASS sec912: gains, shared variance, 9/32 and 19/64` & `PASS 20 rational first-root proofs` | Sec 912 & 915: mode 0 (`4` intervals, max err `171`, weights `1020`, max nb `3`); mode 1 (`16` intervals, max err `255`, weights `16202`, max nb `24`); cert sha256 `cb023badff595ad9c283ffc6305690352005415b9fa8b073ece492bf41c6d5a3`. |
| `bridge_check.py` | `0` | `PASS interior coefficient and affine corrections` | Sec 1621: `Q * 10**10` floor `9537442217`, `psi * 10**10` floor `4784077580`, `D * 10**10` floor `564937055`, `16 uniform bound 14/2255`, `100 uniform bound 4300/158812401`. |
| `quad_check.py` | `0` | `PASS 32 four-column checks, 256 triple endpoints`; `PASS 256 tail atoms. maxima 44/5 44/5`; `PASS budgets 115 and 130, exact inequalities` | Sec 1762–1772 (`k_read = 115` bounded-score & `k_read = 130` fixed-table exact realization in $\mathbb{Q}$ and $\mathbb{Q}(\sqrt{2})$). |
| `forty_check.py` | `0` | `PASS 512 weighted endpoints, k=46` | Sec 1773–1780: verifies all 512 affine endpoints for Theorem 370 (`k_read = 46` ordinary second-order equality threshold). |

### Full Offline Script Inventory (38 Verification/Compute Scripts Listed in `README-zh.md`)
- **Primary Core Checkers (7 verified live above)**: `verify_package.py`, `finite_witnesses.py --check`, `order4.py --check`, `first0.py --check`, `bridge_check.py`, `quad_check.py`, `forty_check.py`.
- **Additional `--check` Finite Certificate Scripts (12)**: `binary_moments.py --check` (§919–926), `information4.py --check` (§932–935), `separate4.py --check` (§936–947), `prior_pareto.py --check` (§948–971), `prior_complete.py --check` (§997–999), `translation_cycle.py --check` (§1013–1021), `projection_graph.py --check` (§1044, §1049), `retention.py --check` (§1051–1073), `ridge_limits.py --check` (§1112), `orbit_check.py --check` (§1136, §1157–1158), `band_check.py --check` (§1199).
- **Additional Argument-Free Checkers & Scale Calculators (19)**: `tau3_proof.py` (§1223, §1238), `tau3_limit.py` (§1255), `extension_check.py` (§1294), `trigger_check.py` (§1323–1324), `conormal_check.py` (§1388), `shared_check.py` (§1425, §1444), `escape_check.py` (§1500, §1509), `cube_check.py` (§1519–1530), `ballot_check.py` (§1531–1533), `two_check.py` (§1541–1554), `parity_check.py` (§1566), `relative_check.py` (§1592), `critical_shape.py` (§1599), `sharp_curve.py` (§1668), `transition_check.py` (§1690), `five_check.py` (§1708), `four_check.py` (§1734), `three_check.py` (§1742), `prior_scale.py`, `joint_curve.py`.
- **Supporting Archive / Packaging / Build Files**: `dual_order.py`, `compile.py`, `pdfcheck.py`, `package.py`, `meter.py`, `front.typ`, `body.typ` (§01–§1276), `supplement.typ` (§1277–§1780), `guide1780.typ`, `layout.typ`, `EM-FloatFormer-B-Brief.typ`/`.pdf`, `EM-FloatFormer-B-Frontier.typ`/`.pdf`, `frontier-witnesses.json`, `first0-cert.json.gz`, `order4-cert.json.gz`, `inputs_sha256.json`, `run_receipt.json`, `resource.jsonl`, `start.json`, `recovery.json`, `typeset_checks.json`.

---

## 2. Core Mathematical Setup & Axioms (`§01`, `Brief A–E`)

### 2.1 Model Primitives
1. **Target & Prior**: Finite discrete target $T \in [m]$ ($m \ge 2$) with sorted strictly positive prior $p_{\mathrm{prior}} = (p_1, \dots, p_m)$, $0 < q_{\min} = p_1 \le p_2 \le \dots \le p_m$, $\sum_{t=1}^m p_t = 1$, target Shannon entropy $H = H(p_{\mathrm{prior}})$ (in `nat`).
2. **Candidate Columns & Adaptive Budget**: $n_{\mathrm{col}}$ observable discrete columns $Z = (Z_1, \dots, Z_{n_{\mathrm{col}}})$, per-column alphabet size at most $d \ge 2$ (allowing $d = \infty$ / countable / general likelihood measures when explicitly stated), adaptive query tree depth budget $1 \le k_{\mathrm{read}} \le n_{\mathrm{col}}$. Each column may be queried **at most once** along any path.
3. **Channel Rows & Conditional Total Correlation**:
   - Single-column conditional row: $W_i^t(z_i) := P(Z_i = z_i \mid T = t)$.
   - Product reference law: $Q_{\mathrm{ref}}(t, z) := p_t \prod_{i=1}^{n_{\mathrm{col}}} W_i^t(z_i)$.
   - Post-target conditional total correlation slack:
     $$\delta_0 := D_{\mathrm{KL}}(P_{T,Z} \,\|\, Q_{\mathrm{ref}}) \le \delta < \infty.$$
     In particular, $\delta_0 = 0 \iff$ columns $Z_1, \dots, Z_{n_{\mathrm{col}}}$ are conditionally independent given $T$.
4. **Row-Ratio Constraints**:
   - **Two-sided cap** ($1 \le L_{\mathrm{rat}} < \infty$, $B_{\mathrm{log}} := \ln L_{\mathrm{rat}}$): $W_i^t(z_i) \le L_{\mathrm{rat}} W_i^u(z_i)$ for all $i, t, u, z_i$.
   - **One-sided cap**: $W_i^t(z_i) \le e^{B_{\mathrm{log}}} \sum_{u=1}^m p_u W_i^u(z_i)$ (zero row entries allowed).
5. **Sequential Information Values & Tie-Breaking Convention**:
   - At history $h$ with unread columns $U$, single-column conditional mutual information $\Delta_i(h) := I(T; Z_i \mid h)$, greedy step value $M(h) := \max_{i \in U} \Delta_i(h)$.
   - Under zero query cost, greedy reads all $k_{\mathrm{read}}$ steps (even when $\Delta_i(h) = 0$) and chooses **adversarial legal ties** unless strict-separation perturbations are explicitly stated.
   - Optimal adaptive tree gain: $O_{\mathrm{opt}} := \sup_{\mathcal{T}_{\mathrm{adapt}}, \mathrm{depth} \le k_{\mathrm{read}}} I(T; Y_{\mathcal{T}_{\mathrm{adapt}}})$; greedy gain: $G_{\mathrm{greedy}} := G_{k_{\mathrm{read}}}$. When $k_{\mathrm{read}} = 1$ or $k_{\mathrm{read}} = n_{\mathrm{col}}$, $G_{\mathrm{greedy}} = O_{\mathrm{opt}}$ identically.

### 2.2 Three Distinct Extremal Functionals (Do Not Swap Quantifiers!)
For a specified model family $\mathcal{P}$:
1. **Independent Worst-Case Multiplier**:
   $$R_{\mathrm{greedy}} := \inf_{\delta_0 = 0,\, O_{\mathrm{opt}} > 0} \frac{G_{\mathrm{greedy}}}{O_{\mathrm{opt}}} \quad (\text{discrete tables}), \qquad R_c \quad (\text{general likelihood measures on } \mathcal{X}).$$
2. **Linear Total-Correlation Error Coefficient**:
   $$b_{\mathrm{lin}}(\alpha) := \sup_{\delta_0 > 0} \frac{(\alpha O_{\mathrm{opt}} - G_{\mathrm{greedy}})_+}{\delta_0}, \qquad \text{requiring } G_{\mathrm{greedy}} \ge \alpha O_{\mathrm{opt}} \text{ whenever } \delta_0 = 0.$$
3. **Budgeted Absolute Error Curve**:
   $$E_\alpha(\delta) := \sup_{\delta_0 \le \delta} (\alpha O_{\mathrm{opt}} - G_{\mathrm{greedy}})_+.$$
4. **Small-Information Regimes** ($A := \delta_0 + \sum_{i=1}^{n_{\mathrm{col}}} I(T; Z_i) \to 0$):
   - $b_2(\alpha)$: **Ordinary second-order coefficient** evaluated by differentiating around a fixed strictly positive uninformative product table.
   - $b_{\mathrm{small}}(\alpha)$: **True small-information linear coefficient** allowing arbitrarily small rare atoms; strictly separates from $b_2(\alpha)$ whenever $p_{\mathrm{prior}}$ is non-uniform (`§55`, `§105–108`, `§1567–1570`, `Brief AU`).

### 2.3 Costed Stopping Bellman Recursion (`Brief E`, `§08`, `§97–104`, `§160–162`)
Given posterior $q$, unread set $U$, remaining budget $r$, and column costs $c_i \ge 0$:
$$v(h, r) = \max\Big\{0,\, \max_{i \in U}\big(\Delta_i(h) - c_i + \mathbb{E}[v(h+i, r-1) \mid h]\big)\Big\}, \qquad v(h, 0) = 0.$$
Given initial and updated row marginals plus root slack $\delta$ and history probability $v$, the compatible residual total correlation is:
$$\delta_h = \frac{\delta - C_0(v)}{v}$$
(`§101`, `§178` warn against substituting root $\delta$ directly for $\delta_h$ on rare histories).

---

## 3. Complete Catalog of Brief Blocks (`EM-FloatFormer-B-Brief.typ`, 56 Blocks: `A–Z`, `AA–AZ`, `BA–BD`)

### 3.1 Executive Summary & Governance Blocks (`A–H`, 8 Blocks)
| Block | Category | Core Subject & Key Formulas |
|---|---|---|
| `A` | 结论速读 | Three distinct functionals ($R_{\mathrm{greedy}}, b_{\mathrm{lin}}(\alpha), E_\alpha(\delta)$); exact fixed-prior interval $E_\alpha(\delta) = \alpha \min(\delta, H)$ ($0 \le \alpha \le k_{\mathrm{read}}/n_{\mathrm{col}}$); exact fixed-entropy curve $\inf G_{\mathrm{greedy}} = \frac{k_{\mathrm{read}}}{n_{\mathrm{col}}}(o-\delta)_+$. |
| `B` | 结论速读 | Fixed non-uniform prior scale $D_*$ ($B_{\mathrm{log}} < 64$) and $D_1$ ($B_{\mathrm{log}} \ge 64$, finite $d$): $c/D \le R_{\mathrm{greedy}} \le C/D$ and $G_{\mathrm{greedy}} \ge c O_{\mathrm{opt}}/D - C(1+B_{\mathrm{log}})\delta_0$ (two-sided & one-sided row caps). |
| `C` | 结论速读 | Sharp linear-error threshold: finite $b_{\mathrm{lin}}(\alpha)$ exists iff $0 \le \alpha < R_c$; at $\alpha = R_c$, $E_{R_c}(\delta) \ge c\sqrt{\delta}$ and $b_{\mathrm{lin}}(\alpha) \ge c'/(R_c - \alpha)$. |
| `D` | 结论速读 | Three TC error layers: computable $(O_{\mathrm{opt}}, G_{\mathrm{greedy}})$ closure grid (`§27–35`), small-info $b_2$ vs $b_{\mathrm{small}}$ (`§45–56`), and global variable-dimension $X$-tradeoff (`§125–148`, `§948–1000`). |
| `E` | 结论速读 | Single-history costed stopping criteria: Bellman recursion, $U_0 - \min c_i$ cap, $l$-uninformative exact supremum $[u(1 - \sum_{j=2}^{l+1} c_j / H)_+ - c_1]_+$, and history compatibility $\delta_h = (\delta - C_0(v))/v$. |
| `F` | 结论速读 | High row-ratio exact leading slope $b_{\mathrm{small}}(\alpha) = c H_* + O(1)$ via unique root $\alpha + (n_{\mathrm{col}}-1)c\ln(1-a+a e^{\alpha/c}) = k_{\mathrm{read}}$ ($H_* = \min(B_{\mathrm{log}}, \ln(1/p_*))$), plus joint $\alpha \to k_{\mathrm{read}}/n_{\mathrm{col}}$ limit and 3-point separation (`§211–213`, $j \ge 10^{10}$). |
| `G` | 验收清单 | 10-row acceptance checklist mapping original questions to proved sections, 36 `finite_witnesses` groups, 145 dual certs (`§905`, `§915`), and literature/scope statements. |
| `H` | 待证边界 | Strict open frontier declaration: $\delta_0=0$ discretization beyond $m=3,k_{\mathrm{read}}=4$; $n_{\mathrm{col}}=k_{\mathrm{read}}+1$ gap for $5 \le k_{\mathrm{read}} \le 45$; $k_{\mathrm{read}} \ge 3$ critical-point upper power; pointwise $E_\alpha(\delta)$ closed form. |

### 3.2 Continuation Digest Blocks (`I–Z`, `AA–AZ`, `BA–BD`, 48 Blocks)
| Block | Sections | Core Topic |
|---|---|---|
| `I` | §214–256 | Two-term $\alpha \uparrow 1$ expansion $b_{\mathrm{small}} = Y + K - J + o(1)$ ($J=0$ for $k_{\mathrm{read}}\ge 3, n_{\mathrm{col}}\ge k_{\mathrm{read}}+2$; $Q/(n_{\mathrm{col}}-1)$ for $k_{\mathrm{read}}=2$; $Q\Gamma_{k_{\mathrm{read}}}$ for $n_{\mathrm{col}}=k_{\mathrm{read}}+1, p_*<1/2$). |
| `J` | §257–278 | Right-limit above $\alpha_0 = k_{\mathrm{read}}/n_{\mathrm{col}}$: linear $O(e)$ for $k_{\mathrm{read}} \ge 3$ vs quadratic $O(e^2)$ for $k_{\mathrm{read}} = 2$. |
| `K` | §268–277 | Joint $H_* \to \infty, e = \alpha - \alpha_0 \to 0$ crossover regimes ($R \to 0$, $0 < R < \infty$, $R \to \infty$ for 2-read). |
| `L` | §279–300 | Discretization with cyclic ties (`§279–295`) and balanced binary strict gap reduction $c(b^+ - b_2)^2 \le b^+ - b_{\mathrm{small}} \le b^+ - b_2$ (`§296–300`). |
| `M` | §301–330 | Global strict concavity of ordinary column function $F_b^p(w)$ (Theorem 90) and equal-weight optimality. |
| `N` | §331–341 | $O(1)$ constant term as $H_* \to \infty$ under varying priors/caps; 4-point equal-$p_*$ separation (`§340–341`: gap $\in (0.00268618, 0.00268619)$). |
| `O` | §342–360 | Strict $b^+ - b_{\mathrm{small}} > 0$ for $n_{\mathrm{col}}=k_{\mathrm{read}}+1$; exact 3-read 4-col constant $\mathcal{C}_3/(3K)$ & two-point witness (`§359–360`). |
| `P` | §372–407 | Uniform expansion across priors/caps/dimensions as $\alpha \uparrow 1$; failure criterion $(1-\alpha)H_* \not\to 0$ (`§395–397`). |
| `Q` | §398–404, 743–781 | All-multiplier worst gap $D_k = 2k^{-5/2} + O(k^{-3})$ for $n_{\mathrm{col}}=k_{\mathrm{read}}+1$, and 4-read obstruction (`§361–371`, `§391–394`, `§936`). |
| `R` | §408–440 | 2-read worst prior & non-concave special column switch (`§408–416`: two distinct optimal weights at $c_* \in (0.779674298, 0.779674299)$); 3-point supremum approximation (`§417–422`). |
| `S` | §446–460, 660–667 | Exact two-candidate reduction for any fixed prior in 2-read: subset odds $s(z) = L_{\mathrm{rat}} z/(1-z)$ nearest peak $s_F$; quadratic distance law $\propto \ell(p)^2$. |
| `T` | §461–470 | 3-candidate critical multiplier threshold $\alpha_c(3) \in (0.78384020040, 0.78384020042)$ separating $p_*$-only vs full-prior dependence. |
| `U` | §471–487 | Zero-dependence $R_{\mathrm{greedy}} = R_c$ and additive agreement for $m=3, k_{\mathrm{read}}=4$ (`(2,2,1)` multiplicity frontier). |
| `V` | §488–497 | Necessary subspace/rank condition for saturating $b_0$ when $n_{\mathrm{col}}=k_{\mathrm{read}}+1$; i.i.d. impossibility (Theorem 121). |
| `W` | §498–523 | Joint extremal constant decomposition into prior capacity $L_0(s_i)$ and index functional $\mathcal{G}(\mathbf{u})$; $k_{\mathrm{read}}+2$ target sufficiency. |
| `X` | §535–568, 660 | Unimodality in both subset mass $z$ and row-ratio $R$ (`Theorem 183` full 2-read solution for arbitrary finite positive priors). |
| `Y` | §524–534, 569–587 | Finite-support rigidity for second-order equality, tail variance escape (`§569–572`), and mixed perturbation/tie retention (`§582–587`). |
| `Z` | §588–606 | Affine-sheet information identity graph: $\le 1$ cycle per component guarantees joint approximation (`§589`); 3-sheet multi-cycle counterexample (`§600–605`, defect $1/4$). |
| `AA` | §698–783, 895–915 | Exact sub-leading term $(12\sqrt{2}-1)/16 \in (0.99816017177982, 0.99816017177983)$ in $Z_k = 2k^{-5/2} + \frac{12\sqrt{2}-1}{16}k^{-3} + o(k^{-3})$ (`Theorem 201`) + 4-read 5-col value $(16P_*-3)/12$. |
| `AB` | §916–947 | Exact $D_2 = \Gamma_2 = 1/2, D_3 = \Gamma_3 = 1/3$, $\Gamma_4 \le D_4 < 0.13899491511464$ (`Theorem 220`); 3-moment binary channel criteria (`Theorems 215–216`, $5/11$ cutoff). |
| `AC` | §948–971 | Fixed-prior paired $(R, Y)$ scaling criterion $A(R, Y) \le R \iff O_{\mathrm{opt}} \le C(R G_{\mathrm{greedy}} + Y \delta_0)$ (`Theorem 221`) for long budgets $k_{\mathrm{read}} \ge 128\ln R$. |
| `AD` | §972–1000 | Full-budget unified criterion stitching short budgets ($k_{\mathrm{read}} < 128\ln R$) and long budgets (`Theorem 224`, `Corollary 229`, `prior_complete.py`). |
| `AE` | §1001–1022 | Finite translation-orbit graph for 4-read non-atomic tie-breaking (`Theorems 230–236`); 4-target 4-read alternating cycle counterexample (`Theorem 235`). |
| `AF` | §1023–1050 | Weak approximation across arbitrarily many affine sheets (`Theorem 237`) vs bounded-measurable-integral graph dichotomy (`Theorems 238, 241`: $\sum \nu_i(X \setminus S_i) \ge 1$, minimax $1/2$). |
| `AG` | §1051–1073 | Exact retention region $(t_0, t_1)$ on 3-sheet weak approximation: $t_0 + t_1 \le 1, t_0 \le 2/3, t_1 \le 2/3$ (`Theorem 247`). |
| `AH` | §1074–1093 | Multi-column weak approximation & Ehrenpreis–Palamodov moment spaces $N_h = S_h$ (`Theorems 248, 250`). |
| `AI` | §1094–1113 | 6-vs-7 posterior lines dichotomy (`Theorems 253–254`): $\le 6$ lines always approximable; 7 lines fail on conics via transcendental rational derivation criterion (`§1098`). |
| `AJ` | §1114–1159 | Real finite greedy approximation under line measures (`Theorem 259`), dense affine parts (`§1156`), and continuous rotation groups at $k_{\mathrm{read}}=4$ (`Theorem 264`). |
| `AK` | §1160–1202 | 4-read greedy approximation across columns with heterogeneous-dimension densities (`Theorem 272`, `band_check.py`). |
| `AL` | §1203–1256 | 3-read 4-col projection energy $\tau_{k,d}$ & high-multiplier gap $b_2(\alpha;4,3) = b - 1/6 + o(1)$ (`Theorem 283`); free-last-pair constant $0.094214557611061006...$ (`Theorem 281`). |
| `AM` | §1257–1295 | Computability of $b_2(\alpha; 4, 3)$ to arbitrary precision (`Theorem 288`, start of `supplement.typ` at `§1277`) & fixed-last-pair limit `Theorem 285`. |
| `AN` | §1296–1325 | Computability of $b_{\mathrm{small}}(\alpha)$ (`Theorem 289`) & global $b(\alpha)$ for all $k_{\mathrm{read}}=3, n_{\mathrm{col}} \ge 4$ (`Corollary 290`, `trigger_check.py`). |
| `AO` | §1326–1368 | Arbitrary-budget prefix-preserving finitization & iterative peeling (`Theorems 292–300`). |
| `AP` | §1369–1412 | 4-read zero-dependence finitization on countable algebraic curves (`Theorems 301–302, Cor 303`) & 5-col two-event test (`§1407`). |
| `AQ` | §1413–1461 | Tree-action-preserving expansion (`Theorem 311`), global class coefficient (`Theorem 314`), and 4-read $\ge 5$-col computability classes (`shared_check.py`). |
| `AR` | §1462–1511 | History-dependent last-pair adaptation breaks $1/(k(k-1))$ floor (`Theorem 324`, `Cor 325`): $D_k < 1$ for $k_{\mathrm{read}} \ge 27$ and $\limsup \sqrt{k_{\mathrm{read}}} D_k \le 2(\sqrt{2}+\sqrt{3})$. |
| `AS` | §1512–1539 | Signed cross-terms improve worst gap from $O(k_{\mathrm{read}}^{-5/2})$ to $O(k_{\mathrm{read}}^{-3})$ (`Theorems 326–330`, ballot threshold `k_read >= 81`). |
| `AT` | §1540–1556 | Exact finite-table saturation of ordinary second-order bound $b_2(\alpha; k+1, k) = b_0$ for $k_{\mathrm{read}} \ge 4,400,000$ (`Theorem 332`, `Cor 333` for fair binary). |
| `AU` | §1557–1570 | Lowered saturation threshold `k_read >= 155` (`Theorem 337`) and strict separation $b_0 < b_{\mathrm{small}} < b^+$ for $p_* < 1/2$ (`Theorem 338`). |
| `AV` | §1571–1592 | Sharp relative excess gap $\sup (b^+ - b_{\mathrm{small}})/(b^+ - \alpha) = 2k_{\mathrm{read}}^{-5/2} + O(k_{\mathrm{read}}^{-3})$ (`Theorem 339`, `k_read >= 16`). |
| `AW` | §1593–1627 | Uniform all-multiplier expansion $\frac{b^+ - b_{\mathrm{small}}}{1 - \alpha/b^+} = 2Q_{p,L}(\theta)k_{\mathrm{read}}^{-5/2} + O_{p,L}(k_{\mathrm{read}}^{-3})$ (`Theorems 344–345`). |
| `AX` | §1622–1627 | Direct curve-parameter formula $b_{\mathrm{small}}(\alpha) = \frac{\alpha}{t}y_2 - 2(1-t)Q_{p,L}(t)k_{\mathrm{read}}^{-5/2} + O((1-t)k_{\mathrm{read}}^{-3})$ (`Theorem 347`). |
| `AY` | §1628–1661 | Joint varying $(p_{\mathrm{prior}}, L_{\mathrm{rat}}, \alpha)$ sandwich $(1-\epsilon_k)\min(W, 2Q) \le U \le (1+\epsilon_k)\min(152W, 2Q)$ (`Theorems 348, 351, Cor 352`). |
| `AZ` | §1642–1669 | Divergent-$H_*$ leading constant and sharp global lower bound $\inf Q = 1 - \mu(0) \in (0.2031878699, 0.2031878700)$ (`Theorem 353, Cor 354`). |
| `BA` | §1670–1698 | Joint leading term $U = \min(2Q, W) + o(1)$ and relative-equivalence iff $h = W\sqrt{k_{\mathrm{read}}} \to \infty$ (`Theorems 355–357`). |
| `BB` | §1699–1719 | Five-column $U \le (5 + O(1/k_{\mathrm{read}}))W$ upper bound (`Theorem 358`, $k_{\mathrm{read}} \ge 4485$) and early-root-read lower bound (`Theorem 359`). |
| `BC` | §1720–1761 | Three-unit-column $U \le (3 + O(1/k_{\mathrm{read}}))W$ upper bound (`Theorem 362`, $k_{\mathrm{read}} \ge 97$) and forced reading-order necessities (`Theorems 361, 365, 366, 368`). |
| `BD` | §1762–1780 | Lowered ordinary equality thresholds: `k_read >= 46` (`Theorem 370`), `k_read >= 115` bounded scores (`Theorem 369`), `k_read >= 130` single finite table (`§1768–1769`). |

---

## 4. Complete Section Index (`§01–§1780`, `guide1780.typ` Groups `BE–DB`)

`body.typ` contains `§01–§1276`; `supplement.typ` contains `§1277–§1780` (also merged into `EM-FloatFormer-B-Frontier.typ`). Zero sections missing across `1..1780`.

| Guide | Sections | Source File | Main Mathematical Problem & Key Script |
|---|---|---|---|
| `BE` | §01–213 | `body.typ` | Core axioms (`§01`), `k_read/n_col` universal bound (`§02–05`), fixed-prior/entropy (`§06–11`), fixed-prior scale $D_*$ (`§12–19`), $b_2$ & $b_{\mathrm{small}}$ (`§20–64`), high-$B_{\mathrm{log}}$ $D_1$ (`§72–89`), costed stopping (`§97–104`), $R_c$ breakdown (`§152–157`), array variation (`§165–179`), high-slope leading constants (`§198–213`). (`finite_witnesses.py`) |
| `BF` | §214–278 | `body.typ` | $\alpha \uparrow 1$ likelihood moments & $J$ deductions (`§216–256`), index variance game $\Gamma_k$ (`§233–254`), right-limit $\alpha \downarrow k/n$ (`§257–267`), joint crossover (`§268–277`). (`finite_witnesses.py`) |
| `BG` | §279–324 | `body.typ` | Cyclic tie perturbation & rational jets (`§279–295`), balanced binary reduction (`§296–300`), power-mean contact uniqueness & curvature (`§301–324`). (`finite_witnesses.py`) |
| `BH` | §325–360 | `body.typ` | Global strict concavity of ordinary column (`§325–330`, Thm 90), $O(1)$ constant terms (`§331–341`), 3-read 4-col joint realization (`§342–360`). (`finite_witnesses.py`) |
| `BI` | §361–407 | `body.typ` | 4-read 5-col projection obstruction (`§361–371`), uniform $\alpha \uparrow 1$ expansion & non-exchange counterexamples (`§372–397`), worst gap 2 (`§398–404`), all-parameter $\infty$ (`§405–407`). (`finite_witnesses.py`) |
| `BJ` | §408–470 | `body.typ` | 2-read special column switches (`§408–416`), free-prior supremum & $m$-atom reductions (`§417–445`), two-level theorem at large $H_*$ (`§446–460`), critical threshold $\alpha_c(3) \approx 0.7838402$ (`§461–470`). (`finite_witnesses.py`) |
| `BK` | §471–523 | `body.typ` | 3-target 4-read zero-dependence equality (`§471–487`), last-two-column rank & i.i.d. barrier (`§488–497`), multiplicative KL fix & prior capacity curve (`§498–523`). |
| `BL` | §524–572 | `body.typ` | Finite-support rigidity for second-order equality (`§524–534`), two-point moment domination & unimodality (`§535–568`), tail variance escape (`§569–572`). (`finite_witnesses.py`) |
| `BM` | §573–606 | `body.typ` | $O((m+N)^2 e)$ finite-point shift correction (`§573–587`), affine-sheet $\le 1$-cycle discretization (`§588–599`), 3-sheet multi-cycle counterexample (`§600–606`). (`finite_witnesses.py`) |
| `BN` | §607–637 | `body.typ` | Sub-leading gap bounds in $[0, 2]$ for $n_{\mathrm{col}} = k_{\mathrm{read}}+1$ (`§607–637`). (`finite_witnesses.py`) |
| `BO` | §638–667 | `body.typ` | Complete 2-read solution for arbitrary given positive priors (`§638–667`, Thm 183). (`finite_witnesses.py`) |
| `BP` | §668–686 | `body.typ` | Two adjacent masses & three critical row-ratio thresholds for 2-read (`§668–686`). (`finite_witnesses.py`) |
| `BQ` | §687–697 | `body.typ` | Sub-leading upper bound reduced from $2$ to $1$ via reused auxiliary columns (`§687–697`, Thm 193). (`finite_witnesses.py`) |
| `BR` | §698–725 | `body.typ` | Sub-leading lower bound raised to $3/4$ (`§698–725`, Thm 199). |
| `BS` | §726–742 | `body.typ` | Last-four-column constraint raising lower bound to $(12\sqrt{2}-1)/16 > 0.99816$ (`§726–742`, Thm 200). |
| `BT` | §743–783 | `body.typ` | Exact greedy joint table attaining $(12\sqrt{2}-1)/16$ (`§743–783`, Thm 201). (`finite_witnesses.py`) |
| `BU` | §784–822 | `body.typ` | 3-read critical $O(\delta^{1/4})$ bound (`§784–791`), 4-read 5-col fixed-last-col cost $\ge 2$ (`§792–807`) and split-last-col `< 2` (`§808–822`). (`finite_witnesses.py`) |
| `BV` | §823–854 | `body.typ` | Adaptive last-two-column swap in 4-read 5-col (`§823–839`) and $1.9634397069$ exact infimum (`§840–854`, Thm 208). (`finite_witnesses.py`) |
| `BW` | §855–882 | `body.typ` | Root-first cost (`§855–862`) and post-trigger order switching value $16P_* - 3$ (`§863–882`, Thm 210). (`finite_witnesses.py`) |
| `BX` | §883–915 | `body.typ` | Joint lower bound across both order-switching families (`§883–915`, Thms 211–213). (`finite_witnesses.py`, `order4.py`, `first0.py`) |
| `BY` | §916–935 | `body.typ` | Three-moment binary channel control (`§916–927`, $5/11$ cutoff), $D_2 = 1/2, D_3 = 1/3$, and 4-read universal upper bound (`§928–935`, Thms 214–219). (`binary_moments.py`, `information4.py`) |
| `BZ` | §936–947 | `body.typ` | Four fractional tables beating $16P_*-3$ for $D_4 < 0.13899491511464$ (`§936–947`, Thm 220). (`separate4.py`) |
| `CA` | §948–971 | `body.typ` | Fixed-prior long-budget $(R, Y)$ Pareto criterion $A(R, Y) \le R$ (`§948–971`, Thm 221). (`prior_pareto.py`) |
| `CB` | §972–984 | `body.typ` | Short-budget fixed-prior guarantee for $k_{\mathrm{read}} < 128\ln R$ (`§972–984`, Thm 224). |
| `CC` | §985–1000 | `body.typ` | Short-budget converse and all-budget unified decision (`§985–1000`, Cor 229). (`prior_complete.py`) |
| `CD` | §1001–1022 | `body.typ` | Higher-order derivative comparison & finite translation-orbit graph (`§1001–1022`, Thms 230–236). (`translation_cycle.py`) |
| `CE` | §1023–1050 | `body.typ` | Multi-sheet weak approximation & $1/2$ / $1/7$ support-escape gaps (`§1023–1050`, Thms 237–242). (`projection_graph.py`) |
| `CF` | §1051–1073 | `body.typ` | Exact retention region $t_0+t_1 \le 1, t_i \le 2/3$ (`§1051–1073`, Thms 244, 247). (`retention.py`) |
| `CG` | §1074–1113 | `body.typ` | Multi-column weak approximation & 6-vs-7 posterior line boundary (`§1074–1113`, Thms 248–254, Cor 255). (`ridge_limits.py`) |
| `CH` | §1114–1159 | `body.typ` | Support bounds, weighted transformations & $k_{\mathrm{read}}=4$ continuous group orbit proof (`§1114–1159`, Thms 257–264). (`orbit_check.py`) |
| `CI` | §1160–1202 | `body.typ` | Rank-deficient convolution & heterogeneous-dimension 4-read approximation (`§1160–1202`, Thms 268–272). (`band_check.py`) |
| `CJ` | §1203–1256 | `body.typ` | 3-read projection energy $\tau_{k,d}$ & $b_2(\alpha;4,3) = b - 1/6 + o(1)$ (`§1203–1256`, Thms 278–283). (`tau3_proof.py`, `tau3_limit.py`) |
| `CK` | §1257–1295 | `body.typ` + `supplement.typ` | Fixed-last-pair (`§1257–1276`, Thms 285–287) + start of `supplement.typ` (`§1277–1295`): 3-read 4-col $b_2$ computability (`Thm 288`). (`extension_check.py`) |
| `CL` | §1296–1325 | `supplement.typ` | 3-read 4-col general $b_{\mathrm{small}}$ & global $b(\alpha)$ computability (`§1296–1325`, Thm 289, Cor 290). (`trigger_check.py`) |
| `CM` | §1326–1368 | `supplement.typ` | Arbitrary-budget prefix-preserving finitization & peeling (`§1326–1368`, Thms 292–300). |
| `CN` | §1369–1412 | `supplement.typ` | 4-read countable algebraic curves (`§1369–1389`, Thms 301–302) & 5-col two-event test (`§1390–1412`, Thms 304–307). (`conormal_check.py`) |
| `CO` | §1413–1461 | `supplement.typ` | 4-read pair costs, action-preserving expansion & class global $b_{\mathcal{C}}$ (`§1413–1461`, Thms 308–317). (`shared_check.py`) |
| `CP` | §1462–1511 | `supplement.typ` | Variable last-pair adaptation breaking $1/(k(k-1))$ (`§1462–1511`, Thms 320–324, Cor 325). (`escape_check.py`) |
| `CQ` | §1512–1539 | `supplement.typ` | Projection energy $O(k^{-3})$ order via signed cross-terms (`§1512–1539`, Thms 326–330). (`cube_check.py`, `ballot_check.py`) |
| `CR` | §1540–1556 | `supplement.typ` | Exact ordinary second-order equality at large budgets (`§1540–1556`, Thms 331–332, Cor 333). (`two_check.py`) |
| `CS` | §1557–1570 | `supplement.typ` | Budget threshold lowered to `k_read >= 155` (`§1557–1566`, Thm 337) & non-uniform prior separation (`§1567–1570`, Thm 338). (`parity_check.py`) |
| `CT` | §1571–1592 | `supplement.typ` | Sharp relative excess error $2k^{-5/2} + O(k^{-3})$ (`§1571–1592`, Thm 339). (`relative_check.py`) |
| `CU` | §1593–1611 | `supplement.typ` | Fixed-prior right limit at $k/n$ (`§1593–1599`, Thm 343) & uniform all-$\alpha$ expansion (`§1600–1611`, Thms 344–345). (`critical_shape.py`) |
| `CV` | §1612–1627 | `supplement.typ` | Joint expansion converse & direct $t$-parameter formula (`§1612–1627`, Prop 346, Thm 347). (`bridge_check.py`) |
| `CW` | §1628–1650 | `supplement.typ` | Joint varying $(p_{\mathrm{prior}}, L_{\mathrm{rat}})$ sandwich (`§1628–1641`, Thm 348) & divergent-$H_*$ leading term (`§1642–1650`, Thm 351). |
| `CX` | §1651–1669 | `supplement.typ` | Extreme-parameter converse & sharp curve-coefficient lower bound (`§1651–1669`, Cor 352, Thm 353, Cor 354). (`sharp_curve.py`) |
| `CY` | §1670–1698 | `supplement.typ` | Joint scaling transition $h = W\sqrt{k_{\mathrm{read}}}$ (`§1670–1698`, Thms 355–357). (`transition_check.py`) |
| `CZ` | §1699–1719 | `supplement.typ` | Five-column $U \le 5W$ (`§1699–1708`, Thm 358) & early-root-read lower bound (`§1709–1719`, Thm 359). (`five_check.py`) |
| `DA` | §1720–1761 | `supplement.typ` | Three-unit-column $U \le 3W$ (`§1720–1742`, Thms 361–362) & forced reading-order necessities (`§1743–1761`, Thms 365–368). (`four_check.py`, `three_check.py`) |
| `DB` | §1762–1780 | `supplement.typ` | `k_read >= 115` bounded-score (`Thm 369`), `k_read >= 130` single finite table, and `k_read >= 46` ordinary equality (`Thm 370`). (`quad_check.py`, `forty_check.py`) |

---

## 5. Formal Theorem Inventory & Strict `PROVED` vs. `OPEN_FRONTIER` Boundary

Across `body.typ` and `supplement.typ`, results are numbered sequentially `1..370` (368 distinct integers in `1..370`; note `335` and `337` appear inside `#info[定理 335]` / `#info[定理 337]` in `supplement.typ` `§1558`, `§1562`).

### 5.1 Strictly `PROVED` Core Results (With Exact Quantifiers & Certificates)

1. **Universal Column-Count Bound (`Thm 1`, `§02`)**: For all $1 < k_{\mathrm{read}} < n_{\mathrm{col}}$ and arbitrary discrete joint laws, $G_{\mathrm{greedy}} \ge \frac{k_{\mathrm{read}}}{n_{\mathrm{col}}}(F - \delta_0) \ge \frac{k_{\mathrm{read}}}{n_{\mathrm{col}}}(O_{\mathrm{opt}} - \delta_0)$. Sharp multiplier $k_{\mathrm{read}}/n_{\mathrm{col}}$ (`§03–04` tree-prefix construction; strict improvement under fixed $1 \le L_{\mathrm{rat}} < \infty$ when $\delta_0=0$ in `Thm 2`, `§05`).
2. **Fixed-Prior Low-Multiplier Interval & Fixed-Entropy Curve (`Thm 3, Prop 4, Thm 6`, `§06–11`)**:
   - Fixed $p_{\mathrm{prior}}, L_{\mathrm{rat}} \ge 1$, unbounded $d$: $\forall 0 \le \alpha \le k_{\mathrm{read}}/n_{\mathrm{col}}$, $E_\alpha(\delta) = \alpha \min(\delta, H)$ and $b_{\mathrm{lin}}(\alpha) = \alpha$. Attainment of $H$ at $\delta_0 \le H$ with uninformative proper subsets iff $p_{\mathrm{prior}} \in \mathbb{Q}^m$ (`Prop 4`, `§07`).
   - Fixed entropy $H(p_{\mathrm{prior}})=H$ (allowing varying priors & zero rows): $\inf G_{\mathrm{greedy}} = \frac{k_{\mathrm{read}}}{n_{\mathrm{col}}}(o-\delta)_+$ and $E_\alpha(\delta) = \alpha u + (\alpha - k_{\mathrm{read}}/n_{\mathrm{col}})_+(H-u)$.
3. **Costed Stopping Bounds (`Thm 5`, `§08`, `§97–104`)**: Under $l$-uninformative columns and $\delta_0 \le \delta$, supremum net stopping value is $[u(1 - \sum_{j=2}^{l+1} c_j/H)_+ - c_1]_+$; rational witness in `sec08` (`frontier-witnesses.json`).
4. **Fixed Non-Uniform Prior Matching Order (`Thm 7`, `§12–19`, `§72–89`, `§117–124`)**: For every fixed positive prior $p_{\mathrm{prior}}$ and $L_{\mathrm{rat}} > 1$, $c/D \le R_{\mathrm{greedy}} \le C/D$ and $G_{\mathrm{greedy}} \ge c O_{\mathrm{opt}}/D - C(1+B_{\mathrm{log}})\delta_0$ ($D = D_*$ for $B_{\mathrm{log}} < 64$; $D = D_1$ for $B_{\mathrm{log}} \ge 64$, finite $d$; one-sided cap in `§117–124`).
5. **Sharp Critical Multiplier $R_c$ Breakdown (`§36–44, §62–64, §152–157`, `Brief C`)**: For fixed $p_{\mathrm{prior}} > 0$ and $1 < L_{\mathrm{rat}} < \infty$, finite $b_{\mathrm{lin}}(\alpha)$ exists **iff** $0 \le \alpha < R_c$; at $\alpha = R_c$, $E_{R_c}(\delta) \ge c\sqrt{\delta}$ ($\delta$ small) and $b_{\mathrm{lin}}(\alpha) \ge c'/(R_c - \alpha)$.
6. **Complete 2-Read Theory & Criticality (`Thm 90`, `Thm 183`, `§446–470, §535–568, §638–686`)**:
   - Ordinary column function $F_b^p(w)$ is globally strictly concave (`Thm 90`, `§325–330`).
   - Special column unimodality in both subset mass and row-ratio reduces arbitrary fixed positive priors to at most two subset odds nearest peak $s_F$ plus ordinary candidate (`Thm 183`, `§660`).
   - 3-candidate threshold $\alpha_c(3) \in (0.78384020040, 0.78384020042)$ (`§469`, `sec469`).
7. **Zero-Dependence Discretization ($R_{\mathrm{greedy}} = R_c$) Scoped Regimes**:
   - **Proved** for: $k_{\mathrm{read}} \le 3$, $m=2$, and $m=3, k_{\mathrm{read}}=4$ (`§471–487`); $\le 1$-cycle affine-sheet graphs (`§589`); $\le 6$ posterior lines (`Thm 253`, `§1094–1097`); $k_{\mathrm{read}}=4$ continuous rotation groups with injective separated projections (`Thm 264`, `§1145–1155`) and heterogeneous-dimension densities (`Thm 272`, `§1179–1198`); $k_{\mathrm{read}}=4$ countable algebraic curves (`Thms 301–302`, `§1369–1389`).
   - **Exact 3-sheet Obstructions**: 3-sheet $\ge 3$-target retention region $t_0+t_1 \le 1, t_0 \le 2/3, t_1 \le 2/3$ (`Thm 247`, `§1068–1072`) and minimax escape mass $1/2$ per column (`Thms 238, 241`, `§1033–1043`); 7 conic posterior lines obstruction (`Thm 254`, `§1098–1105`).
8. **Computability of $b_2, b_{\mathrm{small}}, b(\alpha)$ (`§1203–1325`)**:
   - $b_2(\alpha; 4, 3) = \frac{\alpha(3-\alpha)}{9(1-\alpha)} - \frac{1}{6} + o(1)$ (`Thm 283`, `§1241–1243`).
   - Both $b_2(\alpha; 4, 3)$ (`Thm 288`, `§1277–1294`) and $b_{\mathrm{small}}(\alpha)$ + global $b_{\mathrm{lin}}(\alpha)$ for all $k_{\mathrm{read}}=3, n_{\mathrm{col}} \ge 4$ (`Thm 289, Cor 290`, `§1296–1324`) are two-sided computable to arbitrary precision.
9. **Extra-One-Column ($n_{\mathrm{col}} = k_{\mathrm{read}} + 1$) Sharp Asymptotics & Thresholds**:
   - $Z_k = 2k_{\mathrm{read}}^{-5/2} + \frac{12\sqrt{2}-1}{16}k_{\mathrm{read}}^{-3} + o(k_{\mathrm{read}}^{-3})$ for $Z_k \in \{D_k, \Gamma_k\}$ (`Thms 193, 199, 200, 201`, `§687–782`); $D_2 = \Gamma_2 = 1/2$, $D_3 = \Gamma_3 = 1/3$, $\Gamma_4 \le D_4 < 0.13899491511464$ (`Thms 218–220`, `§930–947`).
   - $k_{\mathrm{read}}=4, n_{\mathrm{col}}=5$ order-switching infimum $(16P_*-3)/12 \approx 0.16355257423...$ (`Thms 210–213`, `§863–915`, certified by `order4.py` + `first0.py`).
   - Relative excess gap $\sup \frac{b^+ - b_{\mathrm{small}}}{b^+ - \alpha} = 2k_{\mathrm{read}}^{-5/2} + O(k_{\mathrm{read}}^{-3})$ (`Thm 339`, `§1571–1592`) and uniform curve $Q_{p,L}(\theta)$ (`Thms 344–345, 347`, `§1600–1627`).
   - Joint varying $(p_{\mathrm{prior}}, L_{\mathrm{rat}}, \alpha)$ scaling `Thms 348, 351, 353, 355–362` (`§1628–1742`).
   - Ordinary second-order equality thresholds for $n_{\mathrm{col}} = k_{\mathrm{read}} + 1$: `k_read >= 46` (`Thm 370`, `forty_check.py`), `k_read >= 115` bounded scores (`Thm 369`, `quad_check.py`), `k_read >= 130` single finite table (`§1768–1769`, `quad_check.py`), and strict separation $b_0 < b_{\mathrm{small}} < b^+$ iff $p_* < 1/2$ (`Thm 338`).
10. **Fixed-Prior Paired $(R, Y)$ All-Budget Characterization (`Thm 221, Thm 224, Cor 229`, `§948–1000`)**: Complete matching-order test $O_{\mathrm{opt}} \le C(R G_{\mathrm{greedy}} + Y\delta_0)$ across both long ($k_{\mathrm{read}} \ge 128\ln R$) and short budgets (`prior_pareto.py`, `prior_complete.py`).

### 5.2 Strictly `OPEN_FRONTIER` / `SCOPED` Boundaries (Explicitly Unresolved in Theory B-1780)

| Open ID | Exact Mathematical Question | What IS Proved vs. What Remains `OPEN_FRONTIER` |
|---|---|---|
| `TB-OPEN-1` | **General $\delta_0=0$ Discretization ($R_{\mathrm{greedy}} = R_c$)** | **Proved**: $k_{\mathrm{read}} \le 3$, $m=2$, $(m=3, k_{\mathrm{read}}=4)$, $\le 1$-cycle sheet graphs, $\le 6$ lines, $k_{\mathrm{read}}=4$ algebraic curves/injective continuous groups. **OPEN**: arbitrary $m \ge 4, k_{\mathrm{read}} \ge 4$ and $m=3, k_{\mathrm{read}} \ge 5$ without structural/multiplicity hypotheses (`Brief H`, `§471`, `§1407`). Note: cyclic counterexamples (`§600–605`, `§1013–1021`, `§1033–1043`) rule out *specific* tie-breaking/sheet-preserving proof methods, **not** $R_{\mathrm{greedy}} = R_c$ itself. |
| `TB-OPEN-2` | **Unrestricted $k_{\mathrm{read}}=4, n_{\mathrm{col}}=5$ Computability & $D_4$ Lower Bound** | **Proved**: computable when comparison tree always reads greedy root first or pairs 2nd/3rd before final step (`§1413–1461`); $D_4 < 0.13899491511464$ (`Thm 220`). **OPEN**: unrestricted adaptive 4-read 5-col computability and exact lower bound matching `Thm 220` (`Brief AB`, `AQ`). |
| `TB-OPEN-3` | **Extra-One-Column Ordinary Equality Gap $5 \le k_{\mathrm{read}} \le 45$** | **Proved**: strict gap $< b_0$ for $k_{\mathrm{read}} \in \{3, 4\}$ (`§109–116`, `§361–371`); exact equality $b_2 = b_0$ for $k_{\mathrm{read}} \ge 46$ (`Thm 370`). **OPEN**: exact transition budget in $5 \le k_{\mathrm{read}} \le 45$ and pointwise $b_{\mathrm{small}}(\alpha)$ for non-symmetric priors at $k_{\mathrm{read}} \ge 46$ (`Brief H`, `BD`). |
| `TB-OPEN-4` | **Fixed-Budget Identity $D_k = \Gamma_k$ for $k_{\mathrm{read}} \ge 4$** | **Proved**: $D_2 = \Gamma_2 = 1/2$, $D_3 = \Gamma_3 = 1/3$, and asymptotic match through $k_{\mathrm{read}}^{-3}$ (`Thm 201`). **OPEN**: whether $D_k = \Gamma_k$ holds identically at fixed $k_{\mathrm{read}} \ge 4$ (`Brief BN`, `AA`). |
| `TB-OPEN-5` | **Critical-Point Order $E_{R_c}(\delta)$ for $k_{\mathrm{read}} \ge 3$** | **Proved**: $E_{R_c}(\delta) \ge c\sqrt{\delta}$ for all $1 < k_{\mathrm{read}} < n_{\mathrm{col}}$ (`Brief C`); $\Theta(\sqrt{\delta})$ matching bounds for $k_{\mathrm{read}}=2$; $O(\delta^{1/4})$ universal upper bound for $k_{\mathrm{read}}=3$ (`§784–791`). **OPEN**: sharp power exponent for $k_{\mathrm{read}} \ge 3$ (`Brief C`, `H`). |
| `TB-OPEN-6` | **Exact Constant Inside $c/D \le R_{\mathrm{greedy}} \le C/D$ & $O \le C(RG + Y\delta_0)$** | **Proved**: order-tight up to absolute constants (`Thms 7, 221, 224, Cor 229`). **OPEN**: exact non-order constant across all fixed $(p_{\mathrm{prior}}, n_{\mathrm{col}}, k_{\mathrm{read}}, d, B_{\mathrm{log}})$ and closed-form $E_\alpha(\delta)$ across arbitrary $\alpha$ (`Brief B, H, AD`). |
| `TB-OPEN-7` | **Small-Scale Relative Slope Beyond $U/W \in [2, 3]$** | **Proved**: $2 \le \liminf U/W \le \limsup U/W \le 3$ when $h = W\sqrt{k_{\mathrm{read}}} \to 0, W > 0$ (`Thm 362`); $\liminf U/W \ge 1 + \min(1, 1/(7h_0))$ for bounded $h$. **OPEN**: exact constant inside $[2, 3]$ under unrestricted reading orders (`Brief BA, BC`) and exact optimal constant for bounded $h_0$. |

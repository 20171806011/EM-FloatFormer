# Stage 12 Math Track — Conjecture 5 Joint Mathematical Audit (`C5`)

**Topic:** Diagonal Operator Full-Inner-Product Phase-Blindness, Exact $O(2)$ vs. $U(1)$ Coherent Observable Quotients, Sharp Probe Minimality, and Stage 13 Coherent EM Readout Specification  
**Audit Method:** Joint adversarial proof/falsification audit with GPT-6.2-Astra (`ultra`), grounded in `research/stage10/common/contracts.py`, `research/stage11_pilot/bridge_v11.py`, `research/stage12_pilot/bridge_v12.py`, and `research/stage12_pilot/challenge_set.py`  
**Formal Artifact:** `research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean` (`namespace Stage12Math.C5`, Lean 4.36.0 / `mathlib4 @ fc4f59e5`)

---

## 1. Executive Verdict Table

Let $d \in \mathbb{N}$, $w \in \mathbb{C}^d$, $W = \operatorname{diag}(w)$ with $(Wq)_j = w_j q_j$, $\langle x, y \rangle = \sum_{j=0}^{d-1} \overline{x_j} y_j$, $B_w(u, v) = \langle u, Wv \rangle = \sum_{j=0}^{d-1} \overline{u_j} w_j v_j$, $I_w(u, v) = |B_w(u, v)|^2$, and $J_w(u_1, v_1; u_2, v_2) = B_w(u_1, v_1)\,\overline{B_w(u_2, v_2)}$.

| Sub-claim | Verdict | Exact Mathematical Resolution |
|---|---|---|
| **1.1** Diagonal Gram phase-blindness & $U(1)^d$ orbit | **PROVEN** (all $d \ge 0$) | Indexed Gram equality $\iff$ energy equality $\iff \forall j, |w_j|^2 = |w'_j|^2 \iff w' \in U(1)^d \cdot w$. Indexing by $(q_1, q_2)$ is essential (the unindexed image of any nonzero $W$ is all of $\mathbb{C}$). |
| **1.2a** Non-diagonal matrix Gram boundary | **SHARPENED** | For general $A \in \mathbb{C}^{m \times d}$, Gram equality $\iff A^\dagger A = (A')^\dagger A' \iff A' = U A$ ($U \in U(m)$). $A$ is Gram-invariant under *all* independent entrywise phase rotations **iff** every row of $A$ has support size $\le 1$. |
| **1.2b** Inter-window cross-Gram $\langle W_{\mathrm{old}} q_1, W_{\mathrm{safe}} q_2 \rangle$ | **SHARPENED** | Complete data are $t_j = \overline{w_{\mathrm{old}, j}} w_{\mathrm{safe}, j}$. Detects per-mode inter-window phase *change* (and changes in inter-mode phase slope $\arg t_k - \arg t_j$), but stays strictly invariant under common per-mode rotations $(w_{\mathrm{old}, j}, w_{\mathrm{safe}, j}) \mapsto (e^{i\theta_j} w_{\mathrm{old}, j}, e^{i\theta_j} w_{\mathrm{safe}, j})$. |
| **1.2c** "Zero mutual information with relative phase / group delay" | **FALSIFIED as unconditional; SHARPENED** | Unconditional $I(F(W); \Theta)$ can be strictly positive when $|W|$ and $\Theta$ are statistically correlated (e.g., uniform on $\{(1, 1), (1, 2i)\}$ gives $1$ bit from $|w_1|^2$). Exact claims: (i) deterministic constancy on each $U(1)^d$ orbit of **decoded** coordinates; (ii) conditional $I(F; \Theta \mid |W|) = 0$ under Markov chain $\Theta \to |W| \to F$. Furthermore, `quantize_complex8` rounds Re/Im separately, so pre-quantization $(1, 1)$ vs. $(1, e^{i\pi/4})$ have different decoded powers ($1$ vs. $529/512$); invariance applies to **decoded** coordinates. |
| **2.1** Global $U(1)$ invariance of $I_w, J_w$ & degree-2 minimality | **PROVEN** | $B_{cw} = c B_w$, $I_{cw} = |c|^2 I_w$, $J_{cw} = |c|^2 J_w$. Every $U(1)$-invariant $\mathbb{R}$-linear observable of raw $w$ vanishes identically (test $c = -1$), so quadratic degree 2 is minimal. |
| **2.2** Conjugation-blindness of self-probes $I_w(u, u)$ & real probes $I_w(u, v)$ | **PROVEN** (exact $O(2)$ quotient) | Both families induce the **exact** $O(2) \cong U(1) \rtimes \mathbb{Z}_2$ equivalence: equal observables $\iff \forall j,k,\; \operatorname{Re}(\overline{w_j} w_k) = \operatorname{Re}(\overline{w'_j} w'_k) \iff \exists |c|=1,\; w' = c w \lor w' = c \overline{w}$. Explicit witness for $d \ge 2$: $w = e_0 + i e_1$ vs. $\overline{w} = e_0 - i e_1$ (opposite signed phase increment; "group delay reversal" additionally requires frequency ordering, spacing, and unwrapping assumptions). Contrast: non-Hermitian symmetric $Q_w(u) = u^\top W u$ breaks conjugation with a single complex probe (e.g. $u = e_0 + (1+i)e_1$ gives $(1+i)^2 = 2i$, yielding $|Q_w|^2 = 1$ vs. $9$). |
| **2.3** Complex-probe polarization ($u \neq v$) & anchor-free $U(1)$ recovery | **PROVEN** (signs verified) | For $a \neq b$: $I_w(e_a + e_b, e_a + e_b) = |w_a|^2 + |w_b|^2 + 2\operatorname{Re}(\overline{w_a} w_b)$ and $I_w(e_a + i e_b, e_a + e_b) = |w_a|^2 + |w_b|^2 + 2\operatorname{Im}(\overline{w_a} w_b)$ (positive sign because the first argument is conjugated: $\overline{i} = -i$). Full $\{I_w(u, v) : u, v \in \mathbb{C}^d\}$ recovers $w$ up to global $U(1)$ for **all** $w \in \mathbb{C}^d$ without anchor assumptions. Note $u \neq v$ alone is not sufficient unless $\overline{u_j} v_j$ carries nontrivial relative complex phase. |
| **2.4** Zero-anchor breakdown & support-graph connectivity | **PROVEN** (exact $d \ge 3$ threshold) | Given all vertex powers $|w_j|^2$ and edge products $\overline{w_j} w_k$ on symmetric graph $G = (\operatorname{Fin} d, E)$, global $U(1)$ identifiability holds **iff** every two nonzero modes in $S(w) = \{j : w_j \neq 0\}$ are connected in $G[S(w)]$ (fiber has $c - 1$ independent residual phases for $c$ components). For the anchor-$a$ intensity star with $w_a = 0$: breakdown occurs at **$d \ge 3$** (witness $e_b + e_c$ vs. $e_b + i e_c$), whereas for $d \le 2$ vertex powers leave at most one occupied mode, making the star vacuously $U(1)$-complete. |
| **3.1** Chart probe minimality ($3d - 2$, $2d - 1$, $2d$, $4d - 4$) | **PROVEN** (sharp!) | On the chart $U_a = \{w : w_a \neq 0\}$ with unknown amplitude: **$3d - 2$** fixed scalar intensity probes are **both sufficient and necessary** (even allowing arbitrary dense complex linear forms); **$2d - 1$** continuous real outputs suffice and are topologically dimension-minimal for complex correlator $J$; **$2d$** *adaptive* complex intensity probes suffice for $d \ge 2$. For anchor-free fixed frames on all $\mathbb{C}^d$, $4d - 4$ generic measurements suffice ($d \ge 2$), but $4d - 4$ is **not** universally necessary (Vinzant's 11-vector frame in $\mathbb{C}^4$ beats $12$). |
| **4.1** Single fixed pair of real simplex heads $(p_1, p_2)$ + $J$ gives global $U(1)$ completeness | **FALSIFIED for $d \ge 3$; SHARPENED** | For fixed $P = \binom{p_1^\top}{p_2^\top}$, retaining $(|z_1|^2, |z_2|^2, J = z_1 \overline{z_2})$ identifies the **projected** vector $z = P w \in \mathbb{C}^2$ up to $U(1)$, with raw fiber $w' = c w + k$ ($|c| = 1, k \in \ker_{\mathbb{C}} P$). For $d \ge 3$, $\ker_{\mathbb{C}} P \neq \{0\}$ always causes collisions; even adding all $d$ mode powers fails (e.g., $p_1 = e_0, p_2 = e_1$, $w = (1, 1, i)$ vs. $(1, 1, -i)$). Conjugation is broken by $(p_1, p_2)$ **iff** $\operatorname{Im} J \neq 0$. Across **all** ordered simplex pairs $(p_1, p_2) \in \Delta^{d-1} \times \Delta^{d-1}$, $J^{\mathrm{simp}}_w$ **is** $U(1)$-complete. |

---

## 2. Detailed Mathematical Analysis & Proofs

### 2.1 Diagonal Gram Blindness, General Matrix Boundary, and Quantization Caveat

For $W = \operatorname{diag}(w)$ and $W_\theta = \operatorname{diag}(e^{i\theta_0} w_0, \dots, e^{i\theta_{d-1}} w_{d-1})$, direct expansion gives
$$\langle W_\theta q_1, W_\theta q_2 \rangle = \sum_{j=0}^{d-1} \overline{e^{i\theta_j} w_j q_{1, j}} (e^{i\theta_j} w_j q_{2, j}) = \sum_{j=0}^{d-1} |w_j|^2 \overline{q_{1, j}} q_{2, j} = \langle W q_1, W q_2 \rangle.$$
Consequently, for any $w, w' \in \mathbb{C}^d$:
1. $\forall q_1, q_2,\; \langle W q_1, W q_2 \rangle = \langle W' q_1, W' q_2 \rangle$ $\implies$ $\forall q,\; \|W q\|_2^2 = \|W' q\|_2^2$ (take $q_1 = q_2 = q$).
2. $\forall q,\; \|W q\|_2^2 = \|W' q\|_2^2$ $\implies$ $\forall j,\; |w_j|^2 = |w'_j|^2$ (take $q = e_j$).
3. $\forall j,\; |w_j|^2 = |w'_j|^2$ $\implies$ $\exists u \in U(1)^d,\; \forall j,\; w'_j = u_j w_j$ (set $u_j = w'_j / w_j$ if $w_j \neq 0$, else $u_j = 1$; equal squared norms guarantee identical supports and $|u_j|^2 = 1$).
4. $w' = u \odot w$ with $|u_j|^2 = 1$ $\implies$ identical Grams for all $(q_1, q_2)$.

**General non-diagonal boundary.** For $A \in \mathbb{C}^{m \times d}$, $\langle A q_1, A q_2 \rangle = \langle q_1, A^\dagger A q_2 \rangle$, so the indexed Gram family determines and is determined by the normal matrix $A^\dagger A$, equivalently $A$ up to left-unitary action $A \mapsto U A$ ($U \in U(m)$). The off-diagonal normal entry is $(A^\dagger A)_{jk} = \sum_{r=0}^{m-1} \overline{A_{rj}} A_{rk}$. Therefore:
- A fixed matrix $A$ is Gram-invariant under **all** independent entrywise phase rotations $A_{rj} \mapsto e^{i\theta_{rj}} A_{rj}$ **if and only if** every row of $A$ has at most one nonzero entry.
  - *Sufficiency:* If each row has $\le 1$ nonzero entry, then for all $j \neq k$ every term $\overline{A_{rj}} A_{rk} = 0$, so $A^\dagger A$ is diagonal with entries $\sum_r |A_{rj}|^2$, which are entrywise-phase invariant.
  - *Necessity:* If row $r_0$ contains nonzero $A_{r_0, j}, A_{r_0, k}$ with $j \neq k$, rotate only $(r_0, j)$ by $\theta_{r_0, j} = \pi$ ($e^{i\pi} = -1$) and keep all other angles $0$; $(A^\dagger A)_{jk}$ shifts by $-2 \overline{A_{r_0, j}} A_{r_0, k} \neq 0$.

**Inter-window cross-Gram.** For $(W_{\mathrm{old}}, W_{\mathrm{safe}})$, $\langle W_{\mathrm{old}} q_1, W_{\mathrm{safe}} q_2 \rangle = \sum_j (\overline{w_{\mathrm{old}, j}} w_{\mathrm{safe}, j}) \overline{q_{1, j}} q_{2, j}$. The indexed family determines $t_j = \overline{w_{\mathrm{old}, j}} w_{\mathrm{safe}, j}$ for all $j$. This exposes per-mode inter-window phase differences (and changes in inter-mode phase increments $\arg t_k - \arg t_j$), while remaining strictly invariant under any common per-mode rotation $(w_{\mathrm{old}, j}, w_{\mathrm{safe}, j}) \mapsto (e^{i\theta_j} w_{\mathrm{old}, j}, e^{i\theta_j} w_{\mathrm{safe}, j})$.

**Mutual information & codec precision.**
- *Statistical correlation:* If $W$ takes $(1, 1)$ and $(1, 2i)$ with probability $1/2$ each, then $|w_1|^2 \in \{1, 4\}$ reveals $\arg(w_1/w_0) \in \{0, \pi/2\}$ with $1$ bit of mutual information. Thus the true probabilistic theorem is conditional: for $M = (|w_j|)_j$ and any downstream measurable feature $F$ satisfying the Markov chain $\Theta \to M \to F$, $I(F; \Theta \mid M) = 0$ (and $I(F; \Theta) = 0$ when $\Theta \perp M$). The distribution-free statement formalized in Lean is exact deterministic constancy of any Gram-factoring readout on every $U(1)^d$ orbit.
- *Quantization caveat:* In `research/stage10/common/contracts.py:279`, `quantize_complex8` rounds $\operatorname{Re}$ and $\operatorname{Im}$ separately on the grid $\mathbb{Z}/32$. Hence pre-quantization vectors $(1, 1)$ and $(1, e^{i\pi/4})$ have identical raw magnitudes, yet decode to $(1, 1)$ and $(1, (23 + 23i)/32)$ with distinct decoded mode-1 powers $1$ vs. $2(23/32)^2 = 529/512$. Thus diagonal phase-blindness holds strictly on **decoded** coordinates (in exact arithmetic), whereas symmetric `[-127, 127]` clipping/rounding *does* preserve entrywise complex conjugation $w \mapsto \overline{w}$ identically.

---

### 2.2 Exact $O(2)$ vs. $U(1)$ Quotients of Coherent Observables

Write $H_{ab}(w) = \overline{w_a} w_b$ and $R_{ab}(w) = \operatorname{Re} H_{ab}(w)$. Notice the structural identity
$$B_w(u, v) = \sum_{j=0}^{d-1} (\overline{u_j} v_j) w_j.$$

1. **Global $U(1)$ invariance and minimality of quadratic degree:**
   For any $c \in \mathbb{C}$, $B_{cw}(u, v) = c B_w(u, v)$, $I_{cw}(u, v) = |c|^2 I_w(u, v)$, and $J_{cw} = |c|^2 J_w$. Thus $I_w$ and $J_w$ are strictly invariant under global $U(1)$ ($|c|^2 = 1$). No nonzero real-linear observable $f : \mathbb{C}^d \to \mathbb{R}$ can be $U(1)$-invariant, since $c = -1 \in U(1)$ yields $f(w) = f(-w) = -f(w) \implies f(w) = 0$.

2. **Exact $O(2) = U(1) \rtimes \mathbb{Z}_2$ quotient for self-probes ($u = v$) and real probes ($u, v \in \mathbb{R}^d$):**
   - For $u = v \in \mathbb{C}^d$, the weights $\overline{u_j} u_j = |u_j|^2 \in \mathbb{R}_{\ge 0}$ are real; for $u, v \in \mathbb{R}^d$, the weights $u_j v_j \in \mathbb{R}$ are real. In both regimes, $B_{\overline{w}}(u, v) = \overline{B_w(u, v)}$, so $I_{\overline{w}}(u, v) = I_w(u, v)$.
   - Expanding $I_w(u, v) = \sum_{j,k} (\overline{u_j} v_j)(\overline{u_k} v_k) R_{jk}(w)$ (for real $\overline{u_j} v_j$) shows that $R(w)$ determines all self-probe and real-probe intensities. Conversely, self-probes alone already recover $R_{jj}(w) = I_w(e_j, e_j)$ and $2 R_{jk}(w) = I_w(e_j + e_k, e_j + e_k) - I_w(e_j, e_j) - I_w(e_k, e_k)$ for $j \neq k$.
   - *Purely algebraic classification ($R(w) = R(w') \iff w' \in O(2) \cdot w$):* If $w = 0$, diagonal entries force $w' = 0$. Otherwise pick $a$ with $w_a \neq 0$, so $|w'_a|^2 = |w_a|^2 > 0$. Set $z_j = \overline{w_a} w_j$ and $z'_j = \overline{w'_a} w'_j$. Then for all $j, k$:
     $$\operatorname{Re} z'_j = R_{aj}(w') = R_{aj}(w) = \operatorname{Re} z_j, \qquad |z'_j|^2 = |w_a|^2 |w_j|^2 = |z_j|^2,$$
     $$\operatorname{Re}(\overline{z'_j} z'_k) = |w'_a|^2 R_{jk}(w') = |w_a|^2 R_{jk}(w) = \operatorname{Re}(\overline{z_j} z_k),$$
     whence $\operatorname{Im} z'_j \operatorname{Im} z'_k = \operatorname{Im} z_j \operatorname{Im} z_k$ for all $j, k$.
     - If $\forall j, \operatorname{Im} z_j = 0$, then $\forall j, \operatorname{Im} z'_j = 0$, so $z' = z$ and $w' = (w'_a / w_a) w$ with $|w'_a / w_a|^2 = 1$.
     - If $\exists b, \operatorname{Im} z_b \neq 0$, then $(\operatorname{Im} z'_b)^2 = (\operatorname{Im} z_b)^2$ forces $\operatorname{Im} z'_b = \pm \operatorname{Im} z_b$. Propagating through $\operatorname{Im} z'_b \operatorname{Im} z'_j = \operatorname{Im} z_b \operatorname{Im} z_j$ yields either $z' = z$ (hence $w' = (w'_a/w_a) w$) or $z' = \overline{z}$ (hence $w' = (w_a / \overline{w'_a}) \overline{w}$ with $|w_a / \overline{w'_a}|^2 = 1$).
   - *Explicit chiral witness ($d \ge 2$):* $w = e_0 + i e_1$ and $\overline{w} = e_0 - i e_1$ agree on all $I_w(u, u)$ ($u \in \mathbb{C}^d$) and all real $I_w(u, v)$ ($u, v \in \mathbb{R}^d$), yet $\neg\exists c \in \mathbb{C},\; \overline{w} = c w$, and their U3 mode-1 coordinates are $+i$ vs. $-i$.
   - *Contrast with non-Hermitian symmetric quadratic form $Q_w(u) = u^\top W u = \sum_j w_j u_j^2$:* Because $u_j^2$ spans all complex phases (e.g. $u = e_0 + (1 + i)e_1$ has $(1+i)^2 = 2i$, giving $|Q_w(u)|^2 = |1 - 2|^2 = 1$ on $(1, i)$ versus $|1 + 2|^2 = 9$ on $(1, -i)$), $|Q_w(u)|^2$ breaks conjugation with a single complex probe and is $U(1)$-complete across all $u \in \mathbb{C}^d$.

3. **Exact complex-probe polarization ($u \neq v$) and anchor-free $U(1)$ recovery:**
   For any distinct $a \neq b \in \operatorname{Fin} d$:
   $$I_w(e_a, e_a) = |w_a|^2, \qquad I_w(e_b, e_b) = |w_b|^2,$$
   $$I_w(e_a + e_b, e_a + e_b) = |w_a + w_b|^2 = |w_a|^2 + |w_b|^2 + 2\operatorname{Re}(\overline{w_a} w_b),$$
   $$I_w(e_a + i e_b, e_a + e_b) = |w_a - i w_b|^2 = |w_a|^2 + |w_b|^2 + 2\operatorname{Im}(\overline{w_a} w_b).$$
   *(Sign note: the $-i$ arises because $B_w(u, v)$ conjugates its **first** argument $u$; swapping $u$ and $v$ flips the sign to $-2\operatorname{Im}(\overline{w_a} w_b)$. The $a \neq b$ hypothesis is mandatory since $e_a + e_a = 2 e_a$ gives $I_w(2e_a, 2e_a) = 16|w_a|^2$.)*
   Thus the full complex family $\{I_w(u, v)\}$ recovers $H_{ab}(w) = \overline{w_a} w_b$ for all $a, b$. Conversely, $H(w) = H(w')$ implies $w' = c w$ ($|c|^2 = 1$) for **every** $w \in \mathbb{C}^d$ (pick $c = 1$ if $w = 0$; else pick any $a$ with $w_a \neq 0$ and set $c = w'_a / w_a$, using $\overline{w'_a} w'_j = \overline{w_a} w_j$).

---

### 2.3 Exact Probe Counts, $3d - 2$ Chart Lower Bound, and Support-Graph Connectivity

| Measurement model | Exact guarantee | Notes |
|---|---|---|
| Fixed rank-1 intensities on chart $U_a = \{w : w_a \neq 0\}$ (unknown amplitude) | **$3d - 2$** necessary & sufficient ($d \ge 1$) | Sharp even allowing arbitrary dense complex linear forms; achieved by the anchor-$a$ intensity star. |
| Fixed complex correlator $J$ outputs on chart $U_a$ | **$2d - 1$** real scalars necessary & sufficient | Matches $\dim_{\mathbb{R}}(U_a / U(1)) = \dim_{\mathbb{R}}((0, \infty) \times \mathbb{C}^{d-1}) = 2d - 1$. |
| Adaptive complex intensity probes on chart $U_a$ | **$2d$** suffice ($d \ge 2$) | Anchor power + 2 mixed circles per leaf leaves $\le 2^{d-1}$ gauge-fixed candidates; 1 adaptive intensity avoids the finite union of bad real hypersurfaces. Strictly beats $3d - 2$ for $d \ge 3$. |
| Anchor-free fixed generic complex intensities on all $\mathbb{C}^d$ ($d \ge 2$) | **$4d - 4$** suffice; not universally necessary | Conca–Edidin–Hering–Vinzant (2015) prove $4d-4$ generic sufficiency; Vinzant (2015) exhibits 11 injective vectors in $\mathbb{C}^4$ ($< 12$). |

**Proof of sharp $3d - 2$ fixed-probe necessity on $U_a$ (formalized in Lean 4):**
Let $L_0, \dots, L_{m-1} : \mathbb{C}^d \to \mathbb{C}$ be arbitrary fixed complex linear forms whose squared moduli $|L_k(w)|^2$ determine $w \in U_a$ up to global $U(1)$. For $d = 0$ the bound $0 \le m + 2$ is trivial; for $d = 1$, $m = 0$ fails on $e_0$ vs. $2 e_0$, so $m \ge 1$. For $d \ge 2$, suppose $m \le 3d - 3$:
1. On $V = \{h \in \mathbb{C}^d : h_a = 0\}$ ($\dim_{\mathbb{C}} V = d - 1$), $h \mapsto (L_k(h))_k$ is injective (otherwise $e_a$ and $e_a + h$ collide on $U_a$).
2. Iteratively picking $k \notin S$ not vanishing on $K(S) = \{h \in V : \forall j \in S,\; L_j(h) = 0\}$ decreases $\dim_{\mathbb{C}} K(S)$ by $1$ per step, yielding $S \subseteq \operatorname{Fin} m$ with $|S| = d - 1$ and $K(S) = \{0\}$.
3. The map $w \mapsto (L_k(w))_{k \in S}$ from $\mathbb{C}^d$ to $\mathbb{C}^S$ has kernel dimension $\ge d - (d - 1) = 1$, giving nonzero $x_0 \in \mathbb{C}^d$ annihilating $L_k$ for all $k \in S$. Necessarily $x_{0, a} \neq 0$ (else $x_0 \in K(S) = \{0\}$).
4. Pick $k_0 \in S$ (nonempty since $d \ge 2$) and set $T = \{k_0\} \cup (\operatorname{Fin} m \setminus S)$, so $|T| = m - d + 2 \le 2d - 1 < 2d$. Define the $\mathbb{R}$-linear map $\widehat{\Phi} : \mathbb{C}^d \to \mathbb{R}^T$ recording $\langle i x_0, h \rangle_{\mathbb{R}^{2d}}$ at slot $k_0$ and $\operatorname{Re}(\overline{L_k(x_0)} L_k(h))$ at each $k \notin S$. By real rank-nullity, there exists nonzero $h \in \ker_{\mathbb{R}} \widehat{\Phi}$.
5. Since $L_k(x_0) = 0$ for all $k \in S$, we have $\operatorname{Re}(\overline{L_k(x_0)} L_k(h)) = 0$ for **all** $k \in \operatorname{Fin} m$, while $\langle i x_0, h \rangle_{\mathbb{R}^{2d}} = 0$ guarantees $h \notin \mathbb{R} \cdot (i x_0)$.
6. Choose $s > 0$ small enough that $x_{0, a} \pm s h_a \neq 0$ (e.g., $s = 1$ if $h_a = 0$, else $s = |x_{0, a}| / (2 |h_a|)$). Then $w^\pm = x_0 \pm s h \in U_a$ satisfy $|L_k(w^+)|^2 - |L_k(w^-)|^2 = 4s \operatorname{Re}(\overline{L_k(x_0)} L_k(h)) = 0$ for all $k$.
7. By chart injectivity, $x_0 + s h = c(x_0 - s h)$ for some $|c|^2 = 1$. If $c = -1$, then $2 x_0 = 0$, impossible. If $c \neq -1$, then $(c - 1)/(1 + c) \in i \mathbb{R}$ (since $\operatorname{Re}((c-1)\overline{(1+c)}) = |c|^2 - 1 = 0$), forcing $h \in \mathbb{R} \cdot (i x_0)$, contradicting $\langle i x_0, h \rangle_{\mathbb{R}^{2d}} = 0$ and $h \neq 0$. $\square$

**Alignment with `U3` (`research/stage10/common/contracts.py:229`) and support-graph connectivity:**
- `U3` quotient $q_j = w_j / w_a$ quotients by $\mathbb{C}^\times = \mathbb{R}_{>0} \times U(1)$ (removing both global phase and global amplitude), whereas $I_w$ and $J_w$ quotient only by $U(1)$ (preserving absolute amplitude). On $U_a$:
  $$q_j = \frac{H_{aj}(w)}{|w_a|^2} = \frac{w_j}{w_a}, \qquad \widetilde{w}_j = \frac{H_{aj}(w)}{\sqrt{|w_a|^2}} = e^{-i\arg w_a} w_j,$$
  and the pair $(|w_a|^2, q)$ uniquely determines $w \bmod U(1)$.
- For general symmetric measurement graph $G = (\operatorname{Fin} d, E)$ (all vertex powers $|w_j|^2$ plus edge products $H_{jk}(w)$ for $E(j,k)$), $w$ is identified up to global $U(1)$ **if and only if** the induced subgraph $G[S(w)]$ on the nonzero support $S(w) = \{j : w_j \neq 0\}$ has all pairs mutually reachable (connected, or empty). If $S(w)$ splits into disconnected components, negating one component preserves all vertex powers and edge products while breaking global $U(1)$ equivalence. In particular, an anchor-$a$ intensity star fails whenever $w_a = 0$ and $|S(w)| \ge 2$ (possible iff $d \ge 3$), whereas for $d \le 2$, $w_a = 0$ leaves at most one nonzero mode and vertex powers suffice.

---

### 2.4 Real Simplex Dual-Head Analysis (Falsified Global Claim vs. Exact Projected Theorem)

Let $p_1, p_2 \in \Delta^{d-1}$ be two real simplex weight vectors, $P = \binom{p_1^\top}{p_2^\top} \in \mathbb{R}^{2 \times d}$, $z = P w = (z_1, z_2)^\top \in \mathbb{C}^2$, and $J = z_1 \overline{z_2}$.
- **Single-head coherent power $|z_k|^2$** is $O(2)$-blind (conjugating $w$ conjugates $z_k$ and preserves $|z_k|^2$).
- **Inter-head cross product $J = z_1 \overline{z_2}$** maps to $\overline{J}$ under $w \mapsto \overline{w}$, so $(p_1, p_2)$ distinguishes $w$ from $\overline{w}$ **if and only if** $\operatorname{Im} J \neq 0$.
- **Exact fiber of a fixed head pair $(|z_1|^2, |z_2|^2, J)$:** Retaining the $2 \times 2$ projected Gram $z z^\dagger$ agrees on $(w, w')$ **iff** $P w' = c P w$ for some $|c|^2 = 1$, i.e., $w' = c w + k$ with $k \in \ker_{\mathbb{C}} P$.
- **Falsification for $d \ge 3$:** Every fixed pair of real heads has $\dim_{\mathbb{C}} \ker_{\mathbb{C}} P \ge d - 2 \ge 1$, so no fixed dual-head readout is globally $U(1)$-complete on $\mathbb{C}^d$ for $d \ge 3$. Even retaining all $d$ individual mode powers $|w_j|^2$ fails: with $p_1 = e_0, p_2 = e_1$, the vectors $w = (1, 1, i)$ and $w' = (1, 1, -i)$ match on every $|w_j|^2$ and on $(z_1, z_2, J)$, yet are not $U(1)$-equivalent.
- **Valid purely-real completeness theorem:** Across **all** ordered simplex pairs $(p_1, p_2) \in \Delta^{d-1} \times \Delta^{d-1}$ (already on the simplex vertices $e_j, e_k$), $J^{\mathrm{simp}}_w(p_1, p_2) = (p_1^\top w)\overline{(p_2^\top w)}$ recovers every $w_j \overline{w_k}$ and is **strictly $U(1)$-complete** for all $d$ and all $w \in \mathbb{C}^d$.

---

## 3. Stage 13 Coherent EM Readout Specification

In the existing codebase, phase erasure happens downstream of the 34-byte packet:
- `research/stage10/common/contracts.py:402` (`apply_diagonal_operator`) preserves full complex outputs;
- `research/stage11_pilot/bridge_v11.py:248` collapses complex outputs to two `log1p` energies;
- `research/stage12_pilot/bridge_v12.py:131` discards real/imaginary components at packet decoding, keeping only per-mode powers $|q_j|^2$.

### 3.1 Recommended Interfaces & Explicit Residual Gauge Groups

| Regime | Interface | Exact Readout per Usable Window | Residual Gauge Group / Fiber |
|---|---|---|---|
| **34-Byte U3 Packet** | **Arm A-coherent (fixed basis)** | Decode all 8 pairs $(\operatorname{Re}\hat{q}_j, \operatorname{Im}\hat{q}_j)$ in stored slot order into the 8 RF slots (16 real scalars/window). | **Trivial on decoded packet** (raw window $\mathbb{C}^\times$ scale already fixed by U3 on its valid chart; independent of raw carrier phases). |
| **34-Byte U3 Packet** | **Arm B-coherent (dynamic dual real heads)** | Keep the Stage 12 ordered real simplex heads $p_1, p_2 \in \Delta^7$; compute $z_k = p_k^\top \hat{q}$ in FP32 and expose $(\operatorname{Re} z_1, \operatorname{Im} z_1, \operatorname{Re} z_2, \operatorname{Im} z_2)$ (plus incoherent weighted energies $\sum_j p_{k,j}|\hat{q}_j|^2$ if backward-compatible power tasks are co-evaluated). | **Exact fiber at fixed heads:** $P\hat{q}' = P\hat{q}$ (no conjugation ambiguity; signed phase exposed in stored gauge). |
| **Raw CSI $h \in \mathbb{C}^8$** | **Arm A-coherent (raw)** | On reliable anchor chart ($|h_a| \ge \varepsilon_{\text{anchor}}$), expose $(|h_a|^2, \{\operatorname{Re}(h_j\overline{h_a}), \operatorname{Im}(h_j\overline{h_a})\}_{j \neq a})$ ($2d - 1 = 15$ real scalars/window; optionally choose deterministic argmax anchor $a = \arg\max_j |h_j|$ and pass anchor index). | **Exact global $U(1)$** (preserves raw amplitude; zero signal handled via explicit norm/validity flag). |
| **Raw CSI $h \in \mathbb{C}^8$** | **Arm B-coherent (raw)** | With ordered real simplex heads $p_1, p_2 \in \Delta^7$, compute $z_k = p_k^\top h$ and expose $(|z_1|^2, |z_2|^2, \operatorname{Re}(z_1\overline{z_2}), \operatorname{Im}(z_1\overline{z_2}))$ (4 real scalars/window). | **Exact $U(1)$ on projected $P h \in \mathbb{C}^2$**; raw fiber $h' = c h + k$ ($|c|=1, k \in \ker_{\mathbb{C}} P$). Signed $\operatorname{Im} J$ carries orientation; both powers handle either head vanishing. |

*(Note on cross-window scale/phase: because `q_old` and `q_safe` in the 34-byte packet are independently U3-normalized, recovering calibrated raw amplitude requires passing $|h_a|$ per window, and recovering raw inter-window coherent phase requires the relative anchor phase $\arg(h_{\mathrm{safe}, a} \overline{h_{\mathrm{old}, a}})$; neither is encoded in `alpha_safe` or `mode`.)*

### 3.2 Mandatory Implementation Guardrails (Grounded in Concrete Repo Records)

1. **Per-window validity & fallback handling:** `compute_u3_quotient` returns zeros and `valid=False` when $h_a = 0$, $|h_a| < \varepsilon_{\text{anchor}}$ (strict inequality; equality passes), or any entry/quotient is nonfinite. In `research/stage10/qwen/blind_inputs/train_atomic.jsonl:15`, record `train_atomic_0014` carries `flags_0 = 0x61` (`valid_old=1`, `valid_new=0`, `fallback_used=1`, `low_anchor_flag=1`) with a valid old window and an identical fallback safe block. Stage 13 must therefore gate streams per window using `(valid_old, valid_new, fallback_used, low_anchor_flag)` rather than discarding both windows on `low_anchor_flag`, and must pass an explicit validity bit so missing data is never conflated with a physical zero channel.
2. **Never force or re-anchor slot 0 on decoded packets:** In `research/stage12_pilot/locked_challenge_set/challenge_set.jsonl:7` (mode-permutation symmetry test generated by `research/stage12_pilot/challenge_set.py:773`), the unit anchor is permuted from slot `0` to slot `1` (old slot 0 is $12/32$, safe slot 0 is $(-52 + 12i)/32$). Re-dividing by slot 0 or pinning slot 0 to $1$ corrupts valid permuted packets. Stage 13 packet arms must consume stored coordinates verbatim.
3. **Separate raw-noise and codec-quantization error budgets:**
   - Raw additive perturbation $e$ with $|e_a| < |h_a|$ perturbs U3 quotients by
     $$|\Delta q_j| \le \frac{|e_j| + |q_j|\,|e_a|}{|h_a| - |e_a|}.$$
   - Separately, in the non-clipping regime ($|\operatorname{Re} q_j|, |\operatorname{Im} q_j| \le 127/32$), `quantize_complex8` introduces per-coordinate error at most $\delta = \sqrt{(1/64)^2 + (1/64)^2} = \sqrt{2}/64$. For any simplex head $p_k \in \Delta^7$, $|\Delta z_k| \le \delta$, and for $J = z_1 \overline{z_2}$,
     $$|\Delta J| \le \delta (|z_1| + |z_2|) + \delta^2.$$
   - Clipping removes the uniform bound (an endpoint code $\pm 127$ cannot reveal clipping magnitude), and near-zero $|z_k|$ destabilizes extracted phase angles even when $J$ itself is accurate.
4. **End-to-end orientation acceptance test:** Include matched conjugate packet pairs $(q, \overline{q})$ with identical prompt text, flags, and decoded per-mode powers $|q_j|^2$, and opposite ground-truth labels determined by a signed coherent margin (e.g., on basis heads with $z_1 = 1, z_2 = \pm i$, $J = z_1 \overline{z_2}$ gives $\operatorname{Im} J = \mp 1$). Any conjugation-blind or power-only interface is mathematically forced to $50\%$ on such matched pairs.

---

## 4. Lean 4.36.0 Formalization Index

All core theorems and sharp boundaries above are machine-formalized in `research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean` (`namespace Stage12Math.C5`), targeting Lean `4.36.0`, pinned `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `-DwarningAsError=true`, and strict 3-axiom whitelist `{propext, Classical.choice, Quot.sound}`:

1. `diagGram_phaseRotate_invariant` — Exact expansion and per-mode $U(1)^d$ phase invariance of $\langle W_\theta q_1, W_\theta q_2 \rangle$ and $\|W_\theta q\|_2^2$.
2. `diagGram_eq_iff_coordU1Equiv` — Exact 4-way equivalence: indexed Gram equality $\iff$ energy equality $\iff$ equal mode powers $\iff$ `CoordU1Equiv`.
3. `gram_factoring_readout_phase_blind` — Deterministic constancy of any Gram-factoring downstream readout on every $U(1)^d$ phase orbit.
4. `crossWindowGram_eq_iff_mode_products` — Exact characterization of inter-window cross-Gram via $\overline{w_{\mathrm{old}, j}} w_{\mathrm{safe}, j}$ and invariance under common per-mode phase rotations.
5. `matrixGram_eq_iff_normal_matrix_eq` — General $m \times d$ matrix Gram equality $\iff A^\dagger A = (A')^\dagger A'$.
6. `entrywise_phase_blind_iff_row_support_le_one` — Exact boundary: a fixed $m \times d$ matrix is Gram-invariant under all independent entrywise phase rotations iff every row has at most one nonzero entry.
7. `coherent_scaling_and_u1_invariance` — Exact complex scaling of $B_w, I_w, J_w$, global $U(1)$ invariance, and minimality of quadratic degree (every $U(1)$-invariant additive/real-linear functional vanishes).
8. `self_and_real_probe_conjugation_blind` — Conjugation invariance of $I_w(u, u)$ ($u \in \mathbb{C}^d$) and real-probe $I_w(u, v)$ ($u, v \in \mathbb{R}^d$), plus explicit $d \ge 2$ chiral witness $(1, i)$ vs. $(1, -i)$.
9. `self_and_real_probe_exact_o2_quotient` — Exact $O(2) = U(1) \rtimes \mathbb{Z}_2$ quotient classification for both full self-probe and full real-probe intensity families.
10. `symQuad_breaks_conjugation` — Single-probe conjugation separation by non-Hermitian symmetric $u^\top W u$ ($|Q|^2 = 1$ vs. $9$).
11. `mixed_probe_polarization_recovery` — Exact polarization identities recovering $\operatorname{Re}(\overline{w_a} w_b)$ and $\operatorname{Im}(\overline{w_a} w_b)$ from four real $I_w$ probes for $a \neq b$.
12. `all_complex_intensity_eq_iff_globalU1Equiv` — Anchor-free exact $U(1)$ quotient completeness of $\{I_w(u, v) : u, v \in \mathbb{C}^d\}$ for all $d$ and all $w, w' \in \mathbb{C}^d$.
13. `star_intensity_and_u3_quotient_recovery` — Exact recovery of $\overline{w_a} w_j$, `U3` quotient $w_j / w_a$, and $w \bmod U(1)$ from the $3d - 2$ anchor-$a$ star probes on $w_a \neq 0$, plus exact $\mathbb{C}^\times$ (`U3`) vs. $U(1)$ distinction.
14. `edge_graph_identifiability_and_zero_anchor_breakdown` — Support-graph pairwise reachability iff global $U(1)$ identifiability, plus exact zero-anchor breakdown at $d \ge 3$ and vacuous sufficiency at $d \le 2$.
15. `fixed_intensity_chart_lower_bound` — Sharp lower bound `3 * d ≤ m + 2` for any $m$ fixed complex linear forms whose squared moduli separate $U_a / U(1)$.
16. `crossCoherent_basis_and_simplex_complete` — Real-basis $2d - 1$ scalar $J_w$ recovery on $w_a \neq 0$ and anchor-free $U(1)$-completeness of `simplexCross` across all real simplex pairs.
17. `fixed_dual_simplex_heads_projected_fiber_and_collision` — Exact projected $U(1)$ fiber, conjugation-breaking iff $\operatorname{Im} J \neq 0$, universal kernel collision for any fixed dual real heads in $d \ge 3$, and concrete equal-mode-power counterexample $(1, 1, i)$ vs. $(1, 1, -i)$.

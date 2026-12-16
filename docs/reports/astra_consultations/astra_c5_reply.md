**Conjecture 5 is proven for the indexed observable families. The proposed completeness claim for one fixed pair of Stage 13 heads is false.** The three exact equivalence classes are coordinatewise \(U(1)^d\) for diagonal output Grams, \(O(2)\) for the full self-intensity or real-probe intensity family, and global \(U(1)\) for the full complex-probe intensity family.

Two counts are sharp. On the chart \(w_a\ne0\) with unknown amplitude, **\(3d-2\) fixed scalar intensity probes are necessary and sufficient**, even allowing arbitrary dense complex probes. With a complex correlator as a primitive, **\(2d-1\) continuous real output scalars are necessary and sufficient** on the same chart. At the packet dimension \(d=8\), these counts are 22 and 15. The existing packet offers a third option: read its already gauge-fixed complex coordinates directly.

## 1. Diagonal Gram blindness

**1.1 — PROVEN in every dimension.** Write \(D_w q=w\odot q\). With the stated convention,
\[
\langle D_wq_1,D_wq_2\rangle
=\sum_j |w_j|^2\,\overline{q_{1,j}}q_{2,j}.
\]
This proves phase invariance. Equality of all indexed Grams implies equality of all energies by setting \(q_1=q_2\). Testing energies on \(e_j\) recovers every \(|w_j|^2\), which reconstructs every Gram. For the orbit characterization take \(u_j=w'_j/w_j\) where \(w_j\ne0\), and \(u_j=1\) elsewhere. Equal powers imply equal supports and \(|u_j|=1\). Taking an argument at each coordinate gives the real-angle formulation.

For \(d=0\) there is one vector and one orbit. At zero coordinates the rotating phase is arbitrary and acts trivially. **Indexed** matters throughout this audit. If one discards the query labels and keeps only the set of possible complex Gram values, every nonzero \(W\) already has range \(\mathbb C\).

**1.2a — SHARPENED for non-diagonal operators.** For fixed input and output dimensions,
\[
G_A=G_{A'}\quad\Longleftrightarrow\quad A^\dagger A=A'^\dagger A'
\quad\Longleftrightarrow\quad A'=UA\ \text{for some }U\in U(m).
\]
The first equivalence follows by basis tests. For the second, \(Ax\mapsto A'x\) is a well-defined isometry between the ranges. Their orthogonal complements have equal dimension, so the isometry extends to a unitary, including at deficient rank.

The observable off-diagonal entry is the **sum** \(\sum_r\overline{A_{rj}}A_{rk}\). Within-row phases can affect this sum, and contributions from different rows can cancel. Your two matrices give \(G(e_0,e_1)=1\) and \(-1\). A sharper boundary is worth formalizing: a fixed matrix is Gram-invariant under **every** independent entry rotation iff each row has at most one nonzero entry. For necessity, flip the sign of \(A_{rj}\) in a row also containing \(A_{rk}\ne0\). The \((j,k)\) entry changes by \(-2\overline{A_{rj}}A_{rk}\). This lemma and the \(A^\dagger A\) identity give the most relevant Lean boundary for C5.

**1.2b — SHARPENED for inter-window Grams.** Their complete indexed data are exactly
\[
t_j=\overline{w_{\rm old,j}}\,w_{\rm safe,j}.
\]
Its phase is the inter-window phase difference modulo \(2\pi\) wherever both entries are nonzero. A zero product has no phase. Common coordinatewise rotations preserve every \(t_j\), so the two unknown windows’ individual phase profiles are unidentifiable. There is still useful slope information: \(\arg t_k-\arg t_j\) measures the **change** in their inter-mode phase increment. A known coherent old window would also provide a reference for the safe window on their common support. Cross-products alone do not separate the two magnitudes. Adding both self-Grams gives, at each mode, the full two-window pair up to one common phase.

**1.2c — SHARPENED for mutual information.** For \(M=(|w_j|)_j\) and a measurable feature \(F=f(M)\),
\[
I(F;\Theta\mid M)=0.
\]
Independent measurement randomness gives the same conclusion under the Markov condition \(\Theta\to M\to F\). Independence \(M\perp\Theta\) suffices for unconditional zero. For a counterexample, give \(w=(1,1)\) and \(w=(1,2i)\) equal probability. The second coordinate’s power determines which relative phase occurred, yielding one bit. The distribution-free impossibility is that a Gram-factoring feature is constant on each coordinate-phase orbit. Flags, prompts, or query choices carrying other information require their own conditioning assumptions.

There is an implementation-level counterexample even with **fixed raw magnitudes**. The codec rounds real and imaginary parts separately. Valid quotients \((1,1)\) and \((1,e^{i\pi/4})\) have identical pre-quantization magnitudes. Their decoded second-mode powers are \(1\) and \(2(23/32)^2=529/512\). Thus the exact factorization is through **decoded** magnitudes for the ideal decoded-energy calculation. Applying it to pre-quantization magnitudes, or asserting bitwise invariance of the Stage 11 FP32 complex multiply and sum, would overstate the theorem. Symmetric rounding and clipping do preserve conjugation. [Quantization contract](../../../research/stage10/common/contracts.py#L279) · [Stage 11 kernel](../../../research/stage11_pilot/bridge_v11.py#L233)

## 2. Coherent observables and their exact quotients

**2.1 — PROVEN.** \(B_w\) is conjugate-linear in \(u\), linear in \(v\), and linear in \(w\). Consequently
\[
B_{cw}=cB_w,\qquad I_{cw}=|c|^2I_w,\qquad J_{cw}=|c|^2J_w.
\]
Both quadratic observables have the claimed global \(U(1)\) invariance. Degree two is also minimal in one precise sense: every phase-invariant real-linear observable of raw \(w\) vanishes, as follows by applying \(c=-1\).

**2.2 — PROVEN, including the exact \(O(2)\) quotient.** Put
\[
H_{jk}=\overline{w_j}w_k,\qquad R_{jk}=\Re H_{jk}.
\]
For a self-probe, the coefficient of \(w_j\) is \(|u_j|^2\). For real probes it is \(u_jv_j\). Both are real, so conjugating \(w\) conjugates \(B\) and preserves \(I\). For any real coefficient vector \(s\), the measured power is \(s^\top R s\). Self-probes already recover \(R_{jj}\) with \(u=e_j\), and \(2R_{jk}\) by subtracting the two diagonal powers from the result at \(u=e_j+e_k\), \(j\ne k\). Thus the nonnegativity of the self-probe coefficients costs no information about \(R\).

Now identify \(w_j\) with \((\Re w_j,\Im w_j)\in\mathbb R^2\). Their real Gram is \(R\). Equal Grams give an isometry of their real spans, extending to one \(O(2)\) transformation of the plane. Every such transformation has the form \(z\mapsto cz\) or \(z\mapsto c\bar z\), \(|c|=1\). This proves both directions of your equivalence, for both full families.

- For \(d=0\) or \(w=0\), the orbit is a singleton. For \(d=1\), equal magnitude already suffices for a global rotation.
- If all entries lie on one real line through the origin, including the all-real case, the two branches give the same \(U(1)\) orbit. At real span dimension two, the \(O(2)\) orbit splits into exactly two distinct \(U(1)\) orbits. Zero entries cause no exception.
- For \(w=(1,i,0,\ldots)\), the first coordinate forces \(c=1\) and the second rules it out. The U3 coordinate at mode 1 is \(+i\) versus \(-i\), with anchor 0. **“Reverses group delay” needs a physical hypothesis.** This example proves reversal of a signed phase increment. Inferring a delay requires frequency ordering and spacing, a phase convention, and an unwrapping or signal-model assumption. Two samples alone leave delay aliases.

**Symmetric \(Q\) — PROVEN with the single-query quantifier qualified.** Take \(u=e_a+e^{i\pi/4}e_b\), so \(Q_w(u)=w_a+i w_b\). For the witness above the two powers are \(0\) and \(4\). One query therefore distinguishes this pair. The **entire** \(Q\) family is \(U(1)\)-complete because every complex coefficient vector has coordinatewise square roots. A single query does not give universal recovery in \(d\ge2\).

**2.3 — PROVEN. The proposed imaginary-part sign is positive.** For \(a\ne b\), put \(s=|w_a|^2+|w_b|^2\). The two mixed probes give
\[
|w_a+w_b|^2=s+2\Re H_{ab},\qquad
|w_a-iw_b|^2=s+2\Im H_{ab}.
\]
The \(-i\) comes from conjugating the **first** probe. Exchanging the two probe roles changes that sign. The diagonal probes give \(|w_a|^2,|w_b|^2\).

These identities recover all \(H_{ab}\) from the full complex intensity family. Conversely, \(H\) determines the intensity of every complex linear form in \(w\). If \(H=H'\) and \(w\ne0\), choose any \(a\) with \(w_a\ne0\). Then \(c=w'_a/w_a\) is unit, and equality of the \(a\)-th rows gives \(w'_j=cw_j\) for all \(j\). If \(w=0\), the diagonal forces \(w'=0\) and \(c=1\) works. Taking \(c=e^{i\phi_0}\) gives the last equivalence. This proof imposes no designated-anchor hypothesis and includes \(d=0\). Merely requiring \(u\ne v\) does not ensure phase sensitivity. What matters is whether the effective coefficients \(\overline{u_j}v_j\) have relative complex phases.

**Zero anchor and graph — PROVEN.** With all vertex powers measured, the support is known. On it define \(c_j=w'_j/w_j\). Equal powers make these numbers unit, and equality of an edge product is exactly \(c_j=c_k\) on a supported edge. Thus the fiber has one freely chosen phase per connected component of \(G[S(w)]\). For nonempty support with \(c\) components the ambiguity *after* quotienting by global phase has \(c-1\) independent phases. Empty support gives the unique zero vector.

Your star counterexample \(e_b+e_c\) versus \(e_b+i e_c\) works for \(d\ge3\). With zero anchor and \(d\le2\), the measured **vertex powers** leave at most one occupied mode, so the intensity star still identifies the orbit. This exception does not transfer to a star storing **only** anchor products: when its anchor is zero, every one of those products vanishes. A further distinction is that a fixed edge graph works on **every possible support** iff it contains every edge. A missing edge fails on the support consisting of its two endpoints.

## 3. Probe counts and minimality

| Measurement model | Uniform guarantee |
|---|---|
| Fixed rank-one intensities, specified \(w_a\ne0\), unknown amplitude | Exactly \(3d-2\) for \(d\ge1\) |
| Fixed intensities, positive anchor magnitude supplied separately | Exactly \(3(d-1)\) additional powers |
| Complex anchor products, \(w_a\ne0\) | Exactly \(2d-1\) continuous real output scalars suffice and are dimension-minimal |
| Adaptive complex intensity probes on that chart | \(2d\) suffice for \(d\ge2\), a strict improvement over the fixed bank for \(d\ge3\) |
| Fixed generic complex intensities, all signals, \(d\ge2\) | \(4d-4\) suffice. Necessity depends on dimension |

**Upper bounds and reconstruction.** The stated \(d+2(d-1)\) intensity star recovers \(t=|w_a|^2\) and \(H_{aj}\). A direct correlator gives \(J_w(e_j,e_j;e_a,e_a)=H_{aj}\), costing one real anchor power and \(d-1\) complex outputs. The two useful reconstructions are
\[
q_j=\frac{H_{aj}}{t}=\frac{w_j}{w_a},
\qquad
\widetilde w_j=\frac{H_{aj}}{\sqrt t}
              =e^{-i\arg w_a}w_j .
\]
The first is invariant under all nonzero complex scalings. The second preserves the amplitude of \(w\) and fixes only its phase. The chart modulo \(U(1)\) is homeomorphic via these anchor products to \((0,\infty)\times\mathbb C^{d-1}\), an open set of real dimension \(2d-1\). Invariance of dimension gives the continuous-output lower bound. It is a statement about a continuum of signals and the number of real outputs, with no implication that an intensity receiver can implement a complex correlator in one power measurement.

**Why \(3d-2\) is necessary even for dense fixed probes.** Let \(L_1,\ldots,L_m\) be arbitrary fixed complex linear forms, measured as \(|L_k(w)|^2\). Every such form is realizable by \(B_w\). Set \(V=\{h:h_a=0\}\). The restrictions \(L_k|_V\) must span \(V^*\), since otherwise \(e_a\) and \(e_a+h\) collide for some nonzero common null vector \(h\in V\). Select \(d-1\) forms with independent restrictions. There exists \(x\) with \(x_a=1\) annihilated by all the selected forms, by solving the resulting invertible system on \(V\).

For the remaining forms impose the real-linear equations
\[
\Re\!\left(\overline{L_k(x)}L_k(h)\right)=0.
\]
If \(m\le3d-3\), there are at most \(2d-2\) equations on \(2d\) real unknowns. Their kernel contains \(ix\) and has dimension at least two. Choose \(h\notin\mathbb R\,ix\) in it. For sufficiently small \(s>0\), both \(x+sh\) and \(x-sh\) retain a nonzero anchor, and every measured power agrees because its difference is \(4s\Re(\overline{L_k(x)}L_k(h))\). If the two signals differed by a unit scalar \(c\), then \(c=-1\) would force \(x=0\), and otherwise \((c-1)/(c+1)\in i\mathbb R\) would force \(h\in\mathbb R\,ix\). This contradiction proves the lower bound on the whole chart. With a separately known anchor magnitude one can choose its positive gauge, giving the affine problem in \(d-1\) complex unknowns. [Gao–Sun–Wang–Xu, Theorem 3.2](https://arxiv.org/html/1608.06117#S3.Thmtheorem2)

**Two circles and adaptivity.** With anchor \(1\), leaf values \(0\) and \(-1-i\) both produce mixed powers \((1,1)\). Dropping every leaf power therefore fails for that fixed design. It does give a finite candidate list: after measuring the anchor and both mixed powers per leaf, each leaf has at most two circle intersections. One **adaptively chosen** final intensity separates the list. For each pair of distinct gauge-fixed candidates, the bad choices of linear form are the zero set of a nonzero real polynomial. A finite union of such sets cannot exhaust the query space. This proves the \(2d\) upper bound in exact arithmetic, without asserting adaptive optimality or stable separation under noise.

For the all-signal problem, \(4d-4\) is a generic fixed-frame sufficiency theorem. A concrete frame of 11 vectors in \(\mathbb C^4\) has global injectivity, disproving universal necessity of 12. Dimension one needs one power. [Conca–Edidin–Hering–Vinzant](https://arxiv.org/abs/1312.0158) · [Vinzant’s 11-vector example](https://arxiv.org/abs/1502.04656)

## 4. What two real simplex heads can identify

**Single-head conjugation blindness — PROVEN. Fixed dual-head \(U(1)\)-completeness — FALSIFIED in general.** Let \(P\) have real simplex rows \(p_1^\top,p_2^\top\), and \(z=Pw\). Conjugation sends \(z\) to \(\bar z\), so
\[
J=z_1\overline{z_2}\longmapsto\overline J .
\]
An ordered pair distinguishes \(w\) from \(\bar w\) **exactly when \(\Im J\ne0\)**. Coincident heads, a zero projection, or collinear projected complex values give \(\Im J=0\). Head ordering fixes the sign.

If the two coherent powers and complex \(J\) are all retained, the observed object is \(zz^\dagger\). Its exact fiber on raw signals is
\[
F_P(w')=F_P(w)
\quad\Longleftrightarrow\quad
Pw'=cPw\text{ for some }|c|=1
\quad\Longleftrightarrow\quad
w'=cw+k,\quad k\in\ker_{\mathbb C}P.
\]
Thus global phase is the exact ambiguity **of the projected vector**. It is the exact ambiguity of every input vector iff \(P\) has full column rank. Two independent rows can achieve this for \(d=2\). For \(d>2\) every fixed pair has an invisible subspace. Even retaining all individual powers can leave a conjugate collision: take \(p_1=e_0,p_2=e_1\) and \(w=(1,1,i)\) versus \((1,1,-i)\). If only \(J\) is read, even \((1,1)\) and \((2,\tfrac12)\) give the same result with basis heads.

**All ordered simplex pairs — PROVEN \(U(1)\)-complete.** Simplex vertices recover every \(w_j\overline{w_k}\), including powers on the diagonal. Equality throughout the simplex interior also extends to the vertices by continuity. This is the valid purely real-query completeness theorem. For dynamic heads the fixed-\(P\) comparison applies conditional on the same prompt and heads. If the selector also observes the signal, invariance or completeness must be proved for the composed selector and readout.

## 5. Stage 13 readout specification

The checked implementation places phase erasure at two distinct points. Stage 10 already returns coherent interleaved operator outputs. Stage 11 computes both complex output vectors but feeds the learned maps two `log1p` energies and two flag channels. Stage 12 discards real and imaginary parts at packet decoding. Arm A then reads per-mode powers, while Arm B computes \(\sum_j p_{kj}|\hat q_j|^2\) using two squared, normalized real projection heads with a uniform underflow fallback. In general this energy differs from \(|p_k^\top\hat q|^2\). [Stage 10 operator](../../../research/stage10/common/contracts.py#L402) · [Stage 11 gate input](../../../research/stage11_pilot/bridge_v11.py#L444) · [Stage 12 decoder](../../../research/stage12_pilot/bridge_v12.py#L131) · [Stage 12 arms](../../../research/stage12_pilot/bridge_v12.py#L1135)

| Interface | Recommended readout per usable window | Exact interpretation |
|---|---|---|
| **Arm A-coherent, packet** | Decode all eight \((\Re\hat q_j,\Im\hat q_j)\) pairs in stored order. Feed the old/safe values to their corresponding basis slots. | Complete for the decoded block. A genuine U3 quotient has already removed the raw window’s \(\mathbb C^\times\) scale on its valid chart. |
| **Arm B-coherent, packet** | Use the same two ordered real heads. Compute \(z_k=p_k^\top\hat q\) in FP32 and expose \((\Re z_1,\Im z_1,\Re z_2,\Im z_2)\). Retain the existing weighted energies if the arm must also answer the original power tasks. | Direct \(B\) exposes signed phase in the stored gauge and preserves the decoded amplitude units. At fixed heads the fiber on decoded inputs is \(P\hat q'=P\hat q\), intersected with the admissible packet domain. |
| **Arm A-coherent, raw CSI** | Use \((|h_a|^2,\{h_j\overline{h_a}\}_{j\ne a})\) on a reliable anchor chart. A deterministic largest-magnitude anchor with its index is an option when the full raw vector is available. | Complete up to \(U(1)\), retaining raw amplitude. A zero signal needs its own case. |
| **Arm B-coherent, raw CSI** | Compute \(z_k=p_k^\top h\). Expose \((|z_1|^2,|z_2|^2,\Re J,\Im J)\) per window. Both powers handle either head vanishing. | Complete up to \(U(1)\) on \(Ph\), with the input fiber above. Signed \(\Im J\) supplies the orientation channel. |

For separately quotient-normalized old and safe windows, direct complex readout is already invariant to the underlying independent raw global phases. It preserves the scale **present in the packet**. Recovering calibrated raw amplitude would require an additional scale such as \(|h_a|\) per window. Recovering a raw inter-window coherent product would also require the relative anchor phase. The packet’s quantized `alpha_safe` and mode byte do not supply these quantities. [Packet layout](../../../research/stage10/common/contracts.py#L6)

Three implementation details affect the validity of this specification.

1. **Respect validity and fallback per window.** `compute_u3_quotient` returns zeros and `False` on a zero anchor, magnitude strictly below the default \(10^{-3}\), nonfinite input, or nonfinite quotient. Equality at the threshold passes the magnitude check. The packet carries `valid_old`, `valid_new`, `fallback_used`, and one aggregate `low_anchor_flag`. Preserve a valid old window on documented fallback, mask an unusable stream with an explicit validity indicator, and distinguish missing data from a physical zero. A frozen record with flag byte `0x61` has a valid old block and an identical safe fallback block. [U3 implementation](../../../research/stage10/common/contracts.py#L229) · [Fallback protocol](../../../research/stage10/qwen/blind_inputs/PROTOCOL_SPEC.md#L21) · [Actual low-anchor record](../../../research/stage10/qwen/blind_inputs/train_atomic.jsonl#L15)
2. **Use the stored coordinates without re-anchoring.** The packer accepts supplied blocks independently of their flags. A frozen symmetry challenge moves the unit coordinate to slot 1. Its old slot 0 is \(12/32\), and its safe slot 0 is \((-52+12i)/32\). Forcing slot 0 to one, dividing by it, or silently dropping it would corrupt this legitimate input. [Frozen challenge row](../../../research/stage12_pilot/locked_challenge_set/challenge_set.jsonl#L7) · [Permutation code](../../../research/stage12_pilot/challenge_set.py#L773)
3. **Specify noise and quantization separately.** For raw perturbation \(e\) with \(|e_a|<|h_a|\),
   \[
   |\Delta q_j|\le\frac{|e_j|+|q_j||e_a|}{|h_a|-|e_a|}.
   \]
   Separately, without clipping, the codec contributes at most \(\delta=\sqrt2/64\) per complex coordinate. For a fixed simplex head, \(|\Delta z_k|\le\delta\), and for its cross-product,
   \[
   |\Delta J|\le \delta(|z_1|+|z_2|)+\delta^2.
   \]
   Clipping removes the uniform error bound relative to the original input. An endpoint code alone cannot tell whether clipping occurred. Near-zero projected amplitudes also make a phase angle unstable even when \(J\) itself is accurately represented. [Codec and frozen scale](../../../research/stage10/common/contracts.py#L35)

For acceptance, use a matched conjugate packet pair with identical prompts, flags, and decoded per-mode powers, and opposite labels defined by a signed coherent target with a nonzero margin. For example, on basis heads \(z_1=1,z_2=\pm i\), the declared \(J=z_1\bar z_2\) convention gives \(\Im J=\mp1\). This checks the orientation sign end to end. The existing quantized power tasks can test compatibility but cannot establish that the model uses signed phase. [Stage 12 target evaluator](../../../research/stage12_pilot/challenge_set.py#L166)

## 6. Recommended Lean theorem list

Use `namespace Stage12Math.C5`, `Vec d := Fin d → ℂ`, an explicit finite Hermitian sum, and `power x := ∑ j, Complex.normSq (x j)`. The ordinary norm on the bare function type is a sup norm. Using it for the displayed Euclidean energy identity would formalize the wrong statement. Define `pair w a b := star (w a) * w b` and `Global w w' := ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ j, w' j = c * w j`.

| Proposed declarations | Precise target |
|---|---|
| `diagGram_expand`, `diagPower_basis`, `diagGram_eq_iff_modePower_eq`, `diagPower_eq_iff_modePower_eq` | Expansion and the two separate indexed equivalences, all \(d\). |
| `modePower_eq_iff_coordinateUnit`, `coordinateUnit_iff_angles` | Coordinate powers agree iff there is a coordinatewise unit multiplier, then iff there is a real-angle multiplier. Handle zero coordinates explicitly. |
| `crossWindowGram_eq_iff_products_eq`, `matrixGram_eq_iff_conjTranspose_mul_eq`, `entryPhaseBlind_iff_rowSupport_le_one` | The inter-window and general-matrix boundaries from §1. |
| `B_smul`, `intensity_smul`, `crossCoherent_smul`, `selfIntensity_conj`, `realProbeIntensity_conj` | State scaling first for arbitrary \(c\), then derive unit invariance and conjugation identities. |
| `selfIntensity_eq_iff_realPair_eq`, `realProbeIntensity_eq_iff_realPair_eq`, `realPair_eq_iff_global_or_conj` | The exact \(O(2)\) classification. A direct algebraic proof can choose \(w_a\ne0\), set \(z_j=\bar w_a w_j\), recover every \(\Re z_j\) and every \(\Im z_j\Im z_k\), then propagate one common sign from any nonzero imaginary component. Split off the all-zero and all-real cases. |
| `mixedIntensity_re`, `mixedIntensity_im`, `pair_eq_iff_global`, `allIntensity_eq_iff_global`, `global_iff_exists_angle` | Require `a ≠ b` only in the two mixed-probe formulas. The recovery equivalences are anchor-free. Add the `Fin 2` conjugate witness as a sign regression. |
| `starIntensity_separates_on_chart`, `anchorProduct_div_power`, `u3_eq_iff_nonzero_smul`, `anchorPower_and_u3_eq_iff_global` | Distinguish the U3 scale quotient from the phase quotient. Put the nonzero-anchor hypotheses at the divisions. |
| `edgeData_eq_iff_componentPhase`, `edgeData_identifies_iff_support_pairwise_reachable` | Quantify phases on the support subtype. Pairwise reachability there handles empty and singleton support without a special graph-connectivity convention. |
| `fixedIntensity_chart_lower_bound` | For `a : Fin d` and fixed `L : Fin m → (Vec d →ₗ[ℂ] ℂ)`, if equality of their powers for every two chart inputs implies `Global`, conclude `3*d ≤ m+2`. Combine with the explicit star for sharpness. |
| `projectedGram_eq_iff_projectedGlobal`, `simplexCross_all_eq_iff_global`, `twoHeads_kernel_collision` | Prove projected classification for a fixed map, full-family recovery using simplex vertices, and a collision for a map with nontrivial kernel. These are separate quantifiers. |

I would formalize deterministic factorization as the C5 corollary for arbitrary downstream features. The conditional-MI result then has an explicit measurable hypothesis and can be stated separately.

I verified the repository’s CI pin to Lean `4.36.0` and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The auditor names `C5_PhaseBlindCoherentLift.lean` and requires an axiom report for each public theorem. The target source and a standalone copy of the cited architectural audit sections were absent from this checkout. The results above are mathematical proofs and a proposed formalization, without a Lean compilation claim. [Version pins and C5 target](../../../scripts/ci/stage12_math_lean_audit.py#L14) · [Axiom audit](../../../scripts/ci/stage12_math_lean_audit.py#L205)
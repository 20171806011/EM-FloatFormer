import R304S79.Structure
import R304S79.Entropy
import R304S79.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# R304 S79 — Global Partition Bound `Ω ≤ 1`, Equality Classification, and One-Shot Converse

Faithful Lean 4.36.0 formalization of `supplements/79.md` (§1.2, §2.1–§2.4):
- `CertificateBridge`: finite 17,782-key & 7×7 bilinear certificate interface (anti-vacuous, `SPEC.md` §4.0)
- `extremal_scc_impossible`: rules out any strongly connected non-P/A counterexample with `Ω ≥ 1`
- `omega_le_one`: global finite-graph inequality `Ω(G) ≤ 1` for arbitrary unequal bank lengths
- `scc_eq_one_is_PA`: SCC equality rigidity deduced directly from `omega_le_one` and `extremal_scc_impossible`
- `omega_eq_one_iff_PA`: `Ω(G) = 1 ↔ IsPADecomp G`
- `CodingScheme` and `one_shot_converse_and_kl_decomposition`: exact Section 1.2 KL/partition identity and
  `max (D0 - d) D2 ≥ γ_*`.
-/

namespace R304S79.MainTheorem

open scoped BigOperators
open R304S79.Structure
open R304S79.Entropy
open R304S79.Bounds

section CertificateBridgeAndMain

/-- Merge truth bit `b : Bool` at vertex `v` with external assignment `z_ext` on `{j // j ≠ v}`. -/
def mergeVertex {G : TwoBankGraph} (v : G.Vertex) (b : Bool)
    (z_ext : { j : G.Vertex // j ≠ v } → Bool) : G.Assign :=
  fun j => if h : j = v then b else z_ext ⟨j, h⟩

private lemma vertexAssignEquiv_left {G : TwoBankGraph} (v : G.Vertex) (z : G.Assign) :
    mergeVertex v (z v) (fun ⟨j, _⟩ => z j) = z := by
  ext j
  by_cases h : j = v
  · subst h; simp [mergeVertex]
  · simp [mergeVertex, h]

/-- Equivalence splitting `G.Assign` at vertex `v` into `(z v, z_ext)`. -/
def vertexAssignEquiv (G : TwoBankGraph) (v : G.Vertex) :
    G.Assign ≃ Bool × ({ j : G.Vertex // j ≠ v } → Bool) where
  toFun := fun z => (z v, fun ⟨j, _⟩ => z j)
  invFun := fun p => mergeVertex v p.1 p.2
  left_inv := vertexAssignEquiv_left v
  right_inv := fun ⟨b, z_ext⟩ => by
    ext
    · simp [mergeVertex]
    · rename_i j
      simp [mergeVertex, j.2]

/-- Finite certificate bridge connecting the 17,782-key enumeration and 7 × 7 bilinear tables
to an extremal SCC non-P/A graph (`SPEC.md` §4.0(3)). -/
structure CertificateBridge (enc : CrossingEnclosure) where
  α_ent : ℝ
  β_ent : ℝ
  ε_cert : ℝ
  gA_coeff : ℝ
  gB_coeff : ℝ
  hα_nonneg : 0 ≤ α_ent
  hα_le_β : α_ent ≤ β_ent
  hε_neg : ε_cert < 0
  hgA_nonneg : 0 ≤ gA_coeff
  hgB_nonneg : 0 ≤ gB_coeff
  LocalKey : Type
  keyOf : (G : TwoBankGraph) → G.Vertex → LocalKey
  LocalWord : LocalKey → Type
  M_key : LocalKey → ℕ
  hM_key : ∀ k : LocalKey, M_key k = 0 ∨ M_key k = 1 ∨ M_key k = 4
  a0 : LocalKey → ℝ
  b0 : LocalKey → ℝ
  a1 : LocalKey → ℝ
  b1 : LocalKey → ℝ
  ha0 : ∀ k, 0 ≤ a0 k
  hb0 : ∀ k, 0 ≤ b0 k
  ha1 : ∀ k, 0 ≤ a1 k
  hb1 : ∀ k, 0 ≤ b1 k
  τ_coeff : ∀ {k : LocalKey}, LocalWord k → ℝ
  hτ_pos : ∀ {k : LocalKey} (w : LocalWord k), 0 < τ_coeff w
  V0 : ∀ {k : LocalKey}, LocalWord k → ℝ
  V1 : ∀ {k : LocalKey}, LocalWord k → ℝ
  C_pos : ∀ {k : LocalKey}, LocalWord k → ℝ
  C_neg : ∀ {k : LocalKey}, LocalWord k → ℝ
  C_fn : ∀ {k : LocalKey}, LocalWord k → ℤ → ℝ
  F_key : ∀ {k : LocalKey}, LocalWord k → ℤ → ℝ
  hF_key_def : ∀ {k : LocalKey} (w : LocalWord k) (t : ℤ),
    F_key w t =
      F_tail (V0 w) (V1 w) (a0 k) (b0 k) (a1 k) (b1 k) (τ_coeff w) enc.r (C_fn w) t
  /-- Finite integer check `|t| ≤ M_key k` on each key and local word. -/
  key_local_finite_ok : ∀ {k : LocalKey} (w : LocalWord k) (t : ℤ),
    Int.natAbs t ≤ M_key k → F_key w t / (1 + τ_coeff w * enc.r ^ t) ≤ ε_cert
  /-- Two tail inequalities verified at `M_key = 4`. -/
  key_tail_ok : ∀ {k : LocalKey} (w : LocalWord k), M_key k = 4 →
    V0 w + C_pos w - 4 * a0 k + τ_coeff w * a1 k * (enc.r ^ 5 / (1 - enc.r)) ≤ ε_cert ∧
    V1 w + C_neg w - 4 * a1 k + (τ_coeff w)⁻¹ * a0 k * (enc.r ^ 5 / (1 - enc.r)) ≤ ε_cert
  /-- 7-node decreasing grid anchored to `enc.R_H` (`bounds.md` §2–§3.1). -/
  grid7 : Fin 7 → ℝ
  hgrid0 : grid7 0 = 1
  hgrid1 : grid7 1 = enc.R_H ^ (-2 : ℤ) / (1 + enc.R_H ^ (-2 : ℤ))
  hgrid5 : grid7 5 = enc.R_H ^ 2 / (1 + enc.R_H ^ 2)
  hgrid6 : grid7 6 = 0
  hgrid_mono : ∀ i : Fin 6, grid7 i.succ ≤ grid7 i.castSucc
  /-- 2-site conditional slots forming `C_fn w t` (`bounds.md` §2, §3.1). -/
  SlotIdx : ∀ {k : LocalKey}, LocalWord k → Type
  instFintypeSlot : ∀ {k : LocalKey} (w : LocalWord k), Fintype (SlotIdx w)
  slotA : ∀ {k : LocalKey} {w : LocalWord k}, SlotIdx w → Bool → Bool
  slotB : ∀ {k : LocalKey} {w : LocalWord k}, SlotIdx w → Bool → Bool
  slotS : ∀ {k : LocalKey} {w : LocalWord k}, SlotIdx w → Bool
  slotShift : ∀ {k : LocalKey} {w : LocalWord k}, SlotIdx w → ℤ
  hslotShift : ∀ {k : LocalKey} {w : LocalWord k} (e : SlotIdx w),
    -2 ≤ slotShift e ∧ slotShift e ≤ 2
  slotU : ∀ {k : LocalKey} {w : LocalWord k}, SlotIdx w → ℝ → ℝ
  hslotU_PL : ∀ {k : LocalKey} {w : LocalWord k} (e : SlotIdx w),
    PiecewiseLinearOn7 grid7 (slotU e)
  hslot_tau : ∀ {k : LocalKey} {w : LocalWord k} (e : SlotIdx w) (t : ℤ),
    τ_coeff w * enc.r ^ t =
      (K_pair enc.q enc.r (slotA e) (slotB e) true (slotS e) /
       K_pair enc.q enc.r (slotA e) (slotB e) false (slotS e)) *
      enc.r ^ (t + slotShift e)
  hC_fn_def : ∀ {k : LocalKey} (w : LocalWord k) (t : ℤ),
    C_fn w t =
      ∑ e : SlotIdx w,
        slotU e (p_of_int enc.r (t + slotShift e)) /
        D_AB enc.q enc.r (slotA e) (slotB e) (slotS e) (p_of_int enc.r (t + slotShift e))
  hC_pos_def : ∀ {k : LocalKey} (w : LocalWord k),
    C_pos w = ∑ e : SlotIdx w, slotU e 0 / D_AB enc.q enc.r (slotA e) (slotB e) (slotS e) 0
  hC_neg_def : ∀ {k : LocalKey} (w : LocalWord k),
    C_neg w = ∑ e : SlotIdx w, slotU e 1 / D_AB enc.q enc.r (slotA e) (slotB e) (slotS e) 1
  U_AB0 : Fin 11 → ℝ → ℝ
  U_AB1 : Fin 11 → ℝ → ℝ
  U_BA0 : Fin 11 → ℝ → ℝ
  U_BA1 : Fin 11 → ℝ → ℝ
  hPL0 : ∀ m : Fin 11, PiecewiseLinearOn7 grid7 (U_AB0 m)
  hPL1 : ∀ m : Fin 11, PiecewiseLinearOn7 grid7 (U_AB1 m)
  hPL2 : ∀ m : Fin 11, PiecewiseLinearOn7 grid7 (U_BA0 m)
  hPL3 : ∀ m : Fin 11, PiecewiseLinearOn7 grid7 (U_BA1 m)
  /-- 7 × 7 grid node nonnegativity for all 11 ordered role/truth-table pairs. -/
  bilinear_nodes_nonneg : ∀ (m : Fin 11) (i j : Fin 7),
    0 ≤ (1 - grid7 j) * U_AB0 m (grid7 i) + grid7 j * U_AB1 m (grid7 i) +
        (1 - grid7 i) * U_BA0 m (grid7 j) + grid7 i * U_BA1 m (grid7 j)
  /-- Structural/assignment bridge for an admissible SCC non-P/A graph `(G, v)`:
  ties the 3-order entropy upper bound, zero-sum edge charges, rewrite expectations,
  bilinear 2-site expectations, and `G_A / G_B` counts to `F_key w t / (1 + τ r^t)`. -/
  key_assignment_bridge :
    ∀ (G : TwoBankGraph),
      IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G → ExtremalRewriteBound enc G →
      ∃ (L : G.Vertex → G.Assign → ℝ)
        (rewTerm : G.Vertex → G.Assign → ℝ)
        (zeroSum : G.Vertex → G.Assign → ℝ)
        (bilinTerm : G.Vertex → G.Assign → ℝ)
        (EIdx : Type) (_ : Fintype EIdx)
        (ew : EIdx → ℝ) (em : EIdx → Fin 11) (ep ew_p : EIdx → ℝ),
        ((1 + β_ent) * ∑ z : G.Assign, -gibbsLaw enc G z * Real.log (gibbsLaw enc G z) ≤
          ∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * L v z) ∧
        (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * rewTerm v z ≤ 0) ∧
        (∀ z : G.Assign, ∑ v : G.Vertex, zeroSum v z = 0) ∧
        (∀ e : EIdx, 0 ≤ ew e ∧ 0 ≤ ep e ∧ ep e ≤ 1 ∧ 0 ≤ ew_p e ∧ ew_p e ≤ 1) ∧
        (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * bilinTerm v z =
          ∑ e : EIdx, ew e *
            ((1 - ew_p e) * U_AB0 (em e) (ep e) + ew_p e * U_AB1 (em e) (ep e) +
             (1 - ep e) * U_BA0 (em e) (ew_p e) + ep e * U_BA1 (em e) (ew_p e))) ∧
        (∀ (v : G.Vertex) (z_ext : { j : G.Vertex // j ≠ v } → Bool),
          ∃ (w : LocalWord (keyOf G v)) (t : ℤ),
            (M_key (keyOf G v) = 0 → t = 0) ∧
            (M_key (keyOf G v) = 1 → Int.natAbs t ≤ 1) ∧
            (∑ b : Bool, gibbsLaw enc G (mergeVertex v b z_ext) *
              ((1 + β_ent) * Real.log (W_weight enc G v (mergeVertex v b z_ext)) +
                L v (mergeVertex v b z_ext) + zeroSum v (mergeVertex v b z_ext) -
                rewTerm v (mergeVertex v b z_ext) + bilinTerm v (mergeVertex v b z_ext) +
                (gA_coeff * (GA_charge G v : ℝ) + gB_coeff * (GB_charge G v : ℝ)))) ≤
            (∑ b : Bool, gibbsLaw enc G (mergeVertex v b z_ext)) *
              ((1 + β_ent) * (F_key w t / (1 + τ_coeff w * enc.r ^ t))))

attribute [instance] CertificateBridge.instFintypeSlot

private lemma certificate_all_t_le (enc : CrossingEnclosure) (cb : CertificateBridge enc)
    {k : cb.LocalKey} (w : cb.LocalWord k) (t : ℤ)
    (ht0 : cb.M_key k = 0 → t = 0) (ht1 : cb.M_key k = 1 → Int.natAbs t ≤ 1) :
    cb.F_key w t / (1 + cb.τ_coeff w * enc.r ^ t) ≤ cb.ε_cert := by
  rcases cb.hM_key k with hM0 | hM1 | hM4
  · have h_abs : Int.natAbs t ≤ cb.M_key k := by rw [hM0, ht0 hM0]; decide
    exact cb.key_local_finite_ok w t h_abs
  · have h_abs : Int.natAbs t ≤ cb.M_key k := by rw [hM1]; exact ht1 hM1
    exact cb.key_local_finite_ok w t h_abs
  · by_cases h_abs : Int.natAbs t ≤ 4
    · exact cb.key_local_finite_ok w t (by rw [hM4]; exact h_abs)
    · have htail := cb.key_tail_ok w hM4
      have hM_pos : cb.F_key w 4 / (1 + cb.τ_coeff w * enc.r ^ (4 : ℤ)) ≤ cb.ε_cert :=
        cb.key_local_finite_ok w 4 (by rw [hM4]; decide)
      have hM_neg : cb.F_key w (-4) / (1 + cb.τ_coeff w * enc.r ^ (-(4 : ℤ))) ≤ cb.ε_cert :=
        cb.key_local_finite_ok w (-4) (by rw [hM4]; decide)
      have hslot_aff : ∀ e : cb.SlotIdx w,
          (∀ j : ℕ,
            (1 + cb.τ_coeff w * enc.r ^ ((4 + j : ℕ) : ℤ)) *
              (cb.slotU e (p_of_int enc.r (((4 + j : ℕ) : ℤ) + cb.slotShift e)) /
                D_AB enc.q enc.r (cb.slotA e) (cb.slotB e) (cb.slotS e)
                  (p_of_int enc.r (((4 + j : ℕ) : ℤ) + cb.slotShift e))) =
              (1 - enc.r ^ j) *
                (cb.slotU e 0 / D_AB enc.q enc.r (cb.slotA e) (cb.slotB e) (cb.slotS e) 0) +
              enc.r ^ j * ((1 + cb.τ_coeff w * enc.r ^ (4 : ℤ)) *
                (cb.slotU e (p_of_int enc.r ((4 : ℤ) + cb.slotShift e)) /
                  D_AB enc.q enc.r (cb.slotA e) (cb.slotB e) (cb.slotS e)
                    (p_of_int enc.r ((4 : ℤ) + cb.slotShift e))))) ∧
          (∀ j : ℕ,
            ((1 + cb.τ_coeff w * enc.r ^ (-((4 + j : ℕ) : ℤ))) /
              (cb.τ_coeff w * enc.r ^ (-((4 + j : ℕ) : ℤ)))) *
              (cb.slotU e (p_of_int enc.r (-((4 + j : ℕ) : ℤ) + cb.slotShift e)) /
                D_AB enc.q enc.r (cb.slotA e) (cb.slotB e) (cb.slotS e)
                  (p_of_int enc.r (-((4 + j : ℕ) : ℤ) + cb.slotShift e))) =
              (1 - enc.r ^ j) *
                (cb.slotU e 1 / D_AB enc.q enc.r (cb.slotA e) (cb.slotB e) (cb.slotS e) 1) +
              enc.r ^ j * (((1 + cb.τ_coeff w * enc.r ^ (-(4 : ℤ))) /
                (cb.τ_coeff w * enc.r ^ (-(4 : ℤ)))) *
                (cb.slotU e (p_of_int enc.r (-(4 : ℤ) + cb.slotShift e)) /
                  D_AB enc.q enc.r (cb.slotA e) (cb.slotB e) (cb.slotS e)
                    (p_of_int enc.r (-(4 : ℤ) + cb.slotShift e))))) := fun e =>
        two_site_tail_affine_of_grid7 enc.q enc.r enc.R_H (cb.τ_coeff w)
          enc.hq_pos enc.hr_pos enc.hr_box.2 enc.hR_H_lt_half (cb.hτ_pos w)
          (cb.slotA e) (cb.slotB e) (cb.slotS e) (cb.slotShift e)
          (cb.hslotShift e).1 (cb.hslotShift e).2 cb.grid7 cb.hgrid0 cb.hgrid1
          cb.hgrid5 cb.hgrid6 (cb.slotU e) (cb.hslotU_PL e) 4 le_rfl (cb.hslot_tau e)
      have hC_pos_aff : ∀ j : ℕ,
          (1 + cb.τ_coeff w * enc.r ^ ((4 + j : ℕ) : ℤ)) * cb.C_fn w (4 + j : ℕ) =
            (1 - enc.r ^ j) * cb.C_pos w +
            enc.r ^ j * ((1 + cb.τ_coeff w * enc.r ^ (4 : ℤ)) * cb.C_fn w 4) := by
        intro j
        rw [cb.hC_fn_def, cb.hC_fn_def, cb.hC_pos_def]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        exact (hslot_aff e).1 j
      have hC_neg_aff : ∀ j : ℕ,
          ((1 + cb.τ_coeff w * enc.r ^ (-((4 + j : ℕ) : ℤ))) /
            (cb.τ_coeff w * enc.r ^ (-((4 + j : ℕ) : ℤ)))) * cb.C_fn w (-((4 + j : ℕ) : ℤ)) =
            (1 - enc.r ^ j) * cb.C_neg w +
            enc.r ^ j * (((1 + cb.τ_coeff w * enc.r ^ (-(4 : ℤ))) /
              (cb.τ_coeff w * enc.r ^ (-(4 : ℤ)))) * cb.C_fn w (-(4 : ℤ))) := by
        intro j
        rw [cb.hC_fn_def, cb.hC_fn_def, cb.hC_neg_def]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        exact (hslot_aff e).2 j
      rw [cb.hF_key_def] at hM_pos hM_neg ⊢
      rcases lt_or_ge 4 t with hgt | _hle
      · have hex : ∃ j : ℕ, t = ((4 + j : ℕ) : ℤ) := by
          refine ⟨(t - 4).toNat, ?_⟩
          omega
        rcases hex with ⟨j, rfl⟩
        exact tail_pos_step (cb.V0 w) (cb.V1 w) (cb.a0 k) (cb.b0 k) (cb.a1 k) (cb.b1 k)
          (cb.τ_coeff w) enc.r (cb.C_pos w) cb.ε_cert (cb.C_fn w) 4
          enc.hr_pos enc.hr_lt_half (cb.hτ_pos w)
          (cb.ha0 k) (cb.hb0 k) (cb.ha1 k) (cb.hb1 k)
          hM_pos htail.1 hC_pos_aff j
      · have hlt : t < -4 := by omega
        have hex : ∃ j : ℕ, t = -((4 + j : ℕ) : ℤ) := by
          refine ⟨(-t - 4).toNat, ?_⟩
          omega
        rcases hex with ⟨j, rfl⟩
        exact tail_neg_step (cb.V0 w) (cb.V1 w) (cb.a0 k) (cb.b0 k) (cb.a1 k) (cb.b1 k)
          (cb.τ_coeff w) enc.r (cb.C_neg w) cb.ε_cert (cb.C_fn w) 4
          enc.hr_pos enc.hr_lt_half (cb.hτ_pos w)
          (cb.ha0 k) (cb.hb0 k) (cb.ha1 k) (cb.hb1 k)
          hM_neg htail.2 hC_neg_aff j

/-- **Impossibility of extremal strongly connected non-P/A counterexamples** (`79.md` §2.1–§2.3). -/
theorem extremal_scc_impossible (enc : CrossingEnclosure) (sc : StructuralCert enc)
    (cb : CertificateBridge enc) (G : TwoBankGraph)
    (hscc : IsSCC G) (hge : 1 ≤ Omega_part enc G) (hnotPA : ¬ IsPADecomp G)
    (hext : ExtremalRewriteBound enc G) : False := by
  rcases cb.key_assignment_bridge G hscc hge hnotPA hext with
    ⟨L, rewTerm, zeroSum, bilinTerm, EIdx, hFinE, ew, em, ep, ew_p,
     hEnt, hRew, hZero, hEdgeB, hBilin, hLocal⟩
  let _ := hFinE
  have h1β : 0 < 1 + cb.β_ent := by linarith [cb.hα_nonneg, cb.hα_le_β]
  have hN_pos : (0 : ℝ) < (G.N : ℝ) := by
    by_contra hN0
    have hN : G.N = 0 := by
      have : ¬ (0 < G.N) := by
        intro hpos
        exact hN0 (by exact_mod_cast hpos)
      omega
    exact hnotPA (isPADecomp_empty G hN)
  have hBilin_nonneg :
      0 ≤ ∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * bilinTerm v z := by
    rw [hBilin]
    refine Finset.sum_nonneg fun e _ => ?_
    rcases hEdgeB e with ⟨hew, hep0, hep1, hew0, hew1⟩
    refine mul_nonneg hew ?_
    exact bilinear_grid_nonneg cb.grid7 cb.hgrid0 cb.hgrid6 cb.hgrid_mono
      (cb.U_AB0 (em e)) (cb.U_AB1 (em e)) (cb.U_BA0 (em e)) (cb.U_BA1 (em e))
      (cb.hPL0 (em e)) (cb.hPL1 (em e)) (cb.hPL2 (em e)) (cb.hPL3 (em e))
      (cb.bilinear_nodes_nonneg (em e)) (ep e) (ew_p e) hep0 hep1 hew0 hew1
  have hGA_nonneg : 0 ≤ ∑ v : G.Vertex, (GA_charge G v : ℝ) := by
    exact_mod_cast sum_GA_nonneg enc sc G hscc hge hnotPA hext
  have hGB_nonneg : 0 ≤ ∑ v : G.Vertex, (GB_charge G v : ℝ) := by
    exact_mod_cast sum_GB_nonneg enc sc G hscc hge hnotPA hext
  have hG_sum_nonneg :
      0 ≤ ∑ v : G.Vertex, (cb.gA_coeff * (GA_charge G v : ℝ) +
        cb.gB_coeff * (GB_charge G v : ℝ)) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg cb.hgA_nonneg hGA_nonneg) (mul_nonneg cb.hgB_nonneg hGB_nonneg)
  have hZero_sum : ∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * zeroSum v z = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [← Finset.mul_sum, hZero z, mul_zero]
  have hG_exp_nonneg :
      0 ≤ ∑ v : G.Vertex, ∑ z : G.Assign,
        gibbsLaw enc G z * (cb.gA_coeff * (GA_charge G v : ℝ) +
          cb.gB_coeff * (GB_charge G v : ℝ)) := by
    have hconst : ∀ v : G.Vertex,
        (∑ z : G.Assign, gibbsLaw enc G z * (cb.gA_coeff * (GA_charge G v : ℝ) +
          cb.gB_coeff * (GB_charge G v : ℝ))) =
        cb.gA_coeff * (GA_charge G v : ℝ) + cb.gB_coeff * (GB_charge G v : ℝ) := by
      intro v
      rw [← Finset.sum_mul, sum_gibbsLaw enc G, one_mul]
    simp_rw [hconst]
    exact hG_sum_nonneg
  have hPerV : ∀ v : G.Vertex,
      (∑ z : G.Assign, gibbsLaw enc G z *
        ((1 + cb.β_ent) * Real.log (W_weight enc G v z) + L v z + zeroSum v z -
          rewTerm v z + bilinTerm v z +
          (cb.gA_coeff * (GA_charge G v : ℝ) + cb.gB_coeff * (GB_charge G v : ℝ)))) ≤
      (1 + cb.β_ent) * cb.ε_cert := by
    intro v
    rw [← Equiv.sum_comp (vertexAssignEquiv G v).symm, Fintype.sum_prod_type_right]
    have hExt : ∀ z_ext : { j : G.Vertex // j ≠ v } → Bool,
        (∑ b : Bool, gibbsLaw enc G ((vertexAssignEquiv G v).symm (b, z_ext)) *
          ((1 + cb.β_ent) * Real.log (W_weight enc G v ((vertexAssignEquiv G v).symm (b, z_ext))) +
            L v ((vertexAssignEquiv G v).symm (b, z_ext)) +
            zeroSum v ((vertexAssignEquiv G v).symm (b, z_ext)) -
            rewTerm v ((vertexAssignEquiv G v).symm (b, z_ext)) +
            bilinTerm v ((vertexAssignEquiv G v).symm (b, z_ext)) +
            (cb.gA_coeff * (GA_charge G v : ℝ) + cb.gB_coeff * (GB_charge G v : ℝ)))) ≤
        (∑ b : Bool, gibbsLaw enc G (mergeVertex v b z_ext)) * ((1 + cb.β_ent) * cb.ε_cert) := by
      intro z_ext
      rcases hLocal v z_ext with ⟨w, t, ht0, ht1, hle⟩
      have hF_le := certificate_all_t_le enc cb w t ht0 ht1
      have hsum_nonneg : 0 ≤ ∑ b : Bool, gibbsLaw enc G (mergeVertex v b z_ext) :=
        Finset.sum_nonneg fun b _ => gibbsLaw_nonneg enc G _
      have hmul : (∑ b : Bool, gibbsLaw enc G (mergeVertex v b z_ext)) *
            ((1 + cb.β_ent) * (cb.F_key w t / (1 + cb.τ_coeff w * enc.r ^ t))) ≤
          (∑ b : Bool, gibbsLaw enc G (mergeVertex v b z_ext)) * ((1 + cb.β_ent) * cb.ε_cert) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_le h1β.le) hsum_nonneg
      exact hle.trans hmul
    calc (∑ z_ext : { j : G.Vertex // j ≠ v } → Bool,
            ∑ b : Bool, gibbsLaw enc G ((vertexAssignEquiv G v).symm (b, z_ext)) * _)
        ≤ ∑ z_ext : { j : G.Vertex // j ≠ v } → Bool,
            (∑ b : Bool, gibbsLaw enc G (mergeVertex v b z_ext)) * ((1 + cb.β_ent) * cb.ε_cert) :=
          Finset.sum_le_sum fun z_ext _ => hExt z_ext
      _ = (∑ z_ext : { j : G.Vertex // j ≠ v } → Bool,
            ∑ b : Bool, gibbsLaw enc G (mergeVertex v b z_ext)) * ((1 + cb.β_ent) * cb.ε_cert) := by
          rw [← Finset.sum_mul]
      _ = (∑ z : G.Assign, gibbsLaw enc G z) * ((1 + cb.β_ent) * cb.ε_cert) := by
          congr 1
          exact (Fintype.sum_prod_type_right fun p =>
            gibbsLaw enc G ((vertexAssignEquiv G v).symm p)).symm.trans
            (Equiv.sum_comp (vertexAssignEquiv G v).symm (gibbsLaw enc G))
      _ = (1 + cb.β_ent) * cb.ε_cert := by rw [sum_gibbsLaw enc G, one_mul]
  have hSum_le :
      (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z *
        ((1 + cb.β_ent) * Real.log (W_weight enc G v z) + L v z + zeroSum v z -
          rewTerm v z + bilinTerm v z +
          (cb.gA_coeff * (GA_charge G v : ℝ) + cb.gB_coeff * (GB_charge G v : ℝ)))) ≤
      (1 + cb.β_ent) * (G.N : ℝ) * cb.ε_cert := by
    calc (∑ v : G.Vertex, _)
        ≤ ∑ _v : G.Vertex, ((1 + cb.β_ent) * cb.ε_cert) :=
          Finset.sum_le_sum fun v _ => hPerV v
      _ = (G.N : ℝ) * ((1 + cb.β_ent) * cb.ε_cert) := by
          rw [Finset.sum_const, Finset.card_univ, G.card_vertex, nsmul_eq_mul]
      _ = (1 + cb.β_ent) * (G.N : ℝ) * cb.ε_cert := by ring
  have hDecomp :
      (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z *
        ((1 + cb.β_ent) * Real.log (W_weight enc G v z) + L v z + zeroSum v z -
          rewTerm v z + bilinTerm v z +
          (cb.gA_coeff * (GA_charge G v : ℝ) + cb.gB_coeff * (GB_charge G v : ℝ)))) =
      (1 + cb.β_ent) * (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * Real.log (W_weight enc G v z)) +
        (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * L v z) +
        (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * zeroSum v z) -
        (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * rewTerm v z) +
        (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * bilinTerm v z) +
        (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z *
          (cb.gA_coeff * (GA_charge G v : ℝ) + cb.gB_coeff * (GB_charge G v : ℝ))) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1; congr 1; congr 1; congr 1; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hGibbs := gibbs_variational_identity enc G
  have hΩ_ge : (1 + cb.β_ent) * Real.log (Omega_part enc G) ≤
      (1 + cb.β_ent) * (G.N : ℝ) * cb.ε_cert := by
    have hlog_lhs : (1 + cb.β_ent) * Real.log (Omega_part enc G) ≤
        (1 + cb.β_ent) * (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * Real.log (W_weight enc G v z)) +
          (∑ v : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * L v z) := by
      rw [hGibbs, mul_add]
      linarith
    rw [hDecomp, hZero_sum, add_zero] at hSum_le
    linarith
  have hlog_nonneg : 0 ≤ (1 + cb.β_ent) * Real.log (Omega_part enc G) :=
    mul_nonneg h1β.le (Real.log_nonneg hge)
  have hrhs_neg : (1 + cb.β_ent) * (G.N : ℝ) * cb.ε_cert < 0 := by
    have hpos : 0 < (1 + cb.β_ent) * (G.N : ℝ) := mul_pos h1β hN_pos
    exact mul_neg_of_pos_of_neg hpos cb.hε_neg
  linarith

/-- Finite parameterization of all two-bank graphs with total size `N`. -/
private def GraphAt (N : ℕ) : Type :=
  Σ nx : Fin (N + 1), (Fin nx.1 → ReadTree (Fin (N - nx.1))) × (Fin (N - nx.1) → ReadTree (Fin nx.1))

private instance instFintypeGraphAt (N : ℕ) : Fintype (GraphAt N) :=
  inferInstanceAs (Fintype (Σ nx : Fin (N + 1),
    (Fin nx.1 → ReadTree (Fin (N - nx.1))) × (Fin (N - nx.1) → ReadTree (Fin nx.1))))

private def GraphAt.toGraph {N : ℕ} (g : GraphAt N) : TwoBankGraph where
  NX := g.1.1
  NY := N - g.1.1
  treeX := g.2.1
  treeY := g.2.2

private lemma GraphAt.toGraph_N {N : ℕ} (g : GraphAt N) : g.toGraph.N = N := by
  simp [GraphAt.toGraph, TwoBankGraph.N]
  omega

private lemma exists_graphAt_eq {N : ℕ} (G : TwoBankGraph) (hN : G.N = N) :
    ∃ g : GraphAt N, g.toGraph.NX = G.NX ∧ g.toGraph.NY = G.NY ∧
      ∀ enc, Omega_part enc g.toGraph = Omega_part enc G := by
  have hNX : G.NX ≤ N := by have : G.NX + G.NY = N := hN; omega
  have hNY : G.NY = N - G.NX := by have : G.NX + G.NY = N := hN; omega
  let nx : Fin (N + 1) := ⟨G.NX, Nat.lt_succ_of_le hNX⟩
  let g : GraphAt N :=
    ⟨nx,
      (fun x => mapReadTree (Fin.cast hNY) (G.treeX x),
       fun y => G.treeY (Fin.cast hNY.symm y))⟩
  refine ⟨g, rfl, hNY.symm, ?_⟩
  intro enc
  let eNY : Fin (N - G.NX) ≃ Fin G.NY :=
    { toFun := Fin.cast hNY.symm
      invFun := Fin.cast hNY
      left_inv := fun i => by ext; rfl
      right_inv := fun i => by ext; rfl }
  let eV : g.toGraph.Vertex ≃ G.Vertex :=
    Equiv.sumCongr (Equiv.refl (Fin G.NX)) eNY
  let eA : g.toGraph.Assign ≃ G.Assign := Equiv.arrowCongr eV (Equiv.refl Bool)
  unfold Omega_part
  rw [← Equiv.sum_comp eA.symm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Equiv.prod_comp eV.symm]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hz : eA.symm z (eV.symm v) = z v := by
    change z (eV (eV.symm v)) = z v
    rw [eV.apply_symm_apply]
  have heval : g.toGraph.eval (eV.symm v) (eA.symm z) = G.eval v z := by
    cases v with
    | inl x =>
        change g.toGraph.eval (Sum.inl x) (eA.symm z) = G.eval (Sum.inl x) z
        simp only [TwoBankGraph.eval, GraphAt.toGraph, g, evalTree_map]
        rfl
    | inr y =>
        change g.toGraph.eval (Sum.inr (Fin.cast hNY y)) (eA.symm z) = G.eval (Sum.inr y) z
        simp only [TwoBankGraph.eval, GraphAt.toGraph, g]
        rfl
  simp [W_weight, hz, heval]

/-- **Global partition inequality `Ω(G) ≤ 1`** (`79.md` §1, `SPEC.md` §4.4)
for every finite two-bank graph (possibly with unequal bank lengths). -/
theorem omega_le_one (enc : CrossingEnclosure) (sc : StructuralCert enc)
    (cb : CertificateBridge enc) (G : TwoBankGraph) :
    Omega_part enc G ≤ 1 := by
  classical
  by_contra hgt
  push Not at hgt
  have hex : ∃ n : ℕ, ∃ H : TwoBankGraph, H.N = n ∧ 1 < Omega_part enc H := ⟨G.N, G, rfl, hgt⟩
  let n₀ := Nat.find hex
  have hn₀_spec : ∃ H : TwoBankGraph, H.N = n₀ ∧ 1 < Omega_part enc H := Nat.find_spec hex
  have hn₀_min : ∀ H : TwoBankGraph, H.N < n₀ → Omega_part enc H ≤ 1 := by
    intro H hlt
    by_contra hH
    push Not at hH
    exact Nat.find_min hex hlt ⟨H, rfl, hH⟩
  rcases hn₀_spec with ⟨H₀, hH₀_N, hH₀_gt⟩
  rcases exists_graphAt_eq H₀ hH₀_N with ⟨g₀, _, _, hΩ₀⟩
  have hne : (Finset.univ : Finset (GraphAt n₀)).Nonempty := ⟨g₀, Finset.mem_univ g₀⟩
  rcases Finset.exists_max_image Finset.univ (fun g : GraphAt n₀ => Omega_part enc g.toGraph) hne with
    ⟨g_max, _, hg_max⟩
  let G_ext := g_max.toGraph
  have hG_ext_N : G_ext.N = n₀ := GraphAt.toGraph_N g_max
  have hG_ext_gt : 1 < Omega_part enc G_ext := by
    have := hg_max g₀ (Finset.mem_univ g₀)
    linarith [hΩ₀ enc]
  have hG_ext_min : ∀ H : TwoBankGraph, H.N < G_ext.N → Omega_part enc H ≤ 1 := by
    intro H hlt
    exact hn₀_min H (hG_ext_N ▸ hlt)
  have hG_ext_bound : ExtremalRewriteBound enc G_ext := by
    intro H hvalid
    rcases Nat.lt_or_eq_of_le hvalid with hlt | heq
    · exact (hG_ext_min H hlt).trans hG_ext_gt.le
    · rcases exists_graphAt_eq H (heq.trans hG_ext_N) with ⟨gH, _, _, hΩH⟩
      rw [← hΩH enc]
      exact hg_max gH (Finset.mem_univ gH)
  have hscc : IsSCC G_ext := extremal_is_scc enc G_ext hG_ext_gt hG_ext_min
  have hnotPA : ¬ IsPADecomp G_ext := by
    intro hPA
    have h1 := Omega_part_eq_one_of_isPADecomp enc hPA
    linarith
  exact extremal_scc_impossible enc sc cb G_ext hscc hG_ext_gt.le hnotPA hG_ext_bound

/-- **SCC equality rigidity** (`79.md` §2.3, `SPEC.md` §4.4):
Deduced directly from `omega_le_one` and `extremal_scc_impossible` with zero extra axioms. -/
theorem scc_eq_one_is_PA (enc : CrossingEnclosure) (sc : StructuralCert enc)
    (cb : CertificateBridge enc) (G : TwoBankGraph)
    (hscc : IsSCC G) (h1 : Omega_part enc G = 1) : IsPADecomp G := by
  by_contra hnotPA
  have hext : ExtremalRewriteBound enc G := fun G' _ => by
    have := omega_le_one enc sc cb G'
    linarith
  exact extremal_scc_impossible enc sc cb G hscc (le_of_eq h1.symm) hnotPA hext

/-- **Exact equality classification** (`79.md` §1 & §2.4):
`Ω(G) = 1` if and only if `G` decomposes extensionally into disjoint `P`-pairs and `A`-quads. -/
theorem omega_eq_one_iff_PA (enc : CrossingEnclosure) (sc : StructuralCert enc)
    (cb : CertificateBridge enc) (G : TwoBankGraph) :
    Omega_part enc G = 1 ↔ IsPADecomp G :=
  ⟨reducible_eq_one_decomposition enc (omega_le_one enc sc cb) (scc_eq_one_is_PA enc sc cb) G,
   fun hPA => Omega_part_eq_one_of_isPADecomp enc hPA⟩

end CertificateBridgeAndMain

section OneShotConverse

private def translateTree1 {n : ℕ} (y₀ : Fin n → Bool) (flipOut : Bool) :
    ReadTree1 (Fin n) → ReadTree1 (Fin n)
  | .const b => .const (xor b flipOut)
  | .leaf j f => .leaf j (fun b => xor (f (xor b (y₀ j))) flipOut)

private lemma evalTree1_translate {n : ℕ} (y₀ : Fin n → Bool) (flipOut : Bool)
    (t : ReadTree1 (Fin n)) (z : Fin n → Bool) :
    evalTree1 (translateTree1 y₀ flipOut t) z =
      xor (evalTree1 t (fun j => xor (z j) (y₀ j))) flipOut := by
  cases t <;> rfl

private def translateTree {n : ℕ} (y₀ : Fin n → Bool) (flipOut : Bool) :
    ReadTree (Fin n) → ReadTree (Fin n)
  | .const b => .const (xor b flipOut)
  | .branch j t0 t1 =>
      if y₀ j then
        .branch j (translateTree1 y₀ flipOut t1) (translateTree1 y₀ flipOut t0)
      else
        .branch j (translateTree1 y₀ flipOut t0) (translateTree1 y₀ flipOut t1)

private lemma evalTree_translate {n : ℕ} (y₀ : Fin n → Bool) (flipOut : Bool)
    (t : ReadTree (Fin n)) (z : Fin n → Bool) :
    evalTree (translateTree y₀ flipOut t) z =
      xor (evalTree t (fun j => xor (z j) (y₀ j))) flipOut := by
  cases t with
  | const b => rfl
  | branch j t0 t1 =>
      simp only [translateTree]
      cases hy : y₀ j <;> cases hz : z j <;>
        simp [evalTree, hy, hz, evalTree1_translate]

/-- Concrete one-shot two-bank coding scheme (`79.md` §1.2, `SPEC.md` §4.4). -/
structure CodingScheme (n : ℕ) where
  U : Type
  [fintypeU : Fintype U]
  [decEqU : DecidableEq U]
  pU : U → ℝ
  hpU_nonneg : ∀ u, 0 ≤ pU u
  hpU_sum : ∑ u, pU u = 1
  M : Type
  [fintypeM : Fintype M]
  [decEqM : DecidableEq M]
  [nonemptyM : Nonempty M]
  hM_card : Fintype.card M ≤ 2 ^ n
  encMap : U → (Fin n → Bool) → (Fin n → Bool) → M
  dec0X : U → M → Fin n → Bool
  dec0Y : U → M → Fin n → Bool
  dec2X : U → M → Fin n → ReadTree (Fin n)
  dec2Y : U → M → Fin n → ReadTree (Fin n)

attribute [instance] CodingScheme.fintypeU CodingScheme.decEqU CodingScheme.fintypeM
  CodingScheme.decEqM CodingScheme.nonemptyM

/-- Residualized two-bank graph `G_{M,U}` of size `2n` induced by `(u, m)`. -/
def CodingScheme.resGraph {n : ℕ} (S : CodingScheme n) (u : S.U) (m : S.M) : TwoBankGraph where
  NX := n
  NY := n
  treeX := fun i => translateTree (S.dec0Y u m) (S.dec0X u m i) (S.dec2X u m i)
  treeY := fun i => translateTree (S.dec0X u m) (S.dec0Y u m i) (S.dec2Y u m i)

/-- Index probability `Pr[M = m | U = u]`. -/
noncomputable def CodingScheme.pM {n : ℕ} (S : CodingScheme n) (u : S.U) (m : S.M) : ℝ :=
  ∑ xy : (Fin n → Bool) × (Fin n → Bool),
    if S.encMap u xy.1 xy.2 = m then (1 / 2 : ℝ) ^ (2 * n) else 0

lemma CodingScheme.pM_nonneg {n : ℕ} (S : CodingScheme n) (u : S.U) (m : S.M) :
    0 ≤ S.pM u m :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma CodingScheme.sum_pM {n : ℕ} (S : CodingScheme n) (u : S.U) :
    ∑ m : S.M, S.pM u m = 1 := by
  unfold CodingScheme.pM
  rw [Finset.sum_comm]
  have hinner : ∀ xy : (Fin n → Bool) × (Fin n → Bool),
      (∑ m : S.M, if S.encMap u xy.1 xy.2 = m then (1 / 2 : ℝ) ^ (2 * n) else 0) =
        (1 / 2 : ℝ) ^ (2 * n) := fun xy => by
    simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
    rw [← pow_add, two_mul]
  rw [hpow, one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero (2 * n) two_ne_zero)]

/-- Conditional residual distribution `π_{m,u}(z)` on `(resGraph u m).Assign`. -/
noncomputable def CodingScheme.piLaw {n : ℕ} (S : CodingScheme n) (u : S.U) (m : S.M)
    (z : (S.resGraph u m).Assign) : ℝ :=
  let x : Fin n → Bool := fun i => xor (z (Sum.inl i)) (S.dec0X u m i)
  let y : Fin n → Bool := fun i => xor (z (Sum.inr i)) (S.dec0Y u m i)
  if S.pM u m = 0 then 0
  else if S.encMap u x y = m then (1 / 2 : ℝ) ^ (2 * n) / S.pM u m else 0

private def resAssignEquiv {n : ℕ} (S : CodingScheme n) (u : S.U) (m : S.M) :
    (S.resGraph u m).Assign ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun := fun z =>
    (fun i => xor (z (Sum.inl i)) (S.dec0X u m i),
     fun i => xor (z (Sum.inr i)) (S.dec0Y u m i))
  invFun := fun xy v => match v with
    | Sum.inl i => xor (xy.1 i) (S.dec0X u m i)
    | Sum.inr i => xor (xy.2 i) (S.dec0Y u m i)
  left_inv := fun z => by
    ext v
    cases v with
    | inl i => simp
    | inr i => simp
  right_inv := fun xy => by
    rcases xy with ⟨x, y⟩
    ext i <;> simp

lemma CodingScheme.piLaw_nonneg {n : ℕ} (S : CodingScheme n) (u : S.U) (m : S.M)
    (z : (S.resGraph u m).Assign) : 0 ≤ S.piLaw u m z := by
  unfold CodingScheme.piLaw
  split_ifs <;> try exact le_rfl
  exact div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * n)) (S.pM_nonneg u m)

private lemma coding_piLaw_symm_apply {n : ℕ} (S : CodingScheme n) (u : S.U) (m : S.M)
    (hm : 0 < S.pM u m) (xy : (Fin n → Bool) × (Fin n → Bool)) :
    S.piLaw u m ((resAssignEquiv S u m).symm xy) =
      if S.encMap u xy.1 xy.2 = m then (1 / 2 : ℝ) ^ (2 * n) / S.pM u m else 0 := by
  unfold CodingScheme.piLaw
  have hinv := (resAssignEquiv S u m).apply_symm_apply xy
  have h1 : (fun i => xor ((resAssignEquiv S u m).symm xy (Sum.inl i)) (S.dec0X u m i)) = xy.1 :=
    congrArg Prod.fst hinv
  have h2 : (fun i => xor ((resAssignEquiv S u m).symm xy (Sum.inr i)) (S.dec0Y u m i)) = xy.2 :=
    congrArg Prod.snd hinv
  simp only [hm.ne', ↓reduceIte]
  erw [h1, h2]

lemma CodingScheme.sum_piLaw {n : ℕ} (S : CodingScheme n) (u : S.U) (m : S.M)
    (hm : 0 < S.pM u m) : ∑ z : (S.resGraph u m).Assign, S.piLaw u m z = 1 := by
  rw [← Equiv.sum_comp (resAssignEquiv S u m).symm]
  simp_rw [coding_piLaw_symm_apply S u m hm]
  have hdiv : (∑ xy : (Fin n → Bool) × (Fin n → Bool),
      if S.encMap u xy.1 xy.2 = m then (1 / 2 : ℝ) ^ (2 * n) / S.pM u m else 0) =
      (∑ xy : (Fin n → Bool) × (Fin n → Bool),
        if S.encMap u xy.1 xy.2 = m then (1 / 2 : ℝ) ^ (2 * n) else 0) / S.pM u m := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun xy _ => ?_
    split_ifs <;> simp
  rw [hdiv]
  exact div_self hm.ne'

/-- Average zero-read bit error rate `D₀`. -/
noncomputable def CodingScheme.D0 {n : ℕ} (S : CodingScheme n) : ℝ :=
  ∑ u : S.U, S.pU u *
    ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
      (((∑ i : Fin n, if xy.1 i ≠ S.dec0X u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0) +
        (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0)) /
          (2 * (n : ℝ)))

/-- Average two-read bit error rate `D₂`. -/
noncomputable def CodingScheme.D2 {n : ℕ} (S : CodingScheme n) : ℝ :=
  ∑ u : S.U, S.pU u *
    ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
      (((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u (S.encMap u xy.1 xy.2) i) xy.2 then (1 : ℝ) else 0) +
        (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u (S.encMap u xy.1 xy.2) i) xy.1 then (1 : ℝ) else 0)) /
          (2 * (n : ℝ)))

/-- Conditional index entropy `H(M | U)`. -/
noncomputable def CodingScheme.H_M_given_U {n : ℕ} (S : CodingScheme n) : ℝ :=
  ∑ u : S.U, S.pU u * ∑ m : S.M, -S.pM u m * Real.log (S.pM u m)

/-- Conditional residual entropy `H(Z | M, U)`. -/
noncomputable def CodingScheme.H_Z_given_MU {n : ℕ} (S : CodingScheme n) : ℝ :=
  ∑ u : S.U, S.pU u * ∑ m : S.M, S.pM u m *
    ∑ z : (S.resGraph u m).Assign, -S.piLaw u m z * Real.log (S.piLaw u m z)

/-- Expected graph partition loss `𝔼[-ln Ω_{M,U}]`. -/
noncomputable def CodingScheme.E_neg_log_Omega (enc : CrossingEnclosure) {n : ℕ} (S : CodingScheme n) : ℝ :=
  ∑ u : S.U, S.pU u * ∑ m : S.M, S.pM u m * (-Real.log (Omega_part enc (S.resGraph u m)))

/-- Expected KL divergence `𝔼[D_KL(π_{M,U} ‖ μ_{M,U})]`. -/
noncomputable def CodingScheme.E_KL (enc : CrossingEnclosure) {n : ℕ} (S : CodingScheme n) : ℝ :=
  ∑ u : S.U, S.pU u * ∑ m : S.M, S.pM u m *
    ∑ z : (S.resGraph u m).Assign, S.piLaw u m z * Real.log (S.piLaw u m z / gibbsLaw enc (S.resGraph u m) z)

private lemma bool_xor_ne_self_left (a b : Bool) : (xor a b = true) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private lemma bool_xor_ne_iff (a b c : Bool) : (xor a c ≠ xor b c) ↔ a ≠ b := by
  cases a <;> cases b <;> cases c <;> decide

private lemma coding_H_chain {n : ℕ} (S : CodingScheme n) :
    S.H_Z_given_MU = 2 * (n : ℝ) * Real.log 2 - S.H_M_given_U := by
  unfold CodingScheme.H_Z_given_MU CodingScheme.H_M_given_U
  have h_u : ∀ u : S.U,
      (∑ m : S.M, S.pM u m * ∑ z : (S.resGraph u m).Assign,
        -S.piLaw u m z * Real.log (S.piLaw u m z)) =
      2 * (n : ℝ) * Real.log 2 - ∑ m : S.M, -S.pM u m * Real.log (S.pM u m) := by
    intro u
    have h_m : ∀ m : S.M,
        S.pM u m * ∑ z : (S.resGraph u m).Assign, -S.piLaw u m z * Real.log (S.piLaw u m z) =
        S.pM u m * (2 * (n : ℝ) * Real.log 2) + S.pM u m * Real.log (S.pM u m) := by
      intro m
      rcases (S.pM_nonneg u m).eq_or_lt with h0 | hm_pos
      · simp [← h0]
      · have hlog_half : Real.log ((1 / 2 : ℝ) ^ (2 * n) / S.pM u m) =
            -(2 * (n : ℝ) * Real.log 2) - Real.log (S.pM u m) := by
          have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * n) := by positivity
          rw [Real.log_div hhalf_pos.ne' hm_pos.ne', Real.log_pow, one_div, Real.log_inv]
          push_cast
          ring
        have hz_sum : (∑ z : (S.resGraph u m).Assign, -S.piLaw u m z * Real.log (S.piLaw u m z)) =
            2 * (n : ℝ) * Real.log 2 + Real.log (S.pM u m) := by
          rw [← Equiv.sum_comp (resAssignEquiv S u m).symm]
          have hterm : ∀ xy : (Fin n → Bool) × (Fin n → Bool),
              -S.piLaw u m ((resAssignEquiv S u m).symm xy) *
                Real.log (S.piLaw u m ((resAssignEquiv S u m).symm xy)) =
              (if S.encMap u xy.1 xy.2 = m then (1 / 2 : ℝ) ^ (2 * n) else 0) *
                ((2 * (n : ℝ) * Real.log 2 + Real.log (S.pM u m)) / S.pM u m) := by
            intro xy
            rw [coding_piLaw_symm_apply S u m hm_pos xy]
            by_cases henc : S.encMap u xy.1 xy.2 = m
            · simp only [henc, ↓reduceIte, hlog_half]
              ring
            · simp [henc]
          simp_rw [hterm, ← Finset.sum_mul]
          change S.pM u m * ((2 * (n : ℝ) * Real.log 2 + Real.log (S.pM u m)) / S.pM u m) = _
          exact mul_div_cancel₀ _ hm_pos.ne'
        rw [hz_sum]
        ring
    simp_rw [h_m, Finset.sum_add_distrib, ← Finset.sum_mul, S.sum_pM u, one_mul]
    have hneg : -(∑ m : S.M, -S.pM u m * Real.log (S.pM u m)) =
        ∑ m : S.M, S.pM u m * Real.log (S.pM u m) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    linarith
  simp_rw [h_u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S.hpU_sum, one_mul]

private lemma coding_H_le {n : ℕ} (S : CodingScheme n) :
    S.H_M_given_U ≤ (n : ℝ) * Real.log 2 := by
  unfold CodingScheme.H_M_given_U
  have h_u : ∀ u : S.U, (∑ m : S.M, -S.pM u m * Real.log (S.pM u m)) ≤ (n : ℝ) * Real.log 2 := by
    intro u
    let cM : ℝ := (Fintype.card S.M : ℝ)
    have hcM_pos : 0 < cM := by dsimp [cM]; exact_mod_cast Fintype.card_pos (α := S.M)
    have hcM_le : cM ≤ (2 : ℝ) ^ n := by dsimp [cM]; exact_mod_cast S.hM_card
    have hlog_cM : Real.log cM ≤ (n : ℝ) * Real.log 2 := by
      have := Real.log_le_log hcM_pos hcM_le
      rwa [Real.log_pow] at this
    have hpoint : ∀ m : S.M,
        -S.pM u m * Real.log (S.pM u m) - S.pM u m * Real.log cM ≤ 1 / cM - S.pM u m := by
      intro m
      rcases (S.pM_nonneg u m).eq_or_lt with h0 | hm_pos
      · rw [← h0]; simp only [neg_zero, zero_mul, sub_zero, one_div]
        exact inv_nonneg.mpr hcM_pos.le
      · have hdiv_pos : 0 < (1 / cM) / S.pM u m := div_pos (one_div_pos.mpr hcM_pos) hm_pos
        have hlog := Real.log_le_sub_one_of_pos hdiv_pos
        rw [Real.log_div (one_div_pos.mpr hcM_pos).ne' hm_pos.ne', one_div, Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hm_pos.le
        have h_rhs : S.pM u m * (cM⁻¹ / S.pM u m - 1) = 1 / cM - S.pM u m := by
          field_simp [hm_pos.ne', hcM_pos.ne']
        linarith
    have hsum : (∑ m : S.M, -S.pM u m * Real.log (S.pM u m)) - Real.log cM ≤ 0 := by
      calc (∑ m : S.M, -S.pM u m * Real.log (S.pM u m)) - Real.log cM
          = (∑ m : S.M, -S.pM u m * Real.log (S.pM u m)) - ∑ m : S.M, S.pM u m * Real.log cM := by
            rw [← Finset.sum_mul, S.sum_pM u, one_mul]
        _ = ∑ m : S.M, (-S.pM u m * Real.log (S.pM u m) - S.pM u m * Real.log cM) := by
            rw [Finset.sum_sub_distrib]
        _ ≤ ∑ _m : S.M, (1 / cM) - ∑ m : S.M, S.pM u m := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_le_sum fun m _ => hpoint m
        _ = 1 - 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, S.sum_pM u]
            change cM * (1 / cM) - 1 = 1 - 1
            rw [mul_one_div_cancel hcM_pos.ne']
        _ = 0 := sub_self 1
    linarith
  calc (∑ u : S.U, S.pU u * ∑ m : S.M, -S.pM u m * Real.log (S.pM u m))
      ≤ ∑ u : S.U, S.pU u * ((n : ℝ) * Real.log 2) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h_u u) (S.hpU_nonneg u)
    _ = (n : ℝ) * Real.log 2 := by rw [← Finset.sum_mul, S.hpU_sum, one_mul]

private lemma coding_E_Omega_nonneg (enc : CrossingEnclosure)
    (sc : StructuralCert enc) (cb : CertificateBridge enc) {n : ℕ} (S : CodingScheme n) :
    0 ≤ S.E_neg_log_Omega enc := by
  unfold CodingScheme.E_neg_log_Omega
  refine Finset.sum_nonneg fun u _ => mul_nonneg (S.hpU_nonneg u) ?_
  refine Finset.sum_nonneg fun m _ => mul_nonneg (S.pM_nonneg u m) ?_
  have hΩ_le : Omega_part enc (S.resGraph u m) ≤ 1 := omega_le_one enc sc cb (S.resGraph u m)
  have hΩ_pos : 0 < Omega_part enc (S.resGraph u m) := Omega_part_pos enc (S.resGraph u m)
  have hlog_nonpos : Real.log (Omega_part enc (S.resGraph u m)) ≤ 0 :=
    Real.log_nonpos hΩ_pos.le hΩ_le
  linarith

private lemma coding_E_KL_nonneg (enc : CrossingEnclosure) {n : ℕ} (S : CodingScheme n) :
    0 ≤ S.E_KL enc := by
  unfold CodingScheme.E_KL
  refine Finset.sum_nonneg fun u _ => mul_nonneg (S.hpU_nonneg u) ?_
  refine Finset.sum_nonneg fun m _ => ?_
  rcases (S.pM_nonneg u m).eq_or_lt with h0 | hm_pos
  · simp [← h0]
  · refine mul_nonneg hm_pos.le ?_
    have hpoint : ∀ z : (S.resGraph u m).Assign,
        S.piLaw u m z - gibbsLaw enc (S.resGraph u m) z ≤
          S.piLaw u m z * Real.log (S.piLaw u m z / gibbsLaw enc (S.resGraph u m) z) := by
      intro z
      rcases (S.piLaw_nonneg u m z).eq_or_lt with hz0 | hz_pos
      · rw [← hz0]
        simp only [zero_sub, zero_mul]
        linarith [gibbsLaw_nonneg enc (S.resGraph u m) z]
      · have hμ_pos := gibbsLaw_pos enc (S.resGraph u m) z
        have hlog := Real.log_le_sub_one_of_pos (div_pos hμ_pos hz_pos)
        rw [Real.log_div hμ_pos.ne' hz_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hz_pos.le
        rw [Real.log_div hz_pos.ne' hμ_pos.ne']
        have h_rhs : S.piLaw u m z * (gibbsLaw enc (S.resGraph u m) z / S.piLaw u m z - 1) =
            gibbsLaw enc (S.resGraph u m) z - S.piLaw u m z := by
          field_simp [hz_pos.ne']
        linarith
    calc (0 : ℝ) = (∑ z : (S.resGraph u m).Assign, S.piLaw u m z) -
            ∑ z : (S.resGraph u m).Assign, gibbsLaw enc (S.resGraph u m) z := by
          rw [S.sum_piLaw u m hm_pos, sum_gibbsLaw enc (S.resGraph u m), sub_self]
      _ = ∑ z : (S.resGraph u m).Assign, (S.piLaw u m z - gibbsLaw enc (S.resGraph u m) z) := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ z : (S.resGraph u m).Assign,
            S.piLaw u m z * Real.log (S.piLaw u m z / gibbsLaw enc (S.resGraph u m) z) :=
          Finset.sum_le_sum fun z _ => hpoint z

private lemma coding_logW_sum (enc : CrossingEnclosure) {n : ℕ} (hn : 0 < n) (S : CodingScheme n) :
    (∑ u : S.U, S.pU u * ∑ m : S.M, S.pM u m *
      ∑ z : (S.resGraph u m).Assign, S.piLaw u m z *
        ∑ v : (S.resGraph u m).Vertex, Real.log (W_weight enc (S.resGraph u m) v z)) =
    -(2 * (n : ℝ) * (Real.log enc.c + (-Real.log enc.q) * S.D0 + (-Real.log enc.r) * S.D2)) := by
  let a_star := -Real.log enc.q
  let b_star := -Real.log enc.r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2n_ne : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hW_log : ∀ (u : S.U) (m : S.M) (v : (S.resGraph u m).Vertex) (z : (S.resGraph u m).Assign),
      Real.log (W_weight enc (S.resGraph u m) v z) =
        -(a_star * (if z v then (1 : ℝ) else 0) +
          b_star * (if z v ≠ (S.resGraph u m).eval v z then (1 : ℝ) else 0) +
          Real.log enc.c) := by
    intro u m v z
    unfold W_weight
    have hbw_pos := bitWeight_pos enc.hq_pos enc.hr_pos (z v) ((S.resGraph u m).eval v z)
    have hlog_bw : Real.log (bitWeight enc.q enc.r (z v) ((S.resGraph u m).eval v z)) =
        -(a_star * (if z v then (1 : ℝ) else 0) +
          b_star * (if z v ≠ (S.resGraph u m).eval v z then (1 : ℝ) else 0)) := by
      cases hz : z v <;> cases hev : (S.resGraph u m).eval v z
      · simp [bitWeight, a_star, b_star]
      · simp [bitWeight, a_star, b_star]
      · simp [bitWeight, a_star, b_star, Real.log_mul enc.hq_pos.ne' enc.hr_pos.ne']
        ring
      · simp [bitWeight, a_star, b_star]
    rw [Real.log_div hbw_pos.ne' enc.hc_pos.ne', hlog_bw]
    ring
  have h_inner_u : ∀ u : S.U,
      (∑ m : S.M, S.pM u m * ∑ z : (S.resGraph u m).Assign, S.piLaw u m z *
        ∑ v : (S.resGraph u m).Vertex, Real.log (W_weight enc (S.resGraph u m) v z)) =
      -(2 * (n : ℝ) * Real.log enc.c +
        a_star * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0)) +
        b_star * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u (S.encMap u xy.1 xy.2) i) xy.2 then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u (S.encMap u xy.1 xy.2) i) xy.1 then (1 : ℝ) else 0))) := by
    intro u
    have hm_eq : ∀ m : S.M,
        S.pM u m * (∑ z : (S.resGraph u m).Assign, S.piLaw u m z *
          ∑ v : (S.resGraph u m).Vertex, Real.log (W_weight enc (S.resGraph u m) v z)) =
        ∑ xy : (Fin n → Bool) × (Fin n → Bool),
          (if S.encMap u xy.1 xy.2 = m then (1 / 2 : ℝ) ^ (2 * n) else 0) *
            (-(2 * (n : ℝ) * Real.log enc.c +
              a_star * ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u m i then (1 : ℝ) else 0) +
                        (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u m i then (1 : ℝ) else 0)) +
              b_star * ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u m i) xy.2 then (1 : ℝ) else 0) +
                        (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u m i) xy.1 then (1 : ℝ) else 0)))) := by
      intro m
      rcases (S.pM_nonneg u m).eq_or_lt with h0 | hm_pos
      · rw [← h0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun xy _ => ?_
        by_cases henc : S.encMap u xy.1 xy.2 = m
        · exfalso
          have hle : (1 / 2 : ℝ) ^ (2 * n) ≤ S.pM u m := by
            unfold CodingScheme.pM
            have hmem := Finset.single_le_sum (f := fun xy' : (Fin n → Bool) × (Fin n → Bool) =>
              if S.encMap u xy'.1 xy'.2 = m then (1 / 2 : ℝ) ^ (2 * n) else 0)
              (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ xy)
            simpa [henc] using hmem
          have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * n) := by positivity
          linarith
        · simp [henc]
      · rw [← Equiv.sum_comp (resAssignEquiv S u m).symm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ => ?_
        let z := (resAssignEquiv S u m).symm xy
        have hinv := (resAssignEquiv S u m).apply_symm_apply xy
        have h1 : (fun i => xor (z (Sum.inl i)) (S.dec0X u m i)) = xy.1 := congrArg Prod.fst hinv
        have h2 : (fun i => xor (z (Sum.inr i)) (S.dec0Y u m i)) = xy.2 := congrArg Prod.snd hinv
        have hz_inl : ∀ i : Fin n, z (Sum.inl i) = xor (xy.1 i) (S.dec0X u m i) := fun _ => rfl
        have hz_inr : ∀ i : Fin n, z (Sum.inr i) = xor (xy.2 i) (S.dec0Y u m i) := fun _ => rfl
        have hev_inl : ∀ i : Fin n,
            (S.resGraph u m).eval (Sum.inl i) z =
              xor (evalTree (S.dec2X u m i) xy.2) (S.dec0X u m i) := fun i => by
          simp only [CodingScheme.resGraph, TwoBankGraph.eval, evalTree_translate]
          congr 2
        have hev_inr : ∀ i : Fin n,
            (S.resGraph u m).eval (Sum.inr i) z =
              xor (evalTree (S.dec2Y u m i) xy.1) (S.dec0Y u m i) := fun i => by
          simp only [CodingScheme.resGraph, TwoBankGraph.eval, evalTree_translate]
          congr 2
        have hsum_v :
            (∑ v : (S.resGraph u m).Vertex, Real.log (W_weight enc (S.resGraph u m) v z)) =
            -(2 * (n : ℝ) * Real.log enc.c +
              a_star * ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u m i then (1 : ℝ) else 0) +
                        (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u m i then (1 : ℝ) else 0)) +
              b_star * ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u m i) xy.2 then (1 : ℝ) else 0) +
                        (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u m i) xy.1 then (1 : ℝ) else 0))) := by
          simp_rw [hW_log u m _ z]
          rw [Finset.sum_neg_distrib]
          congr 1
          have hsum_v_split :
              (∑ v : (S.resGraph u m).Vertex,
                (a_star * (if z v then (1 : ℝ) else 0) +
                  b_star * (if z v ≠ (S.resGraph u m).eval v z then (1 : ℝ) else 0) +
                  Real.log enc.c)) =
              (∑ i : Fin n,
                (a_star * (if z (Sum.inl i) then (1 : ℝ) else 0) +
                  b_star * (if z (Sum.inl i) ≠ (S.resGraph u m).eval (Sum.inl i) z then (1 : ℝ) else 0) +
                  Real.log enc.c)) +
              (∑ i : Fin n,
                (a_star * (if z (Sum.inr i) then (1 : ℝ) else 0) +
                  b_star * (if z (Sum.inr i) ≠ (S.resGraph u m).eval (Sum.inr i) z then (1 : ℝ) else 0) +
                  Real.log enc.c)) :=
            Fintype.sum_sum_type _
          rw [hsum_v_split]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h0x : (∑ i : Fin n, if z (Sum.inl i) then (1 : ℝ) else 0) =
              ∑ i : Fin n, if xy.1 i ≠ S.dec0X u m i then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            cases h1' : xy.1 i <;> cases h2' : S.dec0X u m i <;> simp [hz_inl i, h1', h2']
          have h0y : (∑ i : Fin n, if z (Sum.inr i) then (1 : ℝ) else 0) =
              ∑ i : Fin n, if xy.2 i ≠ S.dec0Y u m i then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            cases h1' : xy.2 i <;> cases h2' : S.dec0Y u m i <;> simp [hz_inr i, h1', h2']
          have h2x : (∑ i : Fin n, if z (Sum.inl i) ≠ (S.resGraph u m).eval (Sum.inl i) z then (1 : ℝ) else 0) =
              ∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u m i) xy.2 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            cases h1' : xy.1 i <;> cases h2' : evalTree (S.dec2X u m i) xy.2 <;>
              cases h3' : S.dec0X u m i <;> simp [hz_inl i, hev_inl i, h1', h2', h3']
          have h2y : (∑ i : Fin n, if z (Sum.inr i) ≠ (S.resGraph u m).eval (Sum.inr i) z then (1 : ℝ) else 0) =
              ∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u m i) xy.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            cases h1' : xy.2 i <;> cases h2' : evalTree (S.dec2Y u m i) xy.1 <;>
              cases h3' : S.dec0Y u m i <;> simp [hz_inr i, hev_inr i, h1', h2', h3']
          erw [h0x, h0y, h2x, h2y]
          ring
        have hpi : S.pM u m * S.piLaw u m z =
            if S.encMap u xy.1 xy.2 = m then (1 / 2 : ℝ) ^ (2 * n) else 0 := by
          change S.pM u m * S.piLaw u m ((resAssignEquiv S u m).symm xy) = _
          rw [coding_piLaw_symm_apply S u m hm_pos xy]
          by_cases henc : S.encMap u xy.1 xy.2 = m
          · simp only [henc, ↓reduceIte]
            exact mul_div_cancel₀ _ hm_pos.ne'
          · simp [henc]
        rw [← mul_assoc, hpi, hsum_v]
    simp_rw [hm_eq]
    rw [Finset.sum_comm]
    have h_xy : ∀ xy : (Fin n → Bool) × (Fin n → Bool),
        (∑ m : S.M, (if S.encMap u xy.1 xy.2 = m then (1 / 2 : ℝ) ^ (2 * n) else 0) *
          (-(2 * (n : ℝ) * Real.log enc.c +
            a_star * ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u m i then (1 : ℝ) else 0) +
                      (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u m i then (1 : ℝ) else 0)) +
            b_star * ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u m i) xy.2 then (1 : ℝ) else 0) +
                      (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u m i) xy.1 then (1 : ℝ) else 0))))) =
        -((1 / 2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) * Real.log enc.c) +
          a_star * ((1 / 2 : ℝ) ^ (2 * n) *
            ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0) +
             (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0))) +
          b_star * ((1 / 2 : ℝ) ^ (2 * n) *
            ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u (S.encMap u xy.1 xy.2) i) xy.2 then (1 : ℝ) else 0) +
             (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u (S.encMap u xy.1 xy.2) i) xy.1 then (1 : ℝ) else 0)))) := by
      intro xy
      rw [Finset.sum_eq_single (S.encMap u xy.1 xy.2)]
      · simp only [↓reduceIte]; ring
      · intro m _ hm_ne
        have : S.encMap u xy.1 xy.2 ≠ m := hm_ne.symm
        simp [this]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [h_xy, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have hcard_xy : (∑ _xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
      rw [hpow, one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero (2 * n) two_ne_zero)]
    have hterm1 : (∑ _xy : (Fin n → Bool) × (Fin n → Bool),
        (1 / 2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) * Real.log enc.c)) = 2 * (n : ℝ) * Real.log enc.c := by
      rw [← Finset.sum_mul, hcard_xy, one_mul]
    have hterm2 : (∑ xy : (Fin n → Bool) × (Fin n → Bool),
        a_star * ((1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0)))) =
        a_star * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0)) :=
      (Finset.mul_sum _ _ _).symm
    have hterm3 : (∑ xy : (Fin n → Bool) × (Fin n → Bool),
        b_star * ((1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u (S.encMap u xy.1 xy.2) i) xy.2 then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u (S.encMap u xy.1 xy.2) i) xy.1 then (1 : ℝ) else 0)))) =
        b_star * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u (S.encMap u xy.1 xy.2) i) xy.2 then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u (S.encMap u xy.1 xy.2) i) xy.1 then (1 : ℝ) else 0)) :=
      (Finset.mul_sum _ _ _).symm
    rw [hterm1, hterm2, hterm3]
  simp_rw [h_inner_u, mul_neg, Finset.sum_neg_distrib]
  congr 1
  have hD0_eq :
      (∑ u : S.U, S.pU u * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
        ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0) +
         (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0))) =
      2 * (n : ℝ) * S.D0 := by
    unfold CodingScheme.D0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    field_simp [h2n_ne] <;> ring
  have hD2_eq :
      (∑ u : S.U, S.pU u * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
        ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u (S.encMap u xy.1 xy.2) i) xy.2 then (1 : ℝ) else 0) +
         (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u (S.encMap u xy.1 xy.2) i) xy.1 then (1 : ℝ) else 0))) =
      2 * (n : ℝ) * S.D2 := by
    unfold CodingScheme.D2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    field_simp [h2n_ne] <;> ring
  have h_pull : ∀ u : S.U,
      S.pU u * (2 * (n : ℝ) * Real.log enc.c +
        a_star * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0)) +
        b_star * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u (S.encMap u xy.1 xy.2) i) xy.2 then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u (S.encMap u xy.1 xy.2) i) xy.1 then (1 : ℝ) else 0))) =
      S.pU u * (2 * (n : ℝ) * Real.log enc.c) +
        a_star * (S.pU u * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0))) +
        b_star * (S.pU u * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u (S.encMap u xy.1 xy.2) i) xy.2 then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u (S.encMap u xy.1 xy.2) i) xy.1 then (1 : ℝ) else 0))) := by
    intro u; ring
  have h_u_sum :
      (∑ u : S.U, S.pU u * (2 * (n : ℝ) * Real.log enc.c +
        a_star * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0)) +
        b_star * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u (S.encMap u xy.1 xy.2) i) xy.2 then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u (S.encMap u xy.1 xy.2) i) xy.1 then (1 : ℝ) else 0)))) =
      (∑ u : S.U, S.pU u * (2 * (n : ℝ) * Real.log enc.c)) +
        a_star * (∑ u : S.U, S.pU u * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ S.dec0X u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ S.dec0Y u (S.encMap u xy.1 xy.2) i then (1 : ℝ) else 0))) +
        b_star * (∑ u : S.U, S.pU u * ∑ xy : (Fin n → Bool) × (Fin n → Bool), (1 / 2 : ℝ) ^ (2 * n) *
          ((∑ i : Fin n, if xy.1 i ≠ evalTree (S.dec2X u (S.encMap u xy.1 xy.2) i) xy.2 then (1 : ℝ) else 0) +
           (∑ i : Fin n, if xy.2 i ≠ evalTree (S.dec2Y u (S.encMap u xy.1 xy.2) i) xy.1 then (1 : ℝ) else 0))) := by
    simp_rw [h_pull, Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [h_u_sum, ← Finset.sum_mul, S.hpU_sum, one_mul, hD0_eq, hD2_eq]
  ring

private lemma coding_kl_rel (enc : CrossingEnclosure) {n : ℕ} (hn : 0 < n) (S : CodingScheme n) :
    S.E_neg_log_Omega enc + S.E_KL enc =
      -S.H_Z_given_MU +
        2 * (n : ℝ) * (Real.log enc.c + (-Real.log enc.q) * S.D0 + (-Real.log enc.r) * S.D2) := by
  have hlogW_sum := coding_logW_sum enc hn S
  have hpoint : ∀ (u : S.U) (m : S.M),
      S.pM u m * (-Real.log (Omega_part enc (S.resGraph u m))) +
        S.pM u m * ∑ z : (S.resGraph u m).Assign,
          S.piLaw u m z * Real.log (S.piLaw u m z / gibbsLaw enc (S.resGraph u m) z) =
      -(S.pM u m * ∑ z : (S.resGraph u m).Assign, -S.piLaw u m z * Real.log (S.piLaw u m z)) -
        S.pM u m * ∑ z : (S.resGraph u m).Assign,
          S.piLaw u m z * ∑ v : (S.resGraph u m).Vertex, Real.log (W_weight enc (S.resGraph u m) v z) := by
    intro u m
    rcases (S.pM_nonneg u m).eq_or_lt with h0 | hm_pos
    · simp [← h0]
    · have hΩ_pos := Omega_part_pos enc (S.resGraph u m)
      have hz_eq : ∀ z : (S.resGraph u m).Assign,
          S.piLaw u m z * Real.log (S.piLaw u m z / gibbsLaw enc (S.resGraph u m) z) =
          -(-S.piLaw u m z * Real.log (S.piLaw u m z)) -
            S.piLaw u m z * ∑ v : (S.resGraph u m).Vertex, Real.log (W_weight enc (S.resGraph u m) v z) +
            S.piLaw u m z * Real.log (Omega_part enc (S.resGraph u m)) := by
        intro z
        rcases (S.piLaw_nonneg u m z).eq_or_lt with hz0 | hz_pos
        · simp [← hz0]
        · have hμ_pos := gibbsLaw_pos enc (S.resGraph u m) z
          have hprod_ne : (∏ v : (S.resGraph u m).Vertex, W_weight enc (S.resGraph u m) v z) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun v _ => (W_weight_pos enc (S.resGraph u m) v z).ne'
          have hlog_mu : Real.log (gibbsLaw enc (S.resGraph u m) z) =
              (∑ v : (S.resGraph u m).Vertex, Real.log (W_weight enc (S.resGraph u m) v z)) -
                Real.log (Omega_part enc (S.resGraph u m)) := by
            unfold gibbsLaw
            rw [Real.log_div hprod_ne hΩ_pos.ne', Real.log_prod (fun v _ => (W_weight_pos enc (S.resGraph u m) v z).ne')]
          rw [Real.log_div hz_pos.ne' hμ_pos.ne', hlog_mu]
          ring
      simp_rw [hz_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        S.sum_piLaw u m hm_pos, one_mul, Finset.sum_neg_distrib]
      ring
  unfold CodingScheme.E_neg_log_Omega CodingScheme.E_KL
  rw [← Finset.sum_add_distrib]
  have h_u : ∀ u : S.U,
      (S.pU u * ∑ m : S.M, S.pM u m * (-Real.log (Omega_part enc (S.resGraph u m)))) +
        (S.pU u * ∑ m : S.M, S.pM u m * ∑ z : (S.resGraph u m).Assign,
          S.piLaw u m z * Real.log (S.piLaw u m z / gibbsLaw enc (S.resGraph u m) z)) =
      -(S.pU u * ∑ m : S.M, S.pM u m * ∑ z : (S.resGraph u m).Assign, -S.piLaw u m z * Real.log (S.piLaw u m z)) -
        S.pU u * ∑ m : S.M, S.pM u m * ∑ z : (S.resGraph u m).Assign, S.piLaw u m z *
          ∑ v : (S.resGraph u m).Vertex, Real.log (W_weight enc (S.resGraph u m) v z) := by
    intro u
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [hpoint u, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  simp_rw [h_u, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  unfold CodingScheme.H_Z_given_MU
  rw [hlogW_sum]
  ring

/-- **One-shot converse `max(D₀ - d, D₂) ≥ γ_*` and Section 1.2 KL/partition identity** (`79.md` §1.2, `SPEC.md` §4.4). -/
theorem one_shot_converse_and_kl_decomposition (enc : CrossingEnclosure)
    (sc : StructuralCert enc) (cb : CertificateBridge enc)
    (n : ℕ) (hn : 0 < n) (S : CodingScheme n) (d γ_star : ℝ)
    (hcross : (Real.log 2) / 2 - Real.log enc.c =
      (-Real.log enc.q) * d + ((-Real.log enc.q) + (-Real.log enc.r)) * γ_star) :
    let a_star := -Real.log enc.q
    let b_star := -Real.log enc.r
    S.H_Z_given_MU = 2 * (n : ℝ) * Real.log 2 - S.H_M_given_U ∧
    S.H_M_given_U ≤ (n : ℝ) * Real.log 2 ∧
    0 ≤ S.E_neg_log_Omega enc ∧
    0 ≤ S.E_KL enc ∧
    ((n : ℝ) * Real.log 2 - S.H_M_given_U + S.E_neg_log_Omega enc + S.E_KL enc =
      2 * (n : ℝ) * (a_star * (S.D0 - d - γ_star) + b_star * (S.D2 - γ_star))) ∧
    γ_star ≤ max (S.D0 - d) S.D2 := by
  intro a_star b_star
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ha_pos : 0 < a_star := neg_pos.mpr (Real.log_neg enc.hq_pos enc.hq_lt)
  have hb_pos : 0 < b_star := neg_pos.mpr (Real.log_neg enc.hr_pos (by linarith [enc.hr_lt_half]))
  have hH_chain := coding_H_chain S
  have hH_le := coding_H_le S
  have hE_Omega := coding_E_Omega_nonneg enc sc cb S
  have hE_KL := coding_E_KL_nonneg enc S
  have hKL_rel := coding_kl_rel enc hn S
  have hDecomp : (n : ℝ) * Real.log 2 - S.H_M_given_U + S.E_neg_log_Omega enc + S.E_KL enc =
      2 * (n : ℝ) * (a_star * (S.D0 - d - γ_star) + b_star * (S.D2 - γ_star)) := by
    rw [add_assoc, hKL_rel, hH_chain]
    have hcross' : Real.log 2 - 2 * Real.log enc.c = 2 * a_star * d + 2 * (a_star + b_star) * γ_star := by
      dsimp [a_star, b_star]
      linarith
    calc (n : ℝ) * Real.log 2 - S.H_M_given_U +
          (-(2 * (n : ℝ) * Real.log 2 - S.H_M_given_U) +
            2 * (n : ℝ) * (Real.log enc.c + a_star * S.D0 + b_star * S.D2))
        = (n : ℝ) * (-(Real.log 2 - 2 * Real.log enc.c) + 2 * a_star * S.D0 + 2 * b_star * S.D2) := by ring
      _ = (n : ℝ) * (-(2 * a_star * d + 2 * (a_star + b_star) * γ_star) + 2 * a_star * S.D0 + 2 * b_star * S.D2) := by
          rw [hcross']
      _ = 2 * (n : ℝ) * (a_star * (S.D0 - d - γ_star) + b_star * (S.D2 - γ_star)) := by ring
  have hConverse : γ_star ≤ max (S.D0 - d) S.D2 := by
    have hnonneg : 0 ≤ 2 * (n : ℝ) * (a_star * (S.D0 - d - γ_star) + b_star * (S.D2 - γ_star)) := by
      rw [← hDecomp]
      linarith
    have hlin : 0 ≤ a_star * (S.D0 - d - γ_star) + b_star * (S.D2 - γ_star) := by
      by_contra hlt
      push Not at hlt
      have hneg : 2 * (n : ℝ) * (a_star * (S.D0 - d - γ_star) + b_star * (S.D2 - γ_star)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by norm_num) hn_pos) hlt
      linarith
    have hmax1 : S.D0 - d - γ_star ≤ max (S.D0 - d) S.D2 - γ_star := by
      linarith [le_max_left (S.D0 - d) S.D2]
    have hmax2 : S.D2 - γ_star ≤ max (S.D0 - d) S.D2 - γ_star := by
      linarith [le_max_right (S.D0 - d) S.D2]
    have hbound : a_star * (S.D0 - d - γ_star) + b_star * (S.D2 - γ_star) ≤
        (a_star + b_star) * (max (S.D0 - d) S.D2 - γ_star) := by
      have ha_le := mul_le_mul_of_nonneg_left hmax1 ha_pos.le
      have hb_le := mul_le_mul_of_nonneg_left hmax2 hb_pos.le
      linarith
    have hab_pos : 0 < a_star + b_star := add_pos ha_pos hb_pos
    nlinarith
  exact ⟨hH_chain, hH_le, hE_Omega, hE_KL, hDecomp, hConverse⟩

end OneShotConverse

end R304S79.MainTheorem

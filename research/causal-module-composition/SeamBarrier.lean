import SeamPrice

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {I J D R M X : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype X]

theorem moving_payoff (A : Kernel I J D) (C : Kernel J J D) (i : I) (f : J → ℝ) :
    ∑ s, (A ⋄ C).p i s * f s - ∑ r, A.p i r * f r =
      ∑ r, ∑ s, A.p i r * C.p r s * (f s - f r) := by
  simp only [serial,sum_mul,mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun s r => A.p i r * C.p r s * f s)]
  simp only [← sum_mul,← mul_sum,C.norm,mul_one]

theorem increasing_jump (A : Kernel I J D) (C : Kernel J J D) (i : I)
    (f : J → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (mono : ∀ r s, 0 < A.p i r → 0 < C.p r s → f r ≤ f s)
    (u : J) (h₀ : f u = 0) (h₁ : ∀ s, 0 < C.p u s → f s = 1) :
    A.p i u ≤ variation ((A ⋄ C).p i) (A.p i) := by
  apply le_trans _ (test_le_variation _ _ f hf)
  rw [moving_payoff]
  have nn (r s) : 0 ≤ A.p i r * C.p r s * (f s - f r) := by
    rcases (A.nn i r).eq_or_lt with e|e
    · simp [← e]
    rcases (C.nn r s).eq_or_lt with g|g
    · simp [← g]
    exact mul_nonneg (mul_nonneg e.le g.le) (sub_nonneg.mpr (mono r s e g))
  apply le_trans _ (single_le_sum (fun r _ => sum_nonneg (fun s _ => nn r s)) (mem_univ u))
  have e : ∑ s, A.p i u * C.p u s = A.p i u := by rw [← mul_sum,C.norm,mul_one]
  exact le_trans e.ge (sum_le_sum fun s _ => by
    rcases (C.nn u s).eq_or_lt with hz|hz
    · simp [← hz]
    · simp [h₀,h₁ s hz])

theorem bill_barrier {A : Kernel I J D} {C : Kernel J J D} {e : ℝ}
    (g : Margin (A ⋄ C) A e) (h : NoLoss C) (i : I) (hi : A.ok i)
    (u : J) (d : D) (n : ℕ) (small : A.peak i u d < n)
    (jump : ∀ s, 0 < C.p u s → n ≤ A.peak i s d) : A.p i u ≤ e := by
  let f : J → ℝ := fun s => if n ≤ A.peak i s d then 1 else 0
  have hf (j) : 0 ≤ f j ∧ f j ≤ 1 := by unfold f; split <;> norm_num
  obtain ⟨_,hv,hs⟩ := g i hi
  rw [suffix_noloss A h] at hv
  have mono (r s) (hr : 0 < A.p i r) (ht : 0 < C.p r s) : f r ≤ f s := by
    have h₀ := (serial_pos A C i s).mpr ⟨r,hr,ht⟩
    have le : A.peak i r d ≤ A.peak i s d :=
      (Nat.le_add_right _ (C.peak r s d)).trans
        ((peak_via A C d hr ht).trans ((hs s h₀).2 d))
    by_cases h₁ : n ≤ A.peak i r d
    · simp [f,h₁,h₁.trans le]
    · simp only [f,ite_eq_right h₁]
      exact (hf s).1
  have h₀ : f u = 0 := ite_eq_right (not_le.mpr small)
  have h₁ : ∀ s, 0 < C.p u s → f s = 1 := fun s hp => ite_eq_left (jump s hp)
  exact (increasing_jump A C i f hf mono u h₀ h₁).trans (le_of_add_le_add_left hv)

/-- A high peak at a second signal forces a jump from every lighter signal with
the same code. The lower bound uses that whole original probability mass. -/
theorem forced_move {A : Kernel I (X × R) D} (ha : ∀ i, A.ok i)
    {f : R → M} {G : Channel M R} {e : ℝ}
    (safe : LedgerSafe A (deterministic f) G)
    (tv : ∀ i, variation (redraw A (deterministic f) G i) (A.p i) ≤ e)
    (i : I) (x : X) (r t : R) (d : D) (same : f r = f t)
    (high : 0 < A.p i (x,t)) (gap : A.peak i (x,r) d < A.peak i (x,t) d) :
    A.p i (x,r) ≤ e := by
  have hm := (margin_decoder A ha (deterministic f) G e).mpr ⟨safe,tv⟩
  apply bill_barrier hm (fun _ => rfl) i (ha i) _ _ _ gap
  rintro ⟨y,s⟩ hs
  obtain ⟨hx,hp⟩ := (row_pos _ _ _).mp hs
  change x = y at hx
  subst y
  obtain ⟨m,hr,hg⟩ := (mix_pos (deterministic f) G r s).mp hp
  have e₀ := (deterministic_pos f _ _).mp hr
  exact (safe m s hg t ((deterministic_pos f t m).mpr (same.symm.trans e₀)) i x high).2 d

theorem contextual_barrier [Fintype I] {A : Kernel I (X × R) D} (ha : ∀ i, A.ok i)
    {f : R → M} {e : ℝ}
    (h : ContextMargin (freeGate X R D) (decoded A (deterministic f) Set.univ) {A} e)
    (i : I) (x : X) (r t : R) (d : D) (same : f r = f t)
    (high : 0 < A.p i (x,t)) (gap : A.peak i (x,r) d < A.peak i (x,t) d) :
    A.p i (x,r) ≤ e := by
  obtain ⟨_,safe,tv⟩ := (price_iff A ha _ e).mp h
  exact forced_move ha safe tv i x r t d same high gap

def rare (billed : Bool) (p : ℝ) (lo : 0 < p) (hi : p < 1) : Kernel Unit (Unit × Bool) Unit where
  p _ z := if z.2 then p else 1-p
  nn _ z := by split; exact lo.le; exact sub_nonneg.mpr hi.le
  norm _ := by simp [Fintype.sum_prod_type]
  ok _ := True
  loss _ := 0
  peak _ z _ := if billed && z.2 then 1 else 0
  empty _ z _ h := by split at h <;> linarith

def collapse : Channel Bool Unit := deterministic (fun _ => ())

theorem rare_charge_exact (p : ℝ) (lo : 0 < p) (hi : p < 1) (e : ℝ) :
    ContextMargin (freeGate Unit Bool Unit) (decoded (rare true p lo hi) collapse Set.univ)
      {rare true p lo hi} e ↔ 1-p ≤ e := by
  constructor
  · intro h
    exact contextual_barrier (A := rare true p lo hi) (fun _ => trivial)
      (f := fun _ => ()) h () () false true () rfl lo (by simp [rare])
  · intro h
    rw [price_iff _ (fun _ => trivial)]
    refine ⟨deterministic (fun _ => true),?_,?_⟩
    · intro m s hs r _ i x _
      have e₀ : true = s := (deterministic_pos _ _ _).mp hs
      subst s
      refine ⟨lo,?_⟩
      intro d
      cases r <;> simp [rare]
    · intro i
      simp [redraw,variation,Fintype.sum_prod_type,collapse,deterministic,rare]
      rw [max_eq_left (by linarith),max_eq_right (by linarith)]
      linarith

theorem rare_free_exact (p : ℝ) (lo : 0 < p) (hi : p < 1) :
    ContextMargin (freeGate Unit Bool Unit) (decoded (rare false p lo hi) collapse Set.univ)
      {rare false p lo hi} 0 := by
  let G : Channel Unit Bool :=
    { p := fun _ s => if s then p else 1-p
      nn := by intro _ s; split; exact lo.le; exact sub_nonneg.mpr hi.le
      rows := by intro _; simp }
  rw [price_iff _ (fun _ => trivial)]
  refine ⟨G,?_,?_⟩
  · intro m s _ r _ i x _
    constructor
    · cases s
      · exact sub_pos.mpr hi
      · exact lo
    · intro d
      simp [rare]
  · intro i
    have he : redraw (rare false p lo hi) collapse G i = (rare false p lo hi).p i := by
      funext z
      simp only [redraw,collapse,deterministic,rare,G,Fintype.sum_bool]
      simp
      split <;> ring
    rw [he,variation_same]

end Seam

#print axioms Seam.moving_payoff
#print axioms Seam.increasing_jump
#print axioms Seam.bill_barrier
#print axioms Seam.forced_move
#print axioms Seam.contextual_barrier
#print axioms Seam.rare_charge_exact
#print axioms Seam.rare_free_exact

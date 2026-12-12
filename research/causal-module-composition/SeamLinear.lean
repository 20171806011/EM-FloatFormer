import SeamPrice

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {I J X R M D : Type} [Fintype J] [Fintype X] [Fintype R] [Fintype M]

def coveredMass (p q : J → ℝ) := ∑ j, min (p j) (q j)

theorem covered_exact (p q : J → ℝ) (h : ∑ j, p j = 1) :
    variation p q + coveredMass p q = 1 := by
  unfold variation coveredMass
  rw [← sum_add_distrib,← h]
  apply sum_congr rfl
  intro j _
  rcases le_total (p j) (q j) with le|ge
  · rw [min_eq_left le,max_eq_right (sub_nonpos.mpr le),zero_add]
  rw [min_eq_right ge,max_eq_left (sub_nonneg.mpr ge),sub_add_cancel]

theorem covered_symm (p q : J → ℝ) : coveredMass p q = coveredMass q p :=
  sum_congr rfl fun _ _ => min_comm _ _

def grouped (A : Kernel I (X × R) D) (F : Channel R M) (i : I) (x : X) (m : M) :=
  ∑ r, A.p i (x,r) * F.p r m

def delivered (A : Kernel I (X × R) D) (F : Channel R M) (g : M → R → ℝ)
    (i : I) (z : X × R) : ℝ := ∑ m, grouped A F i z.1 m * g m z.2

theorem grouped_nn (A : Kernel I (X × R) D) (F : Channel R M) (i : I) (x : X) (m : M) :
    0 ≤ grouped A F i x m := sum_nonneg fun _ _ => mul_nonneg (A.nn _ _) (F.nn _ _)

theorem delivered_redraw (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R) (i : I) :
    delivered A F G.p i = redraw A F G i := by
  funext z
  simp only [delivered,grouped,redraw,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem redraw_norm (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R) (i : I) :
    ∑ z, redraw A F G i z = 1 := by rw [← redraw_eq];exact Kernel.norm _ _

theorem redraw_nn (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R) (i : I)
    (z : X × R) : 0 ≤ redraw A F G i z := by rw [← redraw_eq];exact Kernel.nn _ _ _

/-- Substochastic decoder variables g. The missing mass will be placed on eligible outputs.
Here y lower bounds the per-entry mass shared by old and reconstructed experiments. -/
def LP (A : Kernel I (X × R) D) (F : Channel R M) (hit : ℝ) : Prop :=
  ∃ g : M → R → ℝ, ∃ y : I → X × R → ℝ,
    (∀ m r, 0 ≤ g m r ∧ (0 < g m r → Eligible A F m r)) ∧
    (∀ m, ∑ r, g m r ≤ 1) ∧
    (∀ i z, 0 ≤ y i z ∧ y i z ≤ A.p i z ∧ y i z ≤ delivered A F g i z) ∧
    ∀ i, hit ≤ ∑ z, y i z

def Serviceable (A : Kernel I (X × R) D) (F : Channel R M) : Prop :=
  ∀ m, ∃ r, Eligible A F m r

theorem fill_decoder {A : Kernel I (X × R) D} {F : Channel R M}
    {g : M → R → ℝ} (has : Serviceable A F)
    (hg : ∀ m r, 0 ≤ g m r ∧ (0 < g m r → Eligible A F m r)) (hs : ∀ m, ∑ r, g m r ≤ 1) :
    ∃ G : Channel M R, LedgerSafe A F G ∧ ∀ m r, g m r ≤ G.p m r := by
  let f := fun m => Classical.choose (has m)
  let G : Channel M R :=
    { p := fun m r => g m r + if f m = r then 1 - ∑ t, g m t else 0
      nn := by
        intro m r
        apply add_nonneg (hg m r).1
        split
        · exact sub_nonneg.mpr (hs m)
        · exact le_rfl
      rows := by intro m; simp [sum_add_distrib] }
  refine ⟨G,?_,?_⟩
  · intro m r h
    by_cases e : f m = r
    · subst r
      exact Classical.choose_spec (has m)
    · exact (hg m r).2 (by simpa [G,e] using h)
  · intro m r
    change g m r ≤ g m r + _
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr (hs m)
    · exact le_rfl

theorem lp_iff (A : Kernel I (X × R) D) (F : Channel R M) (e : ℝ) :
    Serviceable A F ∧ LP A F (1-e) ↔
      ∃ G : Channel M R, LedgerSafe A F G ∧ ∀ i, variation (redraw A F G i) (A.p i) ≤ e := by
  constructor
  · rintro ⟨has,g,y,hg,hs,hy,hh⟩
    obtain ⟨G,safe,large⟩ := fill_decoder has hg hs
    refine ⟨G,safe,?_⟩
    intro i
    have h : 1-e ≤ coveredMass (redraw A F G i) (A.p i) := by
      apply le_trans (hh i)
      unfold coveredMass
      apply sum_le_sum
      intro z _
      refine le_min ?_ (hy i z).2.1
      rw [← delivered_redraw]
      apply le_trans (hy i z).2.2
      unfold delivered
      exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (large m z.2) (grouped_nn A F i z.1 m)
    linarith [covered_exact (redraw A F G i) (A.p i) (redraw_norm A F G i)]
  · rintro ⟨G,safe,hv⟩
    constructor
    · intro m
      obtain ⟨r,hr⟩ := channel_some G m
      exact ⟨r,safe m r hr⟩
    · let y := fun i z => min (redraw A F G i z) (A.p i z)
      refine ⟨G.p,y,fun m r => ⟨G.nn m r,safe m r⟩,fun m => (G.rows m).le,?_,?_⟩
      · intro i z
        rw [delivered_redraw]
        exact ⟨le_min (redraw_nn _ _ _ _ _) (A.nn _ _),min_le_right _ _,min_le_left _ _⟩
      · intro i
        change 1-e ≤ coveredMass (redraw A F G i) (A.p i)
        linarith [hv i,covered_exact (redraw A F G i) (A.p i) (redraw_norm A F G i)]

theorem contextual_lp [Fintype I] (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i)
    (F : Channel R M) (e : ℝ) :
    ContextMargin (freeGate X R D) (decoded A F Set.univ) {A} e ↔
      Serviceable A F ∧ LP A F (1-e) := by rw [price_iff A ha,lp_iff]

end Seam

#print axioms Seam.covered_exact
#print axioms Seam.covered_symm
#print axioms Seam.grouped_nn
#print axioms Seam.delivered_redraw
#print axioms Seam.redraw_norm
#print axioms Seam.redraw_nn
#print axioms Seam.fill_decoder
#print axioms Seam.lp_iff
#print axioms Seam.contextual_lp

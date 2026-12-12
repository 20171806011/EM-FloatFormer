import CarryLaw

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J]

def odds (A : Pair I) (i : I) : ℝ := A.left.p i / A.right.p i
def profile (A : Pair I) (t : ℝ) := tail A 1 t
def Weaker (A : Pair I) (B : Pair J) : Prop := ∀ t : ℝ, 0 ≤ t → profile A t ≤ profile B t
def knots (A : Pair I) : Finset ℝ := insert 0 (univ.image (odds A))

theorem odds_nonneg (A : Pair I) (i : I) : 0 ≤ odds A i :=
  div_nonneg (A.left.nn i) (A.right.nn i)

theorem odds_back {A : Pair I} (s : Shared A) (i : I) :
    A.right.p i * odds A i = A.left.p i := by
  rcases (A.right.nn i).eq_or_lt with h|h
  · have z : A.left.p i = 0 :=
      le_antisymm (le_of_not_gt fun y => (s i y).ne h) (A.left.nn i)
    rw [← h,zero_mul,z]
  exact mul_div_cancel₀ _ h.ne'

theorem odds_mean {A : Pair I} (s : Shared A) : value A.right (odds A) = 1 := by
  simp only [value,odds_back s,A.left.total]

theorem odds_profile {A : Pair I} (s : Shared A) (z : ℝ) :
    value A.right (fun i => pp (odds A i - z)) = profile A z := by
  simp only [value,profile,tail,one_mul]
  apply sum_congr rfl
  intro i _
  rw [← pp_mul (A.right.nn i),mul_sub,odds_back s,mul_comm _ z]

theorem knot_zero (A : Pair I) : 0 ∈ knots A := mem_insert_self _ _
theorem knot_odds (A : Pair I) (i : I) : odds A i ∈ knots A :=
  mem_insert_of_mem (mem_image_of_mem (odds A) (mem_univ i))

theorem knot_nonneg {A : Pair I} {t : ℝ} (h : t ∈ knots A) : 0 ≤ t := by
  rcases mem_insert.mp h with r|r
  · exact r.ge
  obtain ⟨i,_,rfl⟩ := mem_image.mp r
  exact odds_nonneg _ _

theorem profile_nonneg (A : Pair I) (t : ℝ) : 0 ≤ profile A t :=
  sum_nonneg fun _ _ => pp_nonneg _

theorem profile_drop (A : Pair I) {t u : ℝ} (h : t ≤ u) : profile A u ≤ profile A t :=
  sum_le_sum fun i _ => pp_mono (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h (A.right.nn i)))

theorem before_after (A : Pair I) {t : ℝ} (nt : 0 ≤ t) :
    (∃ x ∈ knots A, x ≤ t ∧ ∀ i, odds A i ≤ x) ∨
    (∃ x ∈ knots A, ∃ y ∈ knots A, x ≤ t ∧ t ≤ y ∧
      ∀ i, odds A i ≤ x ∨ y ≤ odds A i) := by
  let low := (knots A).filter fun x => x ≤ t
  let high := (knots A).filter fun x => t ≤ x
  have non : low.Nonempty := ⟨0,mem_filter.mpr ⟨knot_zero _,nt⟩⟩
  let x := low.max' non
  have lowx : x ∈ knots A ∧ x ≤ t := mem_filter.mp (low.max'_mem non)
  have p (i : I) (h : odds A i ≤ t) : odds A i ≤ x :=
    le_max' _ _ (mem_filter.mpr ⟨knot_odds A i,h⟩)
  by_cases ne : high.Nonempty
  · let y := high.min' ne
    have highy : y ∈ knots A ∧ t ≤ y := mem_filter.mp (high.min'_mem ne)
    right
    refine ⟨x,lowx.1,y,highy.1,lowx.2,highy.2,?_⟩
    intro i
    rcases le_total (odds A i) t with h|h
    · exact Or.inl (p i h)
    · exact Or.inr (min'_le _ _ (mem_filter.mpr ⟨knot_odds A i,h⟩))
  left
  refine ⟨x,lowx.1,lowx.2,?_⟩
  intro i
  apply p
  exact le_of_not_gt fun h => ne ⟨_,mem_filter.mpr ⟨knot_odds A i,h.le⟩⟩

theorem above_last {A : Pair I} (sa : Shared A) {x : ℝ} (h : ∀ i, odds A i ≤ x) :
    profile A x = 0 := by
  rw [← odds_profile sa,value]
  exact sum_eq_zero fun i _ => by rw [pp_zero _ (sub_nonpos.mpr (h i)),mul_zero]

theorem chord_raw {x t y z : ℝ} (a : x ≤ t) (b : t ≤ y) :
    (y-x)*pp (z-t) ≤ (y-t)*pp (z-x)+(t-x)*pp (z-y) := by
  rw [← pp_mul (sub_nonneg.mpr (a.trans b)),← pp_mul (sub_nonneg.mpr b),
    ← pp_mul (sub_nonneg.mpr a)]
  rw [show (y-x)*(z-t) = (y-t)*(z-x)+(t-x)*(z-y) by ring]
  exact pp_add _ _

theorem chord_clear {x t y z : ℝ} (a : x ≤ t) (b : t ≤ y) (c : z ≤ x ∨ y ≤ z) :
    (y-x)*pp (z-t) = (y-t)*pp (z-x)+(t-x)*pp (z-y) := by
  rcases c with g|g
  · rw [pp_zero _ (sub_nonpos.mpr (g.trans a)),pp_zero _ (sub_nonpos.mpr g),
        pp_zero _ (sub_nonpos.mpr (g.trans (a.trans b)))]
    ring
  · rw [pp_id _ (sub_nonneg.mpr (b.trans g)),pp_id _ (sub_nonneg.mpr (a.trans (b.trans g))),
        pp_id _ (sub_nonneg.mpr g)]
    ring

theorem profile_chord {A : Pair I} (sa : Shared A) {x t y : ℝ} (a : x ≤ t) (b : t ≤ y) :
    (y-x)*profile A t ≤ (y-t)*profile A x + (t-x)*profile A y := by
  simp only [← odds_profile sa,← val_mul,← val_add]
  exact val_mono _ fun _ => chord_raw a b

theorem profile_linear {A : Pair I} (sa : Shared A) {x t y : ℝ} (a : x ≤ t) (b : t ≤ y)
    (c : ∀ i, odds A i ≤ x ∨ y ≤ odds A i) :
    (y-x)*profile A t = (y-t)*profile A x + (t-x)*profile A y := by
  simp only [← odds_profile sa,← val_mul,← val_add]
  exact congrArg (value A.right) (funext fun i => chord_clear a b (c i))

/-- Only the envelope knots are needed. The candidate probabilities can be
variables in a linear feasibility problem. -/
theorem finite_profile {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B) :
    Weaker A B ↔ ∀ t ∈ knots B, profile A t ≤ profile B t := by
  refine ⟨fun h t k => h t (knot_nonneg k),?_⟩
  intro h t nt
  rcases before_after B nt with ⟨x,k,l,z⟩ | ⟨x,k,y,j,l,r,z⟩
  · exact (profile_drop A l).trans ((h x k).trans
      ((above_last sb z).le.trans (profile_nonneg _ _)))
  rcases (l.trans r).eq_or_lt with q|q
  · have xt : x = t := by linarith
    exact xt ▸ h x k
  apply le_of_mul_le_mul_left _ (sub_pos.mpr q)
  rw [profile_linear sb l r z]
  exact (profile_chord sa l r).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h x k) (sub_nonneg.mpr r))
    (mul_le_mul_of_nonneg_left (h y j) (sub_nonneg.mpr l)))

end Carry

#print axioms Carry.odds_nonneg
#print axioms Carry.odds_back
#print axioms Carry.odds_mean
#print axioms Carry.odds_profile
#print axioms Carry.knot_zero
#print axioms Carry.knot_odds
#print axioms Carry.knot_nonneg
#print axioms Carry.profile_nonneg
#print axioms Carry.profile_drop
#print axioms Carry.before_after
#print axioms Carry.above_last
#print axioms Carry.chord_raw
#print axioms Carry.chord_clear
#print axioms Carry.profile_chord
#print axioms Carry.profile_linear
#print axioms Carry.finite_profile

import CarryFit

open Finset
open scoped Classical
noncomputable section
namespace Carry

abbrev Risk := ℝ → ℝ → ℝ

structure Shape (V : Risk) : Prop where
  scale : ∀ w u v, 0 ≤ w → V (w*u) (w*v) = w*V u v
  join : ∀ u v x y, V (u+x) (v+y) ≤ V u v + V x y
  grow : ∀ u w v, u ≤ w → V u v ≤ V w v

def endRisk : Risk := fun u v => pp (u-v)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def step (A : Pair I) (V : Risk) : Risk :=
  fun u v => ∑ i, V (u*A.left.p i) (v*A.right.p i)

theorem end_shape : Shape endRisk := by
  unfold endRisk
  constructor
  · intro w u v nw
    rw [← mul_sub,pp_mul nw]
  · intro u v x y
    rw [show u+x-(v+y) = (u-v)+(x-y) by ring]
    exact pp_add _ _
  · exact fun _ _ _ h => pp_mono (sub_le_sub h le_rfl)

theorem end_step (A : Pair I) : step A endRisk = tail A := rfl

theorem step_shape (A : Pair I) {V : Risk} (h : Shape V) : Shape (step A V) := by
  constructor
  · intro w u v n
    simp only [step,mul_assoc,h.scale _ _ _ n,mul_sum]
  · intro u v x y
    simp only [step,add_mul,← sum_add_distrib]
    exact sum_le_sum fun _ _ => h.join _ _ _ _
  · intro u w v le
    exact sum_le_sum fun i _ => h.grow _ _ _ (mul_le_mul_of_nonneg_right le (A.left.nn _))

theorem shape_ray {V : Risk} (h : Shape V) (u v : ℝ) :
    ConvexRay (fun x => V (u*x) v) := by
  intro x y z _ xy yz
  rw [← h.scale _ _ _ (sub_nonneg.mpr (xy.trans yz)),
      ← h.scale _ _ _ (sub_nonneg.mpr yz),← h.scale _ _ _ (sub_nonneg.mpr xy)]
  apply le_trans _ (h.join _ _ _ _)
  exact le_of_eq (by congr 1 <;> ring)

theorem step_odds {A : Pair I} (s : Shared A) {V : Risk} (h : Shape V) (u v : ℝ) :
    step A V u v = value A.right (fun i => V (u*odds A i) v) := by
  unfold step value
  apply sum_congr rfl
  intro i _
  rw [← h.scale _ _ _ (A.right.nn _), mul_left_comm,odds_back s,mul_comm _ v]

theorem step_mono {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B)
    (l : Weaker A B) {V : Risk} (h : Shape V) {u : ℝ} (nu : 0 ≤ u) (v : ℝ) :
    step A V u v ≤ step B V u v := by
  rw [step_odds sa h,step_odds sb h]
  exact convex_below sa sb l _ (shape_ray h u v)
    fun _ _ g => h.grow _ _ _ (mul_le_mul_of_nonneg_left g nu)

theorem all_shapes {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B) :
    Weaker A B ↔ ∀ V : Risk, Shape V → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      step A V u v ≤ step B V u v := by
  refine ⟨fun w _ s _ v n _ => step_mono sa sb w s n v,?_⟩
  exact fun h v n => h _ end_shape 1 v zero_le_one n

end Carry

#print axioms Carry.end_shape
#print axioms Carry.end_step
#print axioms Carry.step_shape
#print axioms Carry.shape_ray
#print axioms Carry.step_odds
#print axioms Carry.step_mono
#print axioms Carry.all_shapes

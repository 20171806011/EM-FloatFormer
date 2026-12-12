import CarryPlan
import CarrySharp

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem profile_zero (A : Pair I) : profile A 0 = 1 := by
  unfold profile tail
  simp only [one_mul,zero_mul,sub_zero,pp_id _ (A.left.nn _),A.left.total]

theorem fixed_order {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B)
    (h : Weaker A B) (C : Pair K) : fixed C A ≤ fixed C B := by
  rw [fixed_swap C A,fixed_swap C B]
  simpa only [step,fixed,one_mul,endRisk,tail] using
    step_mono sa sb h (step_shape C end_shape) zero_le_one 1

theorem tail_scaled (A : Pair I) {a : ℝ} (h : 0 ≤ a) (z : ℝ) :
    tail A a (a*z) = a * profile A z := by
  simpa only [mul_one,profile] using tail_scale A h 1 z

theorem tail_off (A : Pair I) {u v : ℝ} (e : ∀ i, u*A.left.p i ≤ v*A.right.p i) :
    tail A u v = 0 :=
  sum_eq_zero fun i _ => pp_zero _ (sub_nonpos.mpr (e i))

theorem tail_cap (A : Pair I) {u v : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) :
    tail A u v ≤ u := by
  rw [tail_overlap]
  exact sub_le_self _ (sum_nonneg fun i _ =>
    le_min (mul_nonneg a (A.left.nn _)) (mul_nonneg b (A.right.nn _)))

/-- A supported binary prefix detects any strict violation. Above odds one the
unused branch has a small but positive right mass. -/
theorem isolate_at (A : Pair I) (B : Pair J) {z : ℝ} (nz : 0 < z)
    (bad : profile B z < profile A z) :
    ∃ C : Pair Bool, Shared C ∧ fixed C B < fixed C A := by
  rcases le_or_gt z 1 with z1|z1
  · let C : Pair Bool := ⟨toss 1 zero_le_one le_rfl,toss z nz.le z1⟩
    have s : Shared C := by
      intro i p
      cases i
      · change 0 < 1-(1:ℝ) at p
        linarith
      · exact nz
    have zero {X : Type} [Fintype X] (T : Pair X) :
        tail T (1-1) (1-z) = 0 := by
      apply tail_off
      intro i
      rw [sub_self,zero_mul]
      exact mul_nonneg (sub_nonneg.mpr z1) (T.right.nn i)
    refine ⟨C,s,?_⟩
    simp only [fixed,Fintype.sum_bool,C,toss_true,toss_false,zero,add_zero]
    exact bad
  let e := (profile A z - profile B z)/2
  have ne : 0 < e := by unfold e; linarith
  let a := 1/(z+e)
  have p : 0 < z+e := by linarith
  have na : 0 < a := div_pos zero_lt_one p
  have ca : a < 1 := (div_lt_iff₀ p).mpr (by linarith)
  have eq : a*(z+e) = 1 := div_mul_cancel₀ _ p.ne'
  have cb : a*z < 1 := by linarith only [eq,mul_pos na ne]
  let C : Pair Bool := ⟨toss a na.le ca.le,toss (a*z) (mul_pos na nz).le cb.le⟩
  have s : Shared C := by
    intro i _
    cases i
    · exact sub_pos.mpr cb
    · exact mul_pos na nz
  refine ⟨C,s,?_⟩
  simp only [fixed,Fintype.sum_bool,C,toss_true,toss_false,tail_scaled A na.le z,
      tail_scaled B na.le z]
  have u := tail_cap B (sub_nonneg.mpr ca.le) (sub_nonneg.mpr cb.le)
  have l := (pp_large _).trans (tail_floor A (1-a) (1-a*z))
  have x := mul_pos na ne
  unfold e at x eq
  linarith only [x,eq,u,l]

/-- Equality or dominance of full profiles is exactly what every supported
binary experiment placed before a component can detect using ordinary TV. -/
theorem binary_prefix_complete {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B) :
    (∀ C : Pair Bool, Shared C → fixed C A ≤ fixed C B) ↔ Weaker A B := by
  refine ⟨?_,fun h C _ => fixed_order sa sb h C⟩
  intro h t n
  rcases n.eq_or_lt with e|e
  · rw [← e,profile_zero,profile_zero]
  by_contra! g
  obtain ⟨C,k,v⟩ := isolate_at A B e g
  exact (h C k).not_gt v

theorem finite_complete {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B) :
    (∀ C : Pair Bool, Shared C → fixed C A ≤ fixed C B) ↔
      ∀ z ∈ knots B, profile A z ≤ profile B z :=
  (binary_prefix_complete sa sb).trans (finite_profile sa sb)

theorem suffix_substitution {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B) :
    (∀ C : Pair Bool, Shared C → fixed C A ≤ fixed C B) ↔
      ∀ (K : Type) [Fintype K] (t : Plan K) (u v : ℝ), 0 ≤ u → 0 ≤ v →
        step A (limit t) u v ≤ step B (limit t) u v := by
  rw [binary_prefix_complete sa sb]
  refine ⟨fun h _ _ t _ v n _ => step_mono sa sb h (plan_shape t) n v,?_⟩
  exact fun k t n => k Bool .stop 1 t zero_le_one n

end Carry

#print axioms Carry.profile_zero
#print axioms Carry.fixed_order
#print axioms Carry.tail_scaled
#print axioms Carry.tail_off
#print axioms Carry.tail_cap
#print axioms Carry.isolate_at
#print axioms Carry.binary_prefix_complete
#print axioms Carry.finite_complete
#print axioms Carry.suffix_substitution

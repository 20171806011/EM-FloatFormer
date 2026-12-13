import CarryMirror
import CarryBalance

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} [Fintype I] {c d : ℝ} {b : ℕ}

theorem two_limits {x y : ℝ} (h : c < 1) (e : 0 ≤ d) :
    (∃ w : ℝ, 0 ≤ w ∧ w ≤ d ∧ x ≤ d-w+w*c ∧ y ≤ c*(d-w)+w) ↔
      x ≤ d ∧ y ≤ d ∧ x+y ≤ (1+c)*d := by
  constructor
  · rintro ⟨w,u,v,l,r⟩
    exact ⟨by linarith [mul_le_mul_of_nonneg_left h.le u],
      by linarith [mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr v)],by linarith⟩
  rintro ⟨u,v,k⟩
  rcases le_or_gt y (c*d) with m|m
  · exact ⟨0,le_rfl,e,by linarith,by linarith⟩
  let w := (y-c*d)/(1-c)
  have q := sub_pos.mpr h
  have p : 0 < w := div_pos (sub_pos.mpr m) q
  have g : w*(1-c) = y-c*d := div_mul_cancel₀ _ q.ne'
  exact ⟨w,p.le,(div_le_iff₀ q).mpr (by linarith),by linarith,by linarith⟩

theorem mirror_margin (A : Pair I) (p : 0 < c) (h : c < 1)
    (s : Shared A) (e : 0 ≤ d) :
    ContextBound (fun _ : Unit => A) (mirror p) d ↔
      deficit A c ≤ d ∧ deficit (flipPair A) c ≤ d ∧
        deficit A c + deficit (flipPair A) c ≤ (1+c)*d := by
  rw [all_margins e (fun _ => s) (mirror_shared p),← two_limits h e,deficit_price]
  have w : deficit (flipPair A) c = tail A c 1 := rfl
  rw [w]
  constructor
  · rintro ⟨w,u,v,k⟩
    exact ⟨w,u,v,(mirror_tests _ p h.le (sub_nonneg.mpr v)).mp (k ())⟩
  rintro ⟨w,u,v,k⟩
  exact ⟨w,u,v,fun _ => (mirror_tests _ p h.le (sub_nonneg.mpr v)).mpr k⟩

theorem mirror_premium (A : Pair I) (p : 0 < c) (h : c ≤ 1) :
    premium A (mirror p) = (deficit A c + deficit (flipPair A) c)/(1+c) := by
  have n : 0 < 1+c := by linarith
  have m : 0 ≤ 1/(1+c) := by positivity
  have w : c/(1+c) = (1/(1+c))*c := by ring
  have r : tv (mirror p) = (1-c)/(1+c) := by
    have l : 0 ≤ 1/(1+c)-c/(1+c) := sub_nonneg.mpr (div_le_div_of_nonneg_right h n.le)
    rw [tv,tail,Fintype.sum_bool]
    simp only [mirror,ite_true,Bool.false_eq_true,ite_false,one_mul,pp_id _ l,
      pp_zero _ (sub_nonpos.mpr (sub_nonneg.mp l)),add_zero,sub_div]
  have k : tail A (c/(1+c)) (1/(1+c)) = (1/(1+c))*tail A c 1 := by
    rw [← tail_scale _ m,mul_one,← w]
  rw [premium,fixed_swap,fixed,Fintype.sum_bool,r,deficit_price]
  change tail A (1/(1+c)) (c/(1+c)) + tail A (c/(1+c)) (1/(1+c)) - (1-c)/(1+c) =
    (profile A c - (1-c) + tail A c 1)/(1+c)
  rw [k,w,tail_scaled _ m,profile]
  ring

def symmetricBox (h : 2 ≤ b) :=
  mirror (show (0:ℝ) < 1/b from div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < b)))

theorem symmetric_gap (A : Pair I) (h : 2 ≤ b) :
    premium A (symmetricBox h) ≤ d ↔ leftCost b A + rightCost b A ≤ (b+1:ℝ)*d := by
  have u : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have r : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have v : (1:ℝ)/b < 1 := (div_lt_iff₀ u).mpr (by linarith)
  rw [symmetricBox,mirror_premium _ _ v.le,div_le_iff₀ (by positivity),leftCost,rightCost,
    ← mul_add,← le_div_iff₀' u]
  ring_nf
  rw [mul_inv_cancel₀ u.ne',one_mul,add_comm d]

theorem symmetric_margin (A : Pair I) (h : 2 ≤ b) (s : Shared A) (e : 0 ≤ d) :
    ContextBound (fun _ : Unit => A) (symmetricBox h) d ↔
      leftCost b A ≤ b*d ∧ rightCost b A ≤ b*d ∧
        leftCost b A+rightCost b A ≤ (b+1:ℝ)*d := by
  have u : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have r : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have v : (1:ℝ)/b < 1 := (div_lt_iff₀ u).mpr (by linarith)
  rw [← symmetric_gap A h,symmetricBox,mirror_margin _ _ v s e,
    mirror_premium _ _ v.le,div_le_iff₀ (by positivity),mul_comm d,leftCost,rightCost,
    mul_le_mul_iff_right₀ u,mul_le_mul_iff_right₀ u]

end Carry

#print axioms Carry.two_limits
#print axioms Carry.mirror_margin
#print axioms Carry.mirror_premium
#print axioms Carry.symmetric_gap
#print axioms Carry.symmetric_margin

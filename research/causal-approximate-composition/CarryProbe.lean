import CarryRoom

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K E : Type} [Fintype I] [Fintype J] [Fintype K]

def gapAt (A : Pair I) (B : Pair J) (z : ℝ) := profile A z - profile B z

/-- A public binary prefix, followed by an input that may depend on that
outcome. Both sides use the same rule. No further calls are needed. -/
def BinaryBound (A : E → Pair I) (B : Pair J) (d : ℝ) :=
  ∀ C : Pair Bool, Shared C → ∀ f : Bool → E,
    (∑ i, tail (A (f i)) (C.left.p i) (C.right.p i)) ≤ fixed C B + d

variable {A : E → Pair I} {B : Pair J} {d : ℝ}

theorem probe_low (n : 0 ≤ d) (h : BinaryBound A B d) (e : E)
    {x : ℝ} (p : 0 ≤ x) (b : x ≤ 1) : gapAt (A e) B x ≤ d := by
  rcases p.eq_or_lt with z|z
  · rw [gapAt,← z,profile_zero,profile_zero,sub_self]
    exact n
  let C : Pair Bool := ⟨toss 1 zero_le_one le_rfl,toss x p b⟩
  have s : Shared C := by
    intro i t
    cases i
    · change 0 < 1-(1:ℝ) at t
      linarith
    · exact z
  have w (K : Type) [Fintype K] (T : Pair K) : tail T (1-1) (1-x) = 0 := by
    apply tail_off
    intro i
    rw [sub_self,zero_mul]
    exact mul_nonneg (sub_nonneg.mpr b) (T.right.nn i)
  have g := h C s (fun _ => e)
  simp only [fixed,Fintype.sum_bool,C,toss_true,toss_false,w,add_zero] at g
  unfold gapAt profile
  linarith

/-- The zero endpoint corresponds to an unsupported atom. Perturb the
complementary mass explicitly so every separating probe is still supported. -/
theorem probe_high (n : 0 ≤ d) (h : BinaryBound A B d) (e : E)
    {y : ℝ} (b : 1 < y) : gapAt (A e) B y ≤ d*y := by
  by_contra! bad
  let v := (gapAt (A e) B y-d*y)/(2*(1+d))
  have k : 0 < 2*(1+d) := by linarith
  have nv : 0 < v := div_pos (sub_pos.mpr bad) k
  have eq : v*(2*(1+d)) = gapAt (A e) B y-d*y := div_mul_cancel₀ _ k.ne'
  let a := 1/(y+v)
  have pos : 0 < y+v := by linarith
  have na : 0 < a := div_pos zero_lt_one pos
  have ca : a < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  have u : a*(y+v) = 1 := div_mul_cancel₀ _ pos.ne'
  have cb : a*y < 1 := by linarith only [u,mul_pos na nv]
  have ny : 0 < y := by linarith
  let C : Pair Bool := ⟨toss a na.le ca.le,toss (a*y) (mul_pos na ny).le cb.le⟩
  have s : Shared C := by
    intro i _
    cases i
    · exact sub_pos.mpr cb
    · exact mul_pos na ny
  have g := h C s (fun _ => e)
  simp only [fixed,Fintype.sum_bool,C,toss_true,toss_false,tail_scaled _ na.le y] at g
  have top := tail_cap B (sub_nonneg.mpr ca.le) (sub_nonneg.mpr cb.le)
  have bot := (pp_large _).trans (tail_floor (A e) (1-a) (1-a*y))
  unfold gapAt at eq
  linarith only [g,top,bot,u,congrArg (fun w => d*w) u,congrArg (fun w => a*w) eq,
    mul_pos (mul_pos na nv) k]

theorem probe_cross (n : 0 ≤ d) (h : BinaryBound A B d) (e f : E)
    {x y : ℝ} (p : 0 ≤ x) (b : x < 1) (c : 1 < y) :
    (y-1)*gapAt (A e) B x + (1-x)*gapAt (A f) B y ≤ (y-x)*d := by
  rcases p.eq_or_lt with z|z
  · rw [← z,gapAt,profile_zero,profile_zero]
    linarith [probe_high n h f c]
  let a := (y-1)/(y-x)
  let w := (1-x)/(y-x)
  have t := sub_pos.mpr (b.trans c)
  have na : 0 < a := div_pos (sub_pos.mpr c) t
  have nw : 0 < w := div_pos (sub_pos.mpr b) t
  have g : a*(y-x) = y-1 := div_mul_cancel₀ _ t.ne'
  have j : w*(y-x) = 1-x := div_mul_cancel₀ _ t.ne'
  have e1 : 1-a = w := by
    exact mul_right_cancel₀ t.ne' (by linarith)
  have e2 : 1-a*x = w*y := by
    exact mul_right_cancel₀ t.ne' (by
      linarith only [congrArg (fun z => x*z) g,congrArg (fun z => y*z) j])
  have l : a ≤ 1 := by linarith
  have m : a*x ≤ 1 := by linarith [mul_pos nw (lt_trans zero_lt_one c)]
  let C : Pair Bool := ⟨toss a na.le l,toss (a*x) (mul_pos na z).le m⟩
  have s : Shared C := by
    intro i _
    cases i
    · change 0 < 1-a*x
      rw [e2]
      exact mul_pos nw (lt_trans zero_lt_one c)
    · exact mul_pos na z
  have r := h C s (fun i => if i then e else f)
  simp only [fixed,Fintype.sum_bool,C,toss_true,toss_false,ite_true,Bool.false_eq_true,
    ite_false,e1,e2,tail_scaled _ na.le x,tail_scaled _ nw.le y] at r
  have k : a*gapAt (A e) B x + w*gapAt (A f) B y ≤ d := by
    unfold gapAt
    linarith
  rw [← g,← j]
  linarith only [mul_le_mul_of_nonneg_left k t.le]

end Carry

#print axioms Carry.probe_low
#print axioms Carry.probe_high
#print axioms Carry.probe_cross

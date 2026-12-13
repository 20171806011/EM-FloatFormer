import Risk
noncomputable section
namespace Reference

def gain (w : ℝ) := 2*w-1
def mid (z : XY) := (z.1+z.2)/2
def skew (w : ℝ) (z : XY) := gain w*|z.1-z.2| /2
def advantage (w : ℝ) (z : XY) := best (1/2) z-best w z
def credit (w : ℝ) (z : XY) (t : ℝ) := max 0 (skew w z-|mid z-t|)
def limit (w : ℝ) := max (gain w/3) (gain w-1/3)/8

theorem no_read (w : ℝ) (z : XY) (R : Bool → Bool) :
    risk w z (fun _ => R) = risk (1/2) z (fun _ => R) := by
  cases f : R false <;> cases t : R true <;>
    simp [risk,sum4,cond,cost,readAt,linear,orient,coord,normalize,f,t] <;> ring

theorem no_reference_floor (w : ℝ) (z : XY) (R : Bool → Bool) :
    advantage w z ≤ regret w z (fun _ => R) := by
  rw [advantage,regret,no_read]
  exact sub_le_sub_right (optimal _ _ _) _

theorem bare_opt (w : ℝ) (z : XY) :
    regret w z (fun _ => act (mid z)) = advantage w z := by
  have u : (fun _ : Bool => act (mid z)) = answer (1/2) z := by
    funext r j
    have k : readAt (1/2) z r = mid z := by
      cases r <;> simp [readAt,linear,coord,orient,mid] <;> ring
    exact (congrArg (fun x => act x j) k).symm
  rw [regret,no_read,u]
  rfl

theorem min_cost (x : ℝ) (j : Bool) :
    2*cond x j (act x j) = normalize (threshold j)+normalize x -
      2*normalize (threshold j)*normalize x - |x-threshold j|/2 := by
  by_cases l : threshold j ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr l),act,decide_eq_true l]
    simp only [cond,cost,normalize,ite_true]
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge l)),act,decide_eq_false l]
  simp only [cond,cost,normalize,Bool.false_eq_true,ite_false]
  ring

theorem abs_pair (a b : ℝ) : |a+b| + |a-b| = 2*max |a| |b| := by
  rcases le_total |a| |b| with h|h
  · rw [max_eq_right h]
    rcases le_total 0 b with p|p
    · rw [abs_of_nonneg p] at h ⊢
      obtain ⟨m,n⟩ := abs_le.mp h
      rw [abs_of_nonneg (show 0 ≤ a+b by linarith),abs_of_nonpos (show a-b ≤ 0 by linarith)]
      ring
    rw [abs_of_nonpos p] at h ⊢
    obtain ⟨m,n⟩ := abs_le.mp h
    rw [abs_of_nonpos (show a+b ≤ 0 by linarith),abs_of_nonneg (show 0 ≤ a-b by linarith)]
    ring
  rw [max_eq_left h]
  rcases le_total 0 a with p|p
  · rw [abs_of_nonneg p] at h ⊢
    obtain ⟨m,n⟩ := abs_le.mp h
    rw [abs_of_nonneg (show 0 ≤ a+b by linarith),abs_of_nonneg (show 0 ≤ a-b by linarith)]
    ring
  rw [abs_of_nonpos p] at h ⊢
  obtain ⟨m,n⟩ := abs_le.mp h
  rw [abs_of_nonpos (show a+b ≤ 0 by linarith),abs_of_nonpos (show a-b ≤ 0 by linarith)]
  ring

theorem gain_bounds {w : ℝ} (h : Cal w) : 0 ≤ gain w ∧ gain w ≤ 1 := by
  unfold gain
  constructor <;> linarith [h.1,h.2]

theorem split_abs {w : ℝ} (h : Cal w) (z : XY) (t : ℝ) :
    |readAt w z false-t|+|readAt w z true-t| = 2*(credit w z t+|mid z-t|) := by
  let d := gain w*(z.1-z.2)/2
  have a : readAt w z false-t = mid z-t+d := by
    simp [readAt,linear,coord,orient,mid,d,gain]; ring
  have b : readAt w z true-t = mid z-t-d := by
    simp [readAt,linear,coord,orient,mid,d,gain]; ring
  have c : |d| = skew w z := by
    rw [show d=gain w*(z.1-z.2)/2 from rfl,abs_div,abs_mul,abs_of_nonneg (gain_bounds h).1]
    norm_num [skew]
  rw [a,b,abs_pair,c,credit]
  rcases le_total (skew w z) |mid z-t| with e|e
  · rw [max_eq_left e,max_eq_left (sub_nonpos.mpr e),zero_add]
  rw [max_eq_right e,max_eq_right (sub_nonneg.mpr e),sub_add_cancel]

theorem one_jump {w : ℝ} (h : Cal w) (z : XY) (j : Bool) :
    4*cond (mid z) j (act (mid z) j) -
    2*(cond (readAt w z false) j (answer w z false j) +
       cond (readAt w z true) j (answer w z true j)) = credit w z (threshold j) := by
  have a := min_cost (mid z) j
  have b := min_cost (readAt w z false) j
  have c := min_cost (readAt w z true) j
  have s : normalize (readAt w z false)+normalize (readAt w z true) = 2*normalize (mid z) := by
    simp [normalize,readAt,linear,coord,orient,mid]; ring
  unfold answer
  linarith only [a,b,c,s,congrArg (fun x => normalize (threshold j)*x) s,
    split_abs h z (threshold j)]

theorem gap_formula {w : ℝ} (h : Cal w) (z : XY) :
    8*advantage w z = credit w z (1/3)+credit w z (2/3) := by
  have m (r : Bool) : readAt (1/2) z r = mid z := by
    cases r <;> simp [readAt,linear,coord,orient,mid] <;> ring
  have t := one_jump h z true
  have f := one_jump h z false
  simp only [threshold,ite_true,Bool.false_eq_true,ite_false] at t f
  simp only [advantage,best,risk,sum4,answer,m]
  unfold answer at t f
  linarith only [t,f]

end Reference

#print axioms Reference.no_read
#print axioms Reference.no_reference_floor
#print axioms Reference.bare_opt
#print axioms Reference.min_cost
#print axioms Reference.abs_pair
#print axioms Reference.gain_bounds
#print axioms Reference.split_abs
#print axioms Reference.one_jump
#print axioms Reference.gap_formula

import Bellman
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Gate

-- Prefix masses: p is the baseline probability of taking the left branch;
-- x,y are the actual left and total mass in units of baseline total.
theorem normalize_prefix {b p x y : ℝ} (z : 0 ≤ b) (small : b < 1)
    (w : 0 ≤ p) (u : p ≤ 1) (d : |x-p| ≤ b*p) (r : |y-1| ≤ b) :
    |x/y-p| ≤ 2*b/(1-b) := by
  have e : 0 < 1-b := sub_pos.mpr small
  have l : 1-b ≤ y := by linarith [(abs_le.mp r).1]
  have h : 0 < y := e.trans_le l
  apply le_trans _ (div_le_div_of_nonneg_left (show 0 ≤ 2*b by linarith) e l)
  rw [div_sub' h.ne',abs_div,abs_of_pos h,div_le_div_iff_of_pos_right h]
  have g : b*p ≤ b := mul_le_of_le_one_right z u
  have k := mul_le_mul_of_nonneg_left (abs_le.mp r).1 w
  have q := mul_le_mul_of_nonneg_left (abs_le.mp r).2 w
  rw [abs_le]
  constructor <;>linarith [(abs_le.mp d).1,(abs_le.mp d).2]

theorem two_rows {H : ℝ} (h : 2 ≤ H) {p q r : ℝ}
    (x : |p-r| ≤ 2*(1/(100*H))/(1-1/(100*H)))
    (y : |q-r| ≤ 2*(1/(100*H))/(1-1/(100*H))) :
    |p-q| ≤ 4/(99*H) := by
  have u : 0 < H := by linarith
  have e : 0 < 1-1/(100*H) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have a : 2*(1/(100*H))/(1-1/(100*H)) ≤ 2/(99*H) := by
    rw [div_le_div_iff₀ e (by positivity : 0 < 99*H)]
    field_simp
    linarith
  have c : 4/(99*H)=2*(2/(99*H)) := by ring
  rw [c,abs_le]
  constructor <;> linarith [(abs_le.mp x).1,(abs_le.mp x).2,
    (abs_le.mp y).1,(abs_le.mp y).2]

def tagMean (s r : ℝ) := s/(1+r)
def terminal (s r x y : ℝ) :=
  ((1+r)/2)*(x-tagMean s r)^2+((1-r)/2)*(y+tagMean s (-r))^2

theorem branch_calibration {s r : ℝ} (lo : -1 < r) (hi : r < 1) (norm : r^2+s^2=1) :
    ((1+r)/2)*tagMean s r - ((1-r)/2)*tagMean s (-r)=0 ∧
    ((1+r)/2)*(tagMean s r)^2 + ((1-r)/2)*(tagMean s (-r))^2=1 := by
  have p : 0 < 1+r := by linarith
  have q : 0 < 1-r := by linarith
  unfold tagMean
  rw [← sub_eq_add_neg]
  constructor
  · field_simp;ring
  field_simp
  linarith

theorem terminal_form {s r : ℝ} (lo : -1 < r) (hi : r < 1) (norm : r^2+s^2=1)
    (x y : ℝ) :
    terminal s r x y=1+((1+r)/2)*x^2+((1-r)/2)*y^2-s*(x-y) := by
  have b := (branch_calibration lo hi norm).2
  have p : (1+r)*tagMean s r=s := mul_div_cancel₀ _ (by linarith)
  have q : (1-r)*tagMean s (-r)=s := by
    rw [tagMean,← sub_eq_add_neg,mul_div_cancel₀ _ (by linarith : 1-r ≠ 0)]
  unfold terminal
  linarith only [b,congrArg (fun z => z*x) p,congrArg (fun z => z*y) q]

def tilt (m d a : ℝ) := d+(7/72)*(a-1/m)/d
def baseCost (m : ℝ) := 5/9+7/(36*m)

theorem tilt_range {m d a : ℝ} (h : 2 ≤ m) (q : d=1/2 ∨ d=2/3)
    (b : a=0 ∨ a=1) : 2/5 ≤ tilt m d a ∧ tilt m d a ≤ 5/6 := by
  have x : 0 < m := by linarith
  have u : 1/m ≤ 1/2 := by rw [div_le_iff₀ x];linarith
  have v : 0 ≤ 1/m := by positivity
  unfold tilt
  rcases q with rfl|rfl <;> rcases b with rfl|rfl <;> constructor <;> linarith

theorem normalized_error {m d a e : ℝ} (h : 2 ≤ m)
    (q : (d=1/2 ∧ e=1) ∨ (d=2/3 ∧ e=0)) (b : a=0 ∨ a=1)
    {r : ℝ} (norm : r^2+(tilt m d a)^2=1) :
    terminal (tilt m d a) r d (-d)=baseCost m+7/36*(e-a) ∧
    1/3 < terminal (tilt m d a) r d (-d) := by
  have t : d=1/2 ∨ d=2/3 := q.imp And.left And.left
  have v := (tilt_range h t b).1
  have z : r^2 < 1 := by nlinarith
  have lo : -1 < r := by nlinarith
  have hi : r < 1 := by nlinarith
  rw [terminal_form lo hi norm]
  have p : 0 < m := by linarith
  have u : 0 < 1/m := by positivity
  rw [baseCost,tilt]
  have f : 7/(36*m)=7/36*(1/m) := by ring
  rw [f]
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases b with rfl|rfl <;> constructor <;>linarith

theorem balanced_shift {m d a : ℝ} (q : 0 < d) :
    d*(tilt m d a - d)=7/72*(a-1/m) := by
  rw [tilt,add_sub_cancel_left,mul_div_cancel₀ _ q.ne']

-- The following implication is an invertibility test for the fixed-chain construction.
theorem offset_null {I : Type} [Fintype I] (on off y : I → ℝ)
    (p : ∀ i, 0 < on i ∧ on i < off i)
    (h : ∀ i, (off i-on i)*y i = ∑ j,off j*y j) :
    ∀ i, y i=0 := by
  let T := ∑ j,off j*y j
  have aux (v : I → ℝ) (a : ∀ i, (off i-on i)*v i = ∑ j,off j*v j)
      (b : 0 < ∑ j,off j*v j) (i : I) : False := by
    have g (j : I) : 0 < v j :=
      pos_of_mul_pos_right (b.trans_eq (a j).symm) (sub_nonneg.mpr (p j).2.le)
    have e := Finset.single_le_sum (f:=fun j => off j*v j)
      (fun j _ => (mul_pos ((p j).1.trans (p j).2) (g j)).le) (Finset.mem_univ i)
    linarith [a i,mul_pos (p i).1 (g i)]
  intro i
  rcases lt_trichotomy T 0 with e|e|e
  · exfalso
    apply aux (fun j => -y j) _ _ i
    · intro j
      simp only [mul_neg,Finset.sum_neg_distrib,h j]
    simp only [mul_neg,Finset.sum_neg_distrib,neg_pos]
    exact e
  · exact (mul_eq_zero.mp ((h i).trans e)).resolve_left (sub_pos.mpr (p i).2).ne'
  exact (aux y h e i).elim

theorem lifted_contact {m t : ℝ} (p : 0 < t) :
    t*((1/2)*(1/2-tilt m (1/2) 1) - (2/3)*(2/3-tilt m (2/3) 0)) < 0 := by
  have a := balanced_shift (m:=m) (a:=1) (show (0:ℝ)<1/2 by norm_num)
  have b := balanced_shift (m:=m) (a:=0) (show (0:ℝ)<2/3 by norm_num)
  apply mul_neg_of_pos_of_neg p
  linarith only [a,b]

end Gate
end

#print axioms Gate.normalize_prefix
#print axioms Gate.two_rows
#print axioms Gate.branch_calibration
#print axioms Gate.terminal_form
#print axioms Gate.tilt_range
#print axioms Gate.normalized_error
#print axioms Gate.balanced_shift
#print axioms Gate.offset_null
#print axioms Gate.lifted_contact

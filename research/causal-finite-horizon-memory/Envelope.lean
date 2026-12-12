import Loops
noncomputable section
namespace Marginal.Horizon

structure TestWindow where
  L : ℕ
  W : ℕ
  wide : 0 < W

variable (E : Rate) (I : TestWindow)

def scale (t : ℕ) := 2*(I.W:ℝ) + E.e*((I.L-t:ℕ):ℝ)
def rim (t u : ℕ) := if u+I.W < t then 0 else
  (4*(I.W:ℝ)-2*((t:ℝ)-u))/scale E I t

theorem scale_floor (t : ℕ) : 2*(I.W:ℝ) ≤ scale E I t :=
  le_add_of_nonneg_right (mul_nonneg E.pos (by positivity))

theorem scale_pos (t : ℕ) : 0 < scale E I t := by
  have a : (0:ℝ) < I.W := by exact_mod_cast I.wide
  linarith [scale_floor E I t]

theorem rim_pos (t u : ℕ) : 0 ≤ rim E I t u := by
  unfold rim; split
  · exact le_rfl
  next h =>
    have a : (t:ℝ) ≤ u+I.W := by exact_mod_cast (le_of_not_gt h)
    exact div_nonneg (by linarith [show 0 ≤ (I.W:ℝ) by positivity]) (scale_pos E I t).le

theorem rim_head (t : ℕ) (gap : 6*(I.W:ℝ) ≤ E.e*((I.L-t:ℕ):ℝ)) :
    rim E I t t ≤ 1/2 := by
  unfold rim
  split
  · norm_num
  rw [div_le_iff₀ (scale_pos _ _ _),scale]
  linarith

theorem payoff_avg {a b c d e w : ℝ} (p : 0 < c) (q : 0 < d)
    (c1 : a ≤ 2*c) (c2 : c ≤ d+e*w) (n : 0 ≤ a) (t : 0 ≤ e) (u : 0 ≤ w)
    (eq : b = a-2*w) :
    e*(b/d)+(1-e)*(a/d) ≤ a/c := by
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff₀ q p]
  rw [eq]
  linarith [mul_le_mul_of_nonneg_left c2 n,mul_le_mul_of_nonneg_right c1 (mul_nonneg t u)]

theorem rim_step {t u l : ℕ} (ord : u ≤ t) (small : l ≤ I.W) :
    E.e*rim E I (t+l) u + (1-E.e)*rim E I (t+l) (u+l) ≤ rim E I t u := by
  by_cases a : u+I.W < t
  · simp only [rim,ite_eq_left a,ite_eq_left (show u+I.W < t+l by omega),
      ite_eq_left (show u+l+I.W < t+l by omega)]
    linarith
  have e : (t:ℝ) ≤ u+I.W := by exact_mod_cast (le_of_not_gt a)
  have g : (u:ℝ) ≤ t := by exact_mod_cast ord
  have m : (l:ℝ) ≤ I.W := by exact_mod_cast small
  have k : ((I.L-t:ℕ):ℝ) ≤ ((I.L-(t+l):ℕ):ℝ) + (l:ℝ) := by
    exact_mod_cast (show I.L-t ≤ I.L-(t+l)+l by omega)
  let x := 4*(I.W:ℝ)-2*((t:ℝ)-u)
  have xu : 0 ≤ x-2*l := by unfold x; linarith
  have xl : 0 ≤ x := by linarith [show 0 ≤ (l:ℝ) by positivity]
  have c : scale E I t ≤ scale E I (t+l) + E.e*l := by
    unfold scale
    linarith [mul_le_mul_of_nonneg_left k E.pos]
  have p := payoff_avg (scale_pos E I t) (scale_pos E I (t+l))
    (show x ≤ 2*scale E I t by unfold x; linarith [scale_floor E I t])
    c xl E.pos (by positivity) (rfl : x-2*l = x-2*l)
  have q : rim E I (t+l) u ≤ (x-2*l)/scale E I (t+l) := by
    unfold rim; split
    · exact div_nonneg xu (scale_pos _ _ _).le
    unfold x
    push_cast
    exact le_of_eq (by ring)
  have r : rim E I (t+l) (u+l) = x/scale E I (t+l) := by
    rw [rim,ite_eq_right (show ¬u+l+I.W < t+l by omega)]
    unfold x
    push_cast
    ring
  rw [r,show rim E I t u = x/scale E I t from ite_eq_right a]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left q E.pos) _).trans p

variable {U : ℕ} (R : Return U) {s r : Pay}

def Pair (s r : Pay) := ∀ t u, u ≤ t → s t+r u ≤ 1+rim E I t u

theorem pair_step (a : Cut U s) (b : Cut U r) (h : Safe r) (p : Pair E I s r) :
    Pair E I (short R I.W s) (thin R E r) := by
  unfold Pair
  refine back (U:=U) ?_ ?_
  · intro t v u _
    rw [show short R I.W s t = 0 from solve_cut _ _ _ t v]
    linarith [(thin_safe R E h u).2,rim_pos E I t u]
  intro t _ ih u e
  have l : ∀ k, keep I.W (short R I.W s) t k +
      (E.e*thin R E r u + (1-E.e)*thin R E r (u+1+k)) ≤ 1+rim E I t u := by
    intro k
    unfold keep; split
    next v =>
      have z := rim_step E I (l:=k+1) e v
      rw [show t+(k+1) = t+1+k by omega,show u+(k+1) = u+1+k by omega] at z
      have x := ih (t+1+k) (by omega) u (by omega)
      have y := ih (t+1+k) (by omega) (u+1+k) (by omega)
      linarith [mul_le_mul_of_nonneg_left x E.pos,
        mul_le_mul_of_nonneg_left y (sub_nonneg.mpr E.top.le)]
    linarith [mul_le_mul_of_nonneg_left (thin_safe R E h u).2 E.pos,
      mul_le_mul_of_nonneg_left (thin_safe R E h (u+1+k)).2 (sub_nonneg.mpr E.top.le),
      rim_pos E I t u]
  have z := mean_le (U:=U) R.nn l
  rw [mean_plus] at z
  rw [short_eq R I.W a t, thin_mask R E b u]
  have y := mul_le_mul_of_nonneg_left (p t u e) (wt_pos R)
  unfold endWt at *
  linarith

end Marginal.Horizon
#print axioms Marginal.Horizon.scale_floor
#print axioms Marginal.Horizon.scale_pos
#print axioms Marginal.Horizon.rim_pos
#print axioms Marginal.Horizon.rim_head
#print axioms Marginal.Horizon.payoff_avg
#print axioms Marginal.Horizon.rim_step
#print axioms Marginal.Horizon.pair_step

import CoinCondition

noncomputable section
namespace Needle

theorem factor_formula (d e : ℤ) (z : Word) :
    factor d e z = odds (score z) * ((1+odds d)*(1+odds e)) /
      ((1+odds (d+score z))*(1+odds (e+score z))) := by
  have p := odds_pos d
  have q := odds_pos e
  have r := odds_pos (d+score z)
  have s := odds_pos (e+score z)
  have l := iid_pos false z
  rw [factor,law,law,ratio]
  field_simp

theorem factor_le (d e : ℤ) (z : Word) :
    factor d e z ≤ odds |score z| := by
  have p := odds_pos d
  have q := odds_pos e
  have r := odds_pos (d+score z)
  have s := odds_pos (e+score z)
  have u := odds_pos (score z)
  rw [factor_formula]
  apply (div_le_iff₀ (by positivity)).mpr
  rcases le_total 0 (score z) with h|h
  · rw [abs_of_nonneg h]
    have x (a : ℤ) : 1 + odds a ≤ 1 + odds (a + score z) :=
      add_le_add_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) _
    exact mul_le_mul_of_nonneg_left (mul_le_mul (x d) (x e) (by positivity)
      (by positivity)) u.le
  have k : odds (score z) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) h
  rw [abs_of_nonpos h,show odds (-score z) = (odds (score z))⁻¹ from zpow_neg _ _]
  rw [inv_mul_eq_div,le_div_iff₀ u,odds_shift,odds_shift]
  have x (a : ℤ) : (1+odds a) * odds (score z) ≤ 1+odds a * odds (score z) := by
    linarith only [k]
  linarith only [mul_le_mul (x d) (x e) (by positivity) (by positivity)]

theorem tails (n : ℕ) :
    iid false (List.replicate n false) = (3/4:ℝ)^n ∧
    score (List.replicate n false) = -(n:ℤ) := by
  constructor
  · induction n with
    | zero => simp [iid]
    | succ n ih =>
      rw [List.replicate_succ,iid,ih,pow_succ]
      norm_num [pbit]
      ring
  simp [score,repeated,bit]

theorem posterior_small (n : ℕ) :
    |posterior ((n:ℤ)+2) - posterior n| ≤ (1/3:ℝ)^n := by
  have p := odds_pos n
  have t := odds_pos ((n:ℤ)+2)
  have l := curve_mono (show (n:ℤ) ≤ n+2 by omega)
  unfold curve at l
  rw [abs_of_nonneg (by linarith),← odds_recip]
  have a : posterior ((n:ℤ)+2) ≤ 1 :=
    (div_le_one (by linarith : 0 < 1+odds ((n:ℤ)+2))).mpr (by linarith)
  apply le_trans (sub_le_sub_right a (posterior n))
  rw [posterior]
  field_simp
  linarith

theorem conditional_jump (n : ℕ) :
    let x := row (n+2) (n+1)
    let y := row (n+2) (n+2)
    let z := List.replicate n false
    x.length = y.length ∧
    (∀ m (F : Word → ℝ), (∀ s : Word, s.length = m → 0 ≤ F s ∧ F s ≤ 1) →
      |test (score y) m F - test (score x) m F| ≤ (1/3:ℝ)^n) ∧
    future mix x z = 2*(3/4:ℝ)^n/(1+odds n) ∧
    0 < future mix x z ∧ 0 < future mix y z ∧
    truth (y++z) - truth (x++z) = 1/5 := by
  have a := row_length (t := n+2) (k := n+1) (by omega)
  have b := row_length (t := n+2) (k := n+2) (by omega)
  have l : score (row (n+2) (n+1)) = n := by rw [row_score,a];omega
  have r : score (row (n+2) (n+2)) = (n:ℤ)+2 := by rw [row_score,b];omega
  refine ⟨a.trans b.symm,fun m F h => ?_,?_,?_,?_,?_⟩
  · rw [l,r]
    exact (test_gap _ _ _ F h).trans (posterior_small n)
  · rw [law_of_history,l,law,(tails n).1,(tails n).2,add_neg_cancel]
    norm_num [odds]
    ring
  · rw [law_of_history];exact law_pos _ _
  · rw [law_of_history];exact law_pos _ _
  rw [truth,truth,score_append,score_append,l,r,(tails n).2,
    show (n:ℤ)+2 + -(n:ℤ) = 2 by omega,add_neg_cancel]
  norm_num [curve,posterior,odds]

end Needle

#print axioms Needle.factor_formula
#print axioms Needle.factor_le
#print axioms Needle.tails
#print axioms Needle.posterior_small
#print axioms Needle.conditional_jump

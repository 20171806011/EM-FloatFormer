import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit complementary signed rows, their common unit-circle gain and
uniform prefix estimate. The scalar abscissa in the cell factor is measured
in units of the angular change over one source microcell. -/
namespace M2Complementary

def row : ℕ → Bool → List ℂ
  | 0, _ => [1]
  | k+1, false => row k false ++ row k true
  | k+1, true => row k false ++ (row k true).map Neg.neg

def eval (z : ℂ) : List ℂ → ℂ
  | [] => 0
  | a :: as => a + z * eval z as

theorem row_length (k : ℕ) (b : Bool) : (row k b).length = 2^k := by
  induction k generalizing b with
  | zero => simp [row]
  | succ k ih => cases b <;> simp [row, ih, pow_succ, Nat.mul_two]

theorem signed_coeff (k : ℕ) (b : Bool) {a : ℂ} (h : a ∈ row k b) :
    a = 1 ∨ a = -1 := by
  induction k generalizing a b with
  | zero => exact Or.inl (by simpa [row] using h)
  | succ k ih =>
    cases b with
    | false =>
      rcases List.mem_append.mp h with l | r
      · exact ih false l
      · exact ih true r
    | true =>
      rcases List.mem_append.mp h with l | r
      · exact ih false l
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp r
        rcases ih true hx with h | h <;> simp [h]

theorem eval_append (z : ℂ) (x y : List ℂ) :
    eval z (x++y) = eval z x + z^x.length * eval z y := by
  induction x with
  | nil => simp [eval]
  | cons a as ih => simp only [List.cons_append, eval, ih, List.length_cons, pow_succ]; ring

theorem eval_neg (z : ℂ) (x : List ℂ) : eval z (x.map Neg.neg) = -eval z x := by
  induction x with
  | nil => simp [eval]
  | cons a as ih => simp only [List.map_cons, eval, ih]; ring

theorem energy (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖eval z (row k false)‖^2 + ‖eval z (row k true)‖^2 = 2*(2:ℝ)^k := by
  induction k with
  | zero => norm_num [row,eval]
  | succ k ih =>
    simp only [row, eval_append, eval_neg, mul_neg, ← sub_eq_add_neg]
    have h := parallelogram_law_with_norm_mul ℂ (eval z (row k false))
       (z^(row k false).length * eval z (row k true))
    simp only [norm_mul, norm_pow, hz, one_pow, one_mul] at h
    rw [show (2:ℝ)^(k+1)=2^k*2 from pow_succ _ _]
    nlinarith

private lemma root_sq (k : ℕ) : ((Real.sqrt 2)^k)^2 = (2:ℝ)^k := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

theorem full_bound (k : ℕ) (b : Bool) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖eval z (row k b)‖ ≤ Real.sqrt 2 * (Real.sqrt 2)^k := by
  have h := energy k hz
  have sq : (Real.sqrt 2 * (Real.sqrt 2)^k)^2 = 2*(2:ℝ)^k := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),root_sq]
  have pos : 0 ≤ Real.sqrt 2*(Real.sqrt 2)^k := by positivity
  cases b <;> nlinarith [sq_nonneg (‖eval z (row k true)‖), sq_nonneg (‖eval z (row k false)‖)]

theorem one_large (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ b : Bool, (Real.sqrt 2)^k ≤ ‖eval z (row k b)‖ := by
  by_cases hp : (Real.sqrt 2)^k ≤ ‖eval z (row k false)‖
  · exact ⟨false,hp⟩
  · refine ⟨true, ?_⟩
    have e := energy k hz
    have p := root_sq k
    by_contra! h
    push Not at hp
    have a := (sq_lt_sq₀ (norm_nonneg _) (show 0≤(Real.sqrt 2)^k by positivity)).mpr hp
    have b := (sq_lt_sq₀ (norm_nonneg _) (show 0≤(Real.sqrt 2)^k by positivity)).mpr h
    linarith

private theorem prefix_step {z : ℂ} (hz : ‖z‖=1)
    (l r : List ℂ) {j : ℕ} {A B : ℝ} (hl : ‖eval z l‖ ≤ A)
    (hal : ∀ v, ‖eval z (l.take v)‖ ≤ B)
    (har : ∀ v, ‖eval z (r.take v)‖ ≤ B) (ha : 0 ≤ A) :
    ‖eval z ((l++r).take j)‖ ≤ A+B := by
  by_cases hj : j ≤ l.length
  · rw [List.take_append_of_le_length hj]
    linarith [hal j]
  · rw [List.take_append, List.take_of_length_le (Nat.le_of_not_ge hj), eval_append]
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_pow, hz, one_pow, one_mul]
    linarith [har (j-l.length)]

theorem prefix_bound (k : ℕ) (b : Bool) {z : ℂ} (hz : ‖z‖=1) (j : ℕ) :
    ‖eval z ((row k b).take j)‖ ≤ 4*(Real.sqrt 2)^k := by
  induction k generalizing b j with
  | zero => cases j <;> norm_num [row,eval]
  | succ k ih =>
    have H := prefix_step hz (row k false) (row k true) (j:=j) (full_bound k false hz)
        (ih false) (ih true) (by positivity)
    have K : ∀ v, ‖eval z (((row k true).map Neg.neg).take v)‖ ≤ 4*(Real.sqrt 2)^k := by
      intro v
      rw [← List.map_take, eval_neg, norm_neg]
      exact ih true v
    have H' := prefix_step hz (row k false) ((row k true).map Neg.neg) (j:=j)
      (full_bound k false hz) (ih false) K (by positivity)
    have hs : 4 ≤ 3*Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg 2]
    have hb : Real.sqrt 2*(Real.sqrt 2)^k + 4*(Real.sqrt 2)^k ≤ 4*(Real.sqrt 2)^(k+1) := by
      rw [pow_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by positivity : 0≤(Real.sqrt 2)^k)]
    cases b
    · exact H.trans hb
    · exact H'.trans hb

open Finset

/-- Summation by parts at an arbitrary offset inside a microcell. -/
theorem weighted_sum (n : ℕ) (w : ℕ → ℂ) (f : ℕ → ℂ) (M : ℝ)
    (h : ∀ j ≤ n, ‖∑ i ∈ range j, f i‖ ≤ M) :
    ‖∑ i ∈ range n, w i * f i‖ ≤
    (‖w (n-1)‖ + ∑ i ∈ range (n-1), ‖w (i+1)-w i‖)*M := by
  have hh := Finset.sum_range_by_parts w f n
  simp only [smul_eq_mul] at hh
  rw [hh]
  apply (norm_sub_le _ _).trans
  have ht := norm_sum_le (range (n-1))
      (fun i => (w (i+1)-w i) * (∑ j ∈ range (i+1), f j))
  simp only [norm_mul] at ht ⊢
  have hz := mul_le_mul_of_nonneg_left (h n (by omega)) (norm_nonneg (w (n-1)))
  have hsum : ∑ i ∈ range (n-1), ‖w (i+1)-w i‖*‖∑ j ∈ range (i+1), f j‖ ≤
      ∑ i ∈ range (n-1), ‖w (i+1)-w i‖*M := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (h (i+1) (by omega)) (norm_nonneg _)
  rw [←sum_mul] at hsum
  linarith

theorem cell_cosine_mean (η : ℝ) (hη : |η| ≤ 1/4) :
    (31/32:ℝ) ≤ ∫ x in (0:ℝ)..1, Real.cos (η*x) := by
  have cont : Continuous (fun x : ℝ => Real.cos (η*x)) := by fun_prop
  have hb (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : (31/32:ℝ) ≤ Real.cos (η*x) := by
    have le : |η*x| ≤ 1/4 := by
      rw [abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_mul_of_nonneg_right hη hx.1).trans (by linarith [hx.2])
    have a := (sq_le_sq₀ (abs_nonneg (η*x)) (by norm_num : (0:ℝ)≤1/4)).mpr le
    rw [sq_abs] at a
    linarith [Real.one_sub_sq_div_two_le_cos (x:=η*x)]
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (intervalIntegrable_const (μ:=MeasureTheory.volume) (c:=(31/32:ℝ)))
    (cont.intervalIntegrable 0 1) hb
  simpa using h

noncomputable def cell (η : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..1, Complex.exp (((η*x : ℝ):ℂ)*Complex.I)

theorem cell_lower {η : ℝ} (hη : |η| ≤ 1/4) : (31/32 : ℝ) ≤ ‖cell η‖ := by
  let f := fun x : ℝ => Complex.exp (((η*x:ℝ):ℂ)*Complex.I)
  have hc : Continuous f := by unfold f; fun_prop
  have hr := intervalIntegral.intervalIntegral_re (hc.intervalIntegrable (μ:=MeasureTheory.volume) 0 1)
  change (∫ x in (0:ℝ)..1, (f x).re) = (cell η).re at hr
  simp only [f, Complex.exp_ofReal_mul_I_re] at hr
  have h := cell_cosine_mean η hη
  rw [hr] at h
  exact h.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem cell_upper (η : ℝ) : ‖cell η‖ ≤ 1 := by
  unfold cell
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (C:=1) (f:= fun x : ℝ => Complex.exp (((η*x:ℝ):ℂ)*Complex.I))
    (fun x _ => (Complex.norm_exp_ofReal_mul_I _).le)
  simpa using hh



theorem eval_take_sum (z : ℂ) (l : List ℂ) (j : ℕ) :
    eval z (l.take j) = ∑ i ∈ range j, z^i * l.getD i 0 := by
  induction j generalizing l with
  | zero => simp [eval]
  | succ j ih =>
    cases l with
    | nil => simp [eval]
    | cons a as =>
      rw [sum_range_succ', List.take_succ_cons]
      simp only [eval, ih, List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul]
      rw [mul_sum]
      conv_rhs => rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring

noncomputable def wave (η x : ℝ) : ℂ := Complex.exp (((η*x : ℝ):ℂ)*Complex.I)

theorem wave_add (η x y : ℝ) : wave η (x+y) = wave η x * wave η y := by
  unfold wave
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem wave_nat (η : ℝ) (n : ℕ) : wave η n = (wave η 1)^n := by
  induction n with
  | zero => simp [wave]
  | succ n ih => rw [Nat.cast_succ, wave_add, ih, pow_succ]

noncomputable def microMoment (η : ℝ) (l : List ℂ) : ℂ :=
  ∑ i ∈ range l.length, l.getD i 0 * ∫ x in (0:ℝ)..1, wave η ((i:ℝ)+x)

theorem micro_factor (η : ℝ) (l : List ℂ) :
    microMoment η l = cell η * eval (wave η 1) l := by
  unfold microMoment
  simp_rw [wave_add, intervalIntegral.integral_const_mul, wave_nat]
  have q := eval_take_sum (wave η 1) l l.length
  simp only [List.take_length] at q
  rw [q, mul_sum]
  apply sum_congr rfl
  intro i _
  change l.getD i 0 * ((wave η 1)^i * cell η) = cell η * ((wave η 1)^i * l.getD i 0)
  ring

theorem projected_bounds (k : ℕ) {η : ℝ} (hη : |η| ≤ 1/4) :
    (∀ b : Bool, ‖microMoment η (row k b)‖ ≤ Real.sqrt 2*(Real.sqrt 2)^k) ∧
    (∃ b : Bool, (31/32:ℝ)*(Real.sqrt 2)^k ≤ ‖microMoment η (row k b)‖) := by
  have hz : ‖wave η 1‖=1 := Complex.norm_exp_ofReal_mul_I _
  constructor
  · intro b
    rw [micro_factor, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cell_upper _)).trans (full_bound _ _ hz)
  · obtain ⟨b,hb⟩ := one_large k hz
    refine ⟨b, ?_⟩
    rw [micro_factor,norm_mul]
    exact mul_le_mul (cell_lower hη) hb (by positivity) (norm_nonneg _)

/-- Here w x i is the weight at the same within-cell displacement x in
microcell i. The endpoint and difference bound is exactly the variation
budget used for the normalized tangent error. -/
theorem projected_weighted (k : ℕ) (b : Bool) (η V : ℝ) (w : ℝ → ℕ → ℂ)
    (hw : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖w x (2^k-1)‖ +
        ∑ i ∈ range (2^k-1), ‖w x (i+1)-w x i‖ ≤ V) :
    ‖∫ x in (0:ℝ)..1, wave η x * ∑ i ∈ range (2^k),
      w x i * ((wave η 1)^i * (row k b).getD i 0)‖ ≤ V*(4*(Real.sqrt 2)^k) := by
  have hz : ‖wave η 1‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hp (j : ℕ) (_ : j ≤ 2^k) :
      ‖∑ i ∈ range j, (wave η 1)^i * (row k b).getD i 0‖ ≤ 4*(Real.sqrt 2)^k := by
    rw [←eval_take_sum]
    exact prefix_bound k b hz j
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (C:=V*(4*(Real.sqrt 2)^k))
    (f:=fun x : ℝ => wave η x * ∑ i ∈ range (2^k), w x i * ((wave η 1)^i * (row k b).getD i 0))
    (fun x hx => by
      rw [norm_mul, show ‖wave η x‖=1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
      exact (weighted_sum _ (w x) _ _ hp).trans (mul_le_mul_of_nonneg_right (hw x hx) (by positivity)))
  simpa using hi

#print axioms row_length
#print axioms signed_coeff
#print axioms eval_append
#print axioms eval_neg
#print axioms energy
#print axioms full_bound
#print axioms one_large
#print axioms prefix_bound
#print axioms weighted_sum
#print axioms cell_cosine_mean
#print axioms cell_lower
#print axioms cell_upper
#print axioms eval_take_sum
#print axioms wave_add
#print axioms wave_nat
#print axioms micro_factor
#print axioms projected_bounds
#print axioms projected_weighted
end M2Complementary

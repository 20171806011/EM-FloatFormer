import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Spectral

def nextMass (p b : ℝ) := (1-p)*((1+b)/4) + p*((2+b)/4)

/-- Half of this expression is the joint probability of the new hidden state
being 1 and the specified noisy receipt. The denominator is always 1/2. -/
def posterior (p θ : ℝ) (o : Bool) : ℝ :=
  if o then θ*nextMass p 0 + (1-θ)*nextMass p 1
  else (1-θ)*nextMass p 0 + θ*nextMass p 1

def digit (o : Bool) : ℝ := if o then 3 else -3
def prependDigit (x : ℝ) (o : Bool) := (x + digit o)/4
def centered (p : ℝ) := 6*(p-1/2)

theorem posterior_branch (p θ : ℝ) (o : Bool) :
    centered (posterior p θ o) =
      (centered p + (1-2*θ)*digit o)/4 := by
  cases o <;> simp [posterior,centered,digit,nextMass] <;> ring

theorem stream_posterior (p θ x : ℝ) (h : centered p = (1-2*θ)*x) (w : List Bool) :
    centered (w.foldl (fun q o => posterior q θ o) p) =
      (1-2*θ) * (w.foldl prependDigit x) := by
  induction w generalizing p x with
  | nil => exact h
  | cons o w ih =>
    apply ih
    rw [posterior_branch,h,prependDigit]
    ring

theorem same_digit (x y : ℝ) (o : Bool) :
    |prependDigit x o - prependDigit y o| = |x-y|/4 := by
  rw [show prependDigit x o - prependDigit y o = (x-y)/4 by unfold prependDigit; ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]

theorem digit_interval (x : ℝ) (hx : |x| ≤ 1) :
    1/2 ≤ prependDigit x true ∧ prependDigit x true ≤ 1 ∧
    -1 ≤ prependDigit x false ∧ prependDigit x false ≤ -(1/2) := by
  rw [abs_le] at hx
  simp only [prependDigit,digit,ite_true,Bool.false_eq_true,ite_false]
  constructor
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩

theorem fold_interval (x : ℝ) (hx : |x| ≤ 1) (w : List Bool) :
    |w.foldl prependDigit x| ≤ 1 := by
  induction w generalizing x with
  | nil => exact hx
  | cons o w ih =>
    apply ih
    rw [abs_le]
    obtain ⟨h,k,l,m⟩ := digit_interval x hx
    cases o <;> constructor <;> linarith

theorem fold_distance (x y : ℝ) (w : List Bool) :
    |w.foldl prependDigit x - w.foldl prependDigit y| =
      (1/4:ℝ)^w.length * |x-y| := by
  induction w generalizing x y with
  | nil => simp
  | cons o w ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,same_digit,List.length_cons,pow_succ]
    ring

theorem separated_words {v w : List Bool} (hn : v.length = w.length) (hne : v ≠ w) :
    4*(1/4:ℝ)^v.length ≤ |v.foldl prependDigit 0 - w.foldl prependDigit 0| := by
  induction v using List.reverseRecOn generalizing w with
  | nil =>
    have hw : w = [] := List.length_eq_zero_iff.mp hn.symm
    exact (hne hw.symm).elim
  | append_singleton v b ih =>
    induction w using List.reverseRecOn with
    | nil => simp at hn
    | append_singleton w c _ =>
      simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at hn
      rw [List.length_append,List.length_singleton,pow_succ,List.foldl_append,List.foldl_append]
      simp only [List.foldl_cons,List.foldl_nil]
      by_cases hb : b = c
      · subst c
        rw [same_digit]
        have h' := ih hn (fun he => hne (by rw [he]))
        linarith
      · have h₀ : |(0:ℝ)| ≤ 1 := by norm_num
        obtain ⟨h,k,l,m⟩ := digit_interval _ (fold_interval 0 h₀ v)
        obtain ⟨h',k',l',m'⟩ := digit_interval _ (fold_interval 0 h₀ w)
        have hpow : (1/4:ℝ)^v.length ≤ 1 := pow_le_one₀ (show (0:ℝ)≤1/4 by norm_num)
          (show (1:ℝ)/4 ≤ 1 by norm_num)
        cases b <;> cases c <;> try contradiction
        · apply le_trans _ (neg_le_abs _)
          linarith
        · apply le_trans _ (le_abs_self _)
          linarith

def gain (g x : ℝ) := Real.sqrt (1+(g*x/3)^2)

theorem gain_bounds {g x : ℝ} (hg : |g| ≤ 1) (hx : |x| ≤ 1) :
    1 ≤ gain g x ∧ gain g x ≤ 2 := by
  have hm : |g*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hg hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hs : gain g x ^ 2 = 1+(g*x/3)^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ gain g x := Real.sqrt_nonneg _
  rw [abs_le] at hm
  have h1 : (g*x)^2 ≤ 1 := by nlinarith [hm.1,hm.2]
  exact ⟨by nlinarith [sq_nonneg (g*x/3)],by nlinarith⟩

theorem gain_difference (g x y : ℝ) :
    |gain g x - gain g y| * (gain g x + gain g y) =
      g^2 * |x-y| * |x+y| / 9 := by
  have hx : gain g x ^ 2 = 1+(g*x/3)^2 := Real.sq_sqrt (by positivity)
  have hy : gain g y ^ 2 = 1+(g*y/3)^2 := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ gain g x + gain g y := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : (gain g x - gain g y)*(gain g x + gain g y) = g^2*(x-y)*(x+y)/9 := by
    nlinarith
  have he' := congrArg abs he
  simpa only [abs_mul,abs_of_nonneg hp,abs_div,abs_of_pos (by norm_num : (0:ℝ)<9),
    abs_of_nonneg (sq_nonneg g)] using he'

theorem gain_upper {g x y : ℝ} (hg : |g| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |gain g x - gain g y| ≤ g^2 * |x-y| / 9 := by
  have h1 : |x+y| ≤ 2 := (abs_add_le x y).trans (by linarith)
  have h2 : 2 ≤ gain g x + gain g y := by
    linarith [(gain_bounds hg hx).1,(gain_bounds hg hy).1]
  linarith [gain_difference g x y,mul_le_mul_of_nonneg_left h1
    (mul_nonneg (sq_nonneg g) (abs_nonneg (x-y))),
    mul_le_mul_of_nonneg_left h2 (abs_nonneg (gain g x - gain g y))]

theorem gain_lower {g x y : ℝ} (hg : |g| ≤ 1) (hx : 1/2 ≤ x) (hy : 1/2 ≤ y)
    (hX : |x| ≤ 1) (hY : |y| ≤ 1) :
    g^2 * |x-y| / 36 ≤ |gain g x - gain g y| := by
  have h1 : 1 ≤ |x+y| := (show 1 ≤ x+y by linarith).trans (le_abs_self _)
  have h2 : gain g x + gain g y ≤ 4 := by
    linarith [(gain_bounds hg hX).2,(gain_bounds hg hY).2]
  linarith [gain_difference g x y,mul_le_mul_of_nonneg_left h1
    (mul_nonneg (sq_nonneg g) (abs_nonneg (x-y))),
    mul_le_mul_of_nonneg_left h2 (abs_nonneg (gain g x - gain g y))]

/-- Each Jacobian row of a positive log-filter dominates the same reference law. -/
theorem jacobian_entry {a c m M z : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hM : 0 < M)
    (hc : m ≤ c) (hz : 0 < z) (hZ : z ≤ M) : (m/M)*a ≤ a*c/z := by
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hM hz]
  calc
    _ ≤ m*a*M := mul_le_mul_of_nonneg_left hZ (mul_nonneg hm.le ha)
    _ ≤ a*c*M := mul_le_mul_of_nonneg_right
      (by rw [mul_comm m]; exact mul_le_mul_of_nonneg_left hc ha) hM.le

theorem oscillation {I : Type} [Fintype I] (a b p v : I → ℝ) (r lo hi : ℝ)
    (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1) (hp : ∑ i, p i = 1)
    (ha' : ∀ i, r*p i ≤ a i) (hb' : ∀ i, r*p i ≤ b i)
    (hv : ∀ i, lo ≤ v i ∧ v i ≤ hi) :
    (∑ i, a i*v i) - (∑ i, b i*v i) ≤ (1-r)*(hi-lo) := by
  have h (i : I) :
      a i*v i - b i*v i ≤ (a i-r*p i)*hi - (b i-r*p i)*lo := by
    linarith [mul_le_mul_of_nonneg_left (hv i).2 (sub_nonneg.mpr (ha' i)),
      mul_le_mul_of_nonneg_left (hv i).1 (sub_nonneg.mpr (hb' i))]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,ha,hb,hp] at he
  linarith

end Spectral

#print axioms Spectral.posterior_branch
#print axioms Spectral.stream_posterior
#print axioms Spectral.same_digit
#print axioms Spectral.digit_interval
#print axioms Spectral.fold_interval
#print axioms Spectral.fold_distance
#print axioms Spectral.separated_words
#print axioms Spectral.gain_bounds
#print axioms Spectral.gain_difference
#print axioms Spectral.gain_upper
#print axioms Spectral.gain_lower
#print axioms Spectral.jacobian_entry
#print axioms Spectral.oscillation

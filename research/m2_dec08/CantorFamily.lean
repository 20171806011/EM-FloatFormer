import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! General radix b, physical Lipschitz transfer and an explicit eighth-moment tail budget. -/
namespace M2CantorFamily

def code (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::xs => a+q*code q xs

theorem code_append (q : ℕ) (xs ys : List ℕ) :
    code q (xs++ys) = code q xs + q^xs.length*code q ys := by
  induction xs with
  | nil => simp [code]
  | cons a xs ih => simp only [List.cons_append,List.length_cons,code,ih,pow_succ]; ring

theorem code_injective {q : ℕ} (hq : 0 < q) (xs ys : List ℕ)
    (hx : ∀ a ∈ xs, a<q) (hy : ∀ a ∈ ys, a<q)
    (hlen : xs.length=ys.length) (he : code q xs=code q ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      simp only [code] at he
      have hm := congrArg (·%q) he
      simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hm
      subst b
      have ht := Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
      have e := ih ys (fun v hv => hx v (by simp [hv])) (fun v hv => hy v (by simp [hv]))
        (by simpa using hlen) ht
      rw [e]

/-- Twice the fine integer span is below the coarse spacing, for q=2b. -/
theorem half_span (b : ℕ) (xs : List ℕ) (digits : ∀ a∈xs, a<b) :
    2*code (2*b) xs+1 ≤ (2*b)^xs.length := by
  induction xs with
  | nil => simp [code]
  | cons a xs ih =>
    have hd := digits a (by simp)
    have h := ih (fun v hv => digits v (by simp [hv]))
    have amp := Nat.mul_le_mul_right (2*b) h
    simp only [code,List.length_cons,pow_succ]
    nlinarith

/-- Conditional on a correct prefix, centering at W/2 and shrinking by
    the stated gain gives strict improvement over unit Gaussian risk. -/
theorem shrink_risk (W u : ℝ) (hu : 0≤u) (hU : u≤W) :
    (W^2/(W^2+4))^2 + ((1-W^2/(W^2+4))*(u-W/2))^2
      ≤ 1-4/(W^2+4) := by
  have hp : 0<W^2+4 := by positivity
  field_simp
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hU)]

/-- Parameter K=256b makes the eighth-moment tail charge smaller than a
    quarter of the available risk improvement, uniformly for b≥2. -/
theorem tail_margin (b : ℝ) (hb : 2≤b) :
    144*b^2*105*(5/(256*b))^6 < 1/((2*b*(256*b))^2+4) := by
  have pos : 0<b := by linarith
  rw [lt_div_iff₀ (by positivity : 0 < (2*b*(256*b))^2+4)]
  field_simp
  have hfour : 1 ≤ b^4 := by
    have hs : 1 ≤ b^2 := by nlinarith [sq_nonneg (b-1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg b), sq_nonneg (b^2-1)]
  have hp := mul_lt_mul_of_pos_right (by norm_num : (945000000:ℝ)<4294967296) (by positivity : 0<b^8)
  have h8 : b^4 ≤ b^8 := by nlinarith [mul_nonneg (sub_nonneg.mpr hfour) (by positivity : 0≤b^4)]
  nlinarith

theorem hard_interval_slack (d : ℝ) (hd : 0<d) :
    (1+d/16)^2*(1-d/2) ≤ 1-d/4 := by
  nlinarith [sq_nonneg d, mul_nonneg hd.le (sq_nonneg d)]

theorem clip_error (lo hi s u : ℝ) (hl : lo≤s) (hr : s≤hi) :
    |max lo (min hi u)-s| ≤ |u-s| := by
  rcases le_total u lo with hu|hu
  · rw [min_eq_right (by linarith), max_eq_left hu, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total hi u with hh|hh
    · rw [min_eq_left hh, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hh,max_eq_right hu]

/-- Scalar error measured in noise units, followed by clipping and actual
    evaluation of F. The symbol t is the nonzero absolute query offset. -/
theorem exact_curve_transfer (t sigma d x estimate s₀ hi : ℝ)
    (F : ℝ → ℝ) (ht : 0<t) (hs : 0≤sigma) (hd : 0≤d)
    (hlo : s₀ ≤ s₀+sigma*x/t) (hhi : s₀+sigma*x/t ≤ hi)
    (lip : ∀ v, s₀≤v → v≤hi → |F v-F (s₀+sigma*x/t)| ≤ d*|v-(s₀+sigma*x/t)|) :
    t*|F (max s₀ (min hi (s₀+sigma*estimate/t)))-F (s₀+sigma*x/t)|
      ≤ d*sigma*|estimate-x| := by
  let v := max s₀ (min hi (s₀+sigma*estimate/t))
  have hv₁ : s₀≤v := le_max_left _ _
  have hv₂ : v≤hi := max_le (by linarith) (min_le_left _ _)
  have hv := lip v hv₁ hv₂
  have hc := clip_error s₀ hi (s₀+sigma*x/t) (s₀+sigma*estimate/t) hlo hhi
  have eq : (s₀+sigma*estimate/t)-(s₀+sigma*x/t)=sigma*(estimate-x)/t := by ring
  rw [eq,abs_div,abs_mul,abs_of_nonneg hs,abs_of_pos ht] at hc
  have dist : |v-(s₀+sigma*x/t)| * t ≤ sigma*|estimate-x| := (le_div_iff₀ ht).mp hc
  change t*|F v-F (s₀+sigma*x/t)| ≤ d*sigma*|estimate-x|
  nlinarith [mul_le_mul_of_nonneg_left hv ht.le,mul_le_mul_of_nonneg_left dist hd]

/-- The signed triangular-weight discrepancy is nonnegative, even for a radius
    smaller than one grid spacing. q=n+f, where f is its fractional part. -/
theorem grid_tent (q n f : ℝ) (hq : 0<q) (he : q=n+f)
    (hf : 0≤f) (hl : f≤1) : q ≤ 1+2*n-n*(n+1)/q := by
  have h := mul_nonneg hf (sub_nonneg.mpr hl)
  apply (le_of_mul_le_mul_right _ hq)
  field_simp
  nlinarith

/-- Exact folded-action reader. t is the absolute query offset, noise includes
    the small source displacement in v. Tube centre translations cancel. -/
theorem folded_query_error (c t s lo hi v noise d : ℝ) (F : ℝ → ℝ)
    (hc : 0<c) (ht : 0<t) (hd : 0≤d) (hl : lo≤s) (hr : s≤hi)
    (lip : ∀ x, lo≤x → x≤hi → |F x-F s| ≤ d*|x-s|) :
    t*|F (max lo (min hi ((v-(v-c*t*s+noise))/(c*t))))-F s|
      ≤ (d/c)*|noise| := by
  let u := (v-(v-c*t*s+noise))/(c*t)
  let x := max lo (min hi u)
  have h₁ : lo≤x := le_max_left _ _
  have h₂ : x≤hi := max_le (by linarith) (min_le_left _ _)
  have h := lip x h₁ h₂
  have hclip : |x-s| ≤ |u-s| := clip_error lo hi s u hl hr
  have eu : u-s = -noise/(c*t) := by dsimp [u]; field_simp; ring
  rw [eu, abs_div, abs_neg, abs_of_pos (mul_pos hc ht)] at hclip
  have hc' : |x-s| * (c*t) ≤ |noise| := (le_div_iff₀ (mul_pos hc ht)).mp hclip
  have scaled := mul_le_mul_of_nonneg_left hc' hd
  change t*|F x-F s| ≤ (d/c)*|noise|
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left h (mul_pos hc ht).le]

/-- Reweight the triangular test at the folded reference action. -/
theorem folded_screen (A beta c rho H mass risk : ℝ) (hA : 0≤A)
    (hb : 0≤beta) (h₁ : beta≤1) (hm : 0≤mass) (width : H≤c*mass)
    (hr : risk≤rho*mass) (hs : A*(beta*c+(1-beta)*rho)≤1) :
    A*(beta*H+(1-beta)*risk) ≤ mass := by
  have f := mul_le_mul_of_nonneg_left width hb
  have g := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h₁)
  have z := mul_le_mul_of_nonneg_left (add_le_add f g) hA
  have l := mul_le_mul_of_nonneg_right hs hm
  linarith only [z, l]

#print axioms code_append
#print axioms code_injective
#print axioms half_span
#print axioms shrink_risk
#print axioms tail_margin
#print axioms hard_interval_slack
#print axioms clip_error
#print axioms exact_curve_transfer
#print axioms grid_tent
#print axioms folded_query_error
#print axioms folded_screen
end M2CantorFamily

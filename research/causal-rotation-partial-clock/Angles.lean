import Network
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
namespace PhaseCost.Angles
open Real Finset
def cis (t : ℝ) := Complex.exp (t * Complex.I)

theorem cis_unit (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_nat (n : ℕ) (x : ℝ) : cis ((n:ℝ)*x) = cis x ^ n := by
  simp only [cis, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

theorem cis_im (x : ℝ) : (cis x).im = Real.sin x := Complex.exp_ofReal_mul_I_im _

theorem cis_lip (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
  have e : cis x - cis y = (cis (x-y)-1)*cis y := by
    rw [sub_mul, one_mul, ← cis_add, sub_add_cancel]
  rw [e, norm_mul, cis_unit, mul_one]
  have sq : ‖cis (x-y)-1‖^2 = 2 - 2*Real.cos (x-y) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [cis, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [sin_sq_add_cos_sq (x-y)]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x:=x-y), sq_abs (x-y),
    norm_nonneg (cis (x-y)-1), abs_nonneg (x-y)]

theorem pi_bounds : 3 < π ∧ 2*π < 7 := by
  have pos : 0 < π/6 := by linarith [pi_pos]
  have lo := Real.sin_lt pos
  have hi := Real.lt_tan pos (by linarith [pi_pos])
  rw [Real.sin_pi_div_six] at lo
  rw [Real.tan_pi_div_six] at hi
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have est : 1 / Real.sqrt 3 < 7/12 := by
    apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)).2
    nlinarith [Real.sqrt_nonneg 3]
  constructor <;> linarith

theorem linear_pack (D : Finset ℕ) (f : ℕ → ℝ) (h : ℝ)
    (sep : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → h < |f i - f j|)
    (L H : ℝ) (bound : ∀ i ∈ D, L ≤ f i ∧ f i ≤ H) (non : D.Nonempty) :
    (D.card:ℝ)*h ≤ H-L+h := by
  induction D using Finset.strongInductionOn generalizing L with
  | _ D ih =>
    obtain ⟨i, hi, least⟩ := exists_min_image D f non
    have low := (bound i hi).1
    have high := (bound i hi).2
    have card : ((D.erase i).card:ℝ)+1 = D.card := by exact_mod_cast card_erase_add_one hi
    by_cases e : (D.erase i).Nonempty
    · have s : ∀ a ∈ D.erase i, ∀ b ∈ D.erase i, a ≠ b → h < |f a-f b| :=
        fun a ha b hb => sep a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
      have r : ∀ a ∈ D.erase i, L+h ≤ f a ∧ f a ≤ H := by
        intro a ha
        obtain ⟨ne, mem⟩ := mem_erase.mp ha
        have separated := sep a mem i hi ne
        rw [abs_of_nonneg (sub_nonneg.mpr (least _ mem))] at separated
        exact ⟨by linarith, (bound a mem).2⟩
      have pack := ih _ (erase_ssubset hi) s (L+h) r e
      rw [← card]
      linarith
    · rw [not_nonempty_iff_eq_empty.mp e, card_empty, Nat.cast_zero] at card
      rw [← card]
      linarith

/-- The two most separated endpoints also satisfy the wrap-around test. -/
theorem circular (D : Finset ℕ) (f : ℕ → ℝ) (L : ℝ)
    (hL : 0 < L) (large : 1 < D.card) :
    ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧
      ∃ k : ℤ, |f a - f b - (k:ℝ)*L| * D.card ≤ L := by
  let m := fun i => ⌊f i / L⌋
  let v := fun i => f i - (m i:ℝ)*L
  have rangeV (i) : 0 ≤ v i ∧ v i < L := by
    have lo := (le_div_iff₀ hL).mp (Int.floor_le (f i/L))
    have hi := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (f i/L))
    unfold v m
    constructor <;> linarith
  have non : D.Nonempty := card_pos.mp (by omega)
  have num : 0 < (D.card:ℝ) := by exact_mod_cast (show 0 < D.card by omega)
  by_contra! no
  have sep (i) (hi : i ∈ D) (j) (hj : j ∈ D) (hij : i ≠ j) :
      L/D.card < |v i-v j| := by
    have d := no i hi j hj hij (m i-m j)
    rw [Int.cast_sub] at d
    apply (div_lt_iff₀ num).mpr
    rw [show v i-v j = f i-f j-((m i:ℝ)-(m j:ℝ))*L by unfold v; ring]
    exact d
  obtain ⟨i, hi, bottom⟩ := exists_min_image D v non
  obtain ⟨j, hj, top⟩ := exists_max_image D v non
  have neq : j ≠ i := by
    intro e
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp large
    have gap := sep a ha b hb ne
    have r : v a = v b := by rw [e] at top; linarith [top _ ha, top _ hb, bottom _ ha, bottom _ hb]
    rw [r, sub_self, abs_zero] at gap
    exact (not_lt_of_ge (by positivity)) gap
  have across := no j hj i hi neq (m j - m i + 1)
  rw [Int.cast_add, Int.cast_sub, Int.cast_one,
    show f j-f i-((m j:ℝ)-m i+1)*L = v j-v i-L by unfold v; ring] at across
  have neg : v j-v i-L ≤ 0 := by linarith [(rangeV j).2,(rangeV i).1]
  rw [abs_of_nonpos neg] at across
  have wrap := (div_lt_iff₀ num).mpr across
  have pack := linear_pack D v _ sep (v i) (v j) (fun a ha => ⟨bottom a ha,top a ha⟩) non
  rw [mul_div_cancel₀ _ num.ne'] at pack
  linarith

theorem sine_near (D : Finset ℕ) (f : ℕ → ℝ) (h : 1 < D.card) :
    ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ |Real.sin (f a - f b)| * D.card ≤ 4 := by
  obtain ⟨a,ha,b,hb,ne,k,good⟩ := circular D f π pi_pos h
  refine ⟨a,ha,b,hb,ne,?_⟩
  have u := Real.abs_sin_le_abs (x:=f a-f b-k*π)
  rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at u
  exact (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)).trans (good.trans (by linarith [pi_bounds.2]))

theorem chord_near (D : Finset ℕ) (f : ℕ → ℝ) (h : 1 < D.card) :
    ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ ‖cis (f a) - cis (f b)‖ * D.card ≤ 7 := by
  obtain ⟨a,ha,b,hb,ne,k,good⟩ := circular D f (2*π) (by positivity) h
  refine ⟨a,ha,b,hb,ne,?_⟩
  have e : cis (f a-(k:ℝ)*(2*π)) = cis (f a) := by
    apply Complex.ext
    · simp only [cis, Complex.exp_ofReal_mul_I_re, Real.cos_sub_int_mul_two_pi]
    · simp only [cis, Complex.exp_ofReal_mul_I_im, Real.sin_sub_int_mul_two_pi]
  have u := cis_lip (f a - k*(2*π)) (f b)
  rw [e, show f a-k*(2*π)-f b = f a-f b-k*(2*π) by ring] at u
  exact (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)).trans (good.trans pi_bounds.2.le)

/-- A strict record in radians. Existence of k below is equivalent to using
the nearest integer at q, independently of whether k is chosen minimally. -/
def Record (q : ℕ) (θ : ℝ) : Prop :=
  ∃ k : ℤ, ∀ d : ℕ, 0 < d → d < q → ∀ j : ℤ,
    |(q:ℝ)*θ - k*π| < |(d:ℝ)*θ - j*π|

theorem determinant {q d : ℕ} {θ : ℝ} (rec : Record q θ)
    (hd : 0 < d) (lt : d < q) (j : ℤ) :
    π < (2*(q:ℝ)) * |(d:ℝ)*θ - j*π| := by
  obtain ⟨k, h⟩ := rec
  have e := h d hd lt j
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  have qr : (d:ℝ) < q := by exact_mod_cast lt
  have pos := lt_trans dr qr
  have less : (d:ℝ) * |(q:ℝ)*θ-k*π| < (q:ℝ) * |(d:ℝ)*θ-j*π| :=
    (mul_lt_mul_of_pos_left e dr).trans_le (mul_le_mul_of_nonneg_right qr.le (abs_nonneg _))
  have id : (↑((q:ℤ)*j-(d:ℤ)*k):ℝ)*π =
      (d:ℝ)*((q:ℝ)*θ-k*π) - (q:ℝ)*((d:ℝ)*θ-j*π) := by push_cast; ring
  have ne : (q:ℤ)*j-(d:ℤ)*k ≠ 0 := by
    intro eq
    rw [eq, Int.cast_zero, zero_mul] at id
    have hEq := congrArg (fun x : ℝ => |x|) (sub_eq_zero.mp id.symm)
    simp only [abs_mul, abs_of_pos dr, abs_of_pos pos] at hEq
    exact less.ne hEq
  have one : (1:ℝ) ≤ |(↑((q:ℤ)*j-(d:ℤ)*k):ℝ)| := by exact_mod_cast Int.one_le_abs ne
  have lower := mul_le_mul_of_nonneg_right one pi_pos.le
  rw [one_mul, ← abs_of_pos pi_pos, ← abs_mul, id] at lower
  have upper := lower.trans (abs_sub _ _)
  rw [abs_mul, abs_of_pos dr, abs_mul (q:ℝ), abs_of_pos pos, abs_of_pos pi_pos] at upper
  linarith

theorem sine_at_scale {T : ℝ} (big : 8 ≤ T) :
    2*Real.sqrt 2 / T < Real.sin (π/T) := by
  have pt : 0 < T := by linarith
  have lo := pi_bounds.1
  have hi := pi_bounds.2
  have pos : 0 < π/T := by positivity
  have low : 3/T < π/T := by exact div_lt_div_of_pos_right lo pt
  have high : π/T ≤ 1/2 := (div_le_iff₀ pt).mpr (by linarith)
  have aux : (π/T)^3 ≤ (π/T)/4 := by
    have sq : (π/T)^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ pos.le high _
    nlinarith [mul_le_mul_of_nonneg_right sq pos.le]
  have root : 2*Real.sqrt 2 < 23/8 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have r : 2*Real.sqrt 2 / T < 23/24*(3/T) := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by linarith) pt
  linarith [Real.sin_ge_sub_cube pos.le]

theorem sine_lower {q d : ℕ} {θ : ℝ} (rec : Record q θ)
    (big : 8 ≤ 2*q) (hd : 0 < d) (lt : d < q) :
    2*Real.sqrt 2 / (2*(q:ℝ)) < |Real.sin ((d:ℝ)*θ)| := by
  let t := (d:ℝ)*θ
  let j := ⌊t/π + 1/2⌋
  have pi := pi_pos
  have top : |t-(j:ℝ)*π| ≤ π/2 := by
    have a : (j:ℝ)-1/2 ≤ t/π := by unfold j; linarith [Int.floor_le (t/π+1/2)]
    have b : t/π < (j:ℝ)+1/2 := by unfold j; linarith [Int.lt_floor_add_one (t/π+1/2)]
    rw [abs_le]
    constructor <;> linarith [(le_div_iff₀ pi).mp a, (div_lt_iff₀ pi).mp b]
  have high : (8:ℝ) ≤ 2*q := by exact_mod_cast big
  have pq : 0 < 2*(q:ℝ) := by linarith
  have gap : π / (2*(q:ℝ)) < |t-(j:ℝ)*π| :=
    (div_lt_iff₀ pq).mpr (by rw [mul_comm]; exact determinant rec hd lt j)
  have monotone := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by have h : 0 < π/(2*(q:ℝ)) := by positivity
        linarith) top gap.le
  have id : Real.sin |t-(j:ℝ)*π| = |Real.sin t| := by
    have e : |Real.sin (t-(j:ℝ)*π)| = |Real.sin t| := by
      rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have nn := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (top.trans (by linarith))
    rw [← e]
    rcases le_total 0 (t-(j:ℝ)*π) with h|h
    · rw [abs_of_nonneg h] at nn ⊢
      exact (abs_of_nonneg nn).symm
    · rw [abs_of_nonpos h, Real.sin_neg] at nn ⊢
      exact (abs_of_nonpos (by linarith)).symm
  rw [id] at monotone
  exact (sine_at_scale high).trans_le monotone

theorem sine_pair {q : ℕ} {θ : ℝ} (rec : Record q θ) (big : 8 ≤ 2*q)
    {a b : ℕ} (ha : a < q) (hb : b < q) (ne : a ≠ b) :
    2*Real.sqrt 2 / (2*(q:ℝ)) < |Real.sin ((a:ℝ)*θ-(b:ℝ)*θ)| := by
  rcases lt_or_gt_of_ne ne with h|h
  · have u := sine_lower (d:=b-a) rec big (by omega) (by omega)
    rw [Nat.cast_sub h.le, show ((b:ℝ)-a)*θ = -((a:ℝ)*θ-(b:ℝ)*θ) by ring, sin_neg,
      abs_neg] at u
    exact u
  · have u := sine_lower (d:=a-b) rec big (by omega) (by omega)
    rw [Nat.cast_sub h.le, sub_mul] at u
    exact u

theorem chord_lower (x y : ℝ) :
    |Real.sin (x-y)| ≤ ‖cis x - cis y‖ := by
  have e : cis x - cis y = (cis (x-y)-1)*cis y := by
    rw [sub_mul, one_mul, ← cis_add, sub_add_cancel]
  rw [e, norm_mul, cis_unit, mul_one]
  have h := Complex.abs_im_le_norm (cis (x-y)-1)
  rwa [Complex.sub_im, Complex.one_im, sub_zero, cis_im] at h

#print axioms cis_unit
#print axioms cis_add
#print axioms cis_zero
#print axioms cis_nat
#print axioms cis_im
#print axioms cis_lip
#print axioms pi_bounds
#print axioms linear_pack
#print axioms circular
#print axioms sine_near
#print axioms chord_near
#print axioms determinant
#print axioms sine_at_scale
#print axioms sine_lower
#print axioms sine_pair
#print axioms chord_lower

end PhaseCost.Angles

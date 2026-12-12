import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All powers in the finite schedule are natural powers.  No asymptotic
or floating-point computation enters these inequalities. -/
namespace PhaseCost.Growth

variable {T W S r n u d a b c e M B : ℕ}

def block (T j : ℕ) := T / (128 * 2^j)
def spent (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => spent T j + 12*block T j

theorem half_block (T j : ℕ) : 2*block T (j+1) ≤ block T j := by
  unfold block
  rw [pow_succ, ← mul_assoc, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

theorem budget (T j : ℕ) : 16*(spent T j + 24*block T j) ≤ 3*T := by
  induction j with
  | zero =>
    have h := Nat.mul_div_le T 128
    simp only [spent, block, pow_zero, mul_one]
    omega
  | succ j ih =>
    rw [spent]
    have h := half_block T j
    omega

theorem last_budget (T j : ℕ) :
    2 * (spent T j + 28 * block T 0) ≤ T := by
  have h := budget T j
  have hb : 128 * block T 0 ≤ T := by simpa [block] using Nat.mul_div_le T 128
  omega

theorem block_size (big : 2^18 ≤ T) (hu : u^2 ≤ T) (hu0 : 0 < u) :
    2 ≤ T/(128*u) ∧ T ≤ 256*u*(T/(128*u)) := by
  have lo : 2*(128*u) ≤ T := by
    by_cases h : u ≤ 1024
    · omega
    have f := Nat.mul_le_mul_right u (show 256 ≤ u by omega)
    rw [sq] at hu
    omega
  have small := (Nat.le_div_iff_mul_le (by omega : 0 < 128*u)).2 lo
  refine ⟨small, ?_⟩
  have h := Nat.div_add_mod T (128*u)
  have r0 := Nat.mod_lt T (by omega : 0 < 128*u)
  have mult := Nat.mul_le_mul_left (128*u) small
  rw [show 256*u = 2*(128*u) by omega, mul_assoc]
  omega

theorem hop_mass (hT : 0 < T) (small : 2^96*W ≤ T^5)
    (scale : T ≤ 256*u*n) (mass : n^5*T ≤ 2^22*W*a) :
    2^34*T ≤ u^5*a := by
  apply Nat.le_of_mul_le_mul_left (c:=T^5) _ (by positivity)
  calc
    T^5*(2^34*T) ≤ (256*u*n)^5*(2^34*T) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left scale _)
    _ = 2^74*u^5*(n^5*T) := by ring
    _ ≤ 2^74*u^5*(2^22*W*a) := Nat.mul_le_mul_left _ mass
    _ = (2^96*W)*(u^5*a) := by ring
    _ ≤ T^5*(u^5*a) := Nat.mul_le_mul_right _ small

theorem support_size (hT : 0 < T) (mass : 2^34*T ≤ u*d*a) (cap : a*r ≤ 20*T) :
    2^29*r ≤ u*d := by
  apply Nat.le_of_mul_le_mul_right (c:=20*T) _ (by positivity)
  calc
    (2^29*r)*(20*T) = 10737418240 * (T*r) := by ring
    _ ≤ 2^34 * (T*r) := Nat.mul_le_mul_right _ (by decide)
    _ = (2^34*T)*r := by ring
    _ ≤ u*d*a*r := Nat.mul_le_mul_right _ mass
    _ = (u*d)*(a*r) := by ring
    _ ≤ (u*d)*(20*T) := Nat.mul_le_mul_left _ cap

theorem patch_bound {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 ≤ lam)
    (unit : σ^2*T = 1) (early : r^2 ≤ T) (scale : 1 ≤ u)
    (long : r ≤ u*d) (chord : lam*d ≤ 7)
    (boxes : (B : ℝ) ≤ (1 + 4*lam/σ)^2) :
    B*r^2 ≤ 2^10*u^2*T := by
  have he : (r:ℝ)^2 ≤ T := by exact_mod_cast early
  have hu : (1:ℝ) ≤ u := by exact_mod_cast scale
  have hl : (r:ℝ) ≤ (u:ℝ)*d := by exact_mod_cast long
  have lr : lam*r ≤ 7*u := by
    have h := mul_le_mul_of_nonneg_left hl hlam
    have h' := mul_le_mul_of_nonneg_right chord (Nat.cast_nonneg (α:=ℝ) u)
    linarith
  have sr : σ*r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left he (sq_nonneg σ)
    nlinarith [sq_nonneg (σ*r-1)]
  have aux : (1+4*lam/σ) * (σ*r) ≤ 32*u := by
    rw [show (1+4*lam/σ) * (σ*r) = σ*r + 4*(lam*r) by field_simp]
    linarith
  have realBound : (B:ℝ) * r^2 ≤ (2:ℝ)^10 * u^2 * T := by
    calc
      _ = (B:ℝ) * (σ*r)^2 * T := by
        rw [show (B:ℝ) * (σ*r)^2 * T = B * (r:ℝ)^2 * (σ^2*T) by ring, unit, mul_one]
      _ ≤ (1+4*lam/σ)^2 * (σ*r)^2 * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right boxes (sq_nonneg _)) (by positivity)
      _ = ((1+4*lam/σ) * (σ*r))^2 * T := by ring
      _ ≤ (32*(u:ℝ))^2 * T :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) aux 2) (by positivity)
      _ = _ := by ring
  exact_mod_cast realBound

theorem outer_count {D : ℕ} (h : 2^34*T ≤ u*D*a) (few : D ≤ 2^20*r) :
    2^14*T ≤ a*r*u := by
  apply Nat.le_of_mul_le_mul_left (c:=2^20) _ (by decide)
  calc
    2^20*(2^14*T) = 2^34*T := by ring
    _ ≤ u*D*a := h
    _ ≤ u*(2^20*r)*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ few)
    _ = _ := by ring

/-- No slow three-hop stage.  'pack' is equivalent to the largest-patch
estimate together with injectivity on that patch. -/
theorem early_growth {d₁ d₃ : ℕ} (hT : 0 < T) (start : u^4 ≤ r)
    (ma : 2^34*T ≤ u*d₁*a) (mc : 2^34*T ≤ u*d₃*c)
    (cap : M*r ≤ 20*T) (patch : B*r^2 ≤ 2^10*u^2*T)
    (pack : a*c ≤ M*B) : 2^20*r < d₁ ∨ 2^20*r < d₃ := by
  by_contra! hn
  have lo := Nat.mul_le_mul (outer_count ma hn.1) (outer_count mc hn.2)
  have impossible : 2^28 * T^2 ≤ (20*2^10) * T^2 := by
    calc
      _ = (2^14*T)*(2^14*T) := by ring
      _ ≤ a*r*u*(c*r*u) := lo
      _ = a*c*(r^2*u^2) := by ring
      _ ≤ M*B*(r^2*u^2) := Nat.mul_le_mul_right _ pack
      _ = (B*r^2)*(M*u^2) := by ring
      _ ≤ (2^10*u^2*T)*(M*u^2) := Nat.mul_le_mul_right _ patch
      _ = (M*u^4)*(2^10*T) := by ring
      _ ≤ (M*r)*(2^10*T) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M start)
      _ ≤ (20*T)*(2^10*T) := Nat.mul_le_mul_right _ cap
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right impossible (by positivity)
  omega

theorem reach_threshold (hS : 0 < S) (R : ℕ → ℕ → Prop) (init : R 0 1)
    (step : ∀ j r, (2^20)^j ≤ r → r < S → R j r → R (j+1) (min S (2^20*r))) :
    ∃ j, R j S := by
  by_contra! no
  have all (j : ℕ) : R j ((2^20)^j) ∧ (2^20)^j < S := by
    induction j with
    | zero =>
      have ne : S ≠ 1 := by intro ht; rw [← ht] at init; exact no 0 init
      exact ⟨init, by simp; omega⟩
    | succ j ih =>
      have x := step j _ le_rfl ih.2 ih.1
      rw [← pow_succ'] at x
      by_cases h : S ≤ (2^20)^(j+1)
      · rw [min_eq_left h] at x
        exact False.elim (no _ x)
      rw [min_eq_right (le_of_not_ge h)] at x
      exact ⟨x, lt_of_not_ge h⟩
  exact (Nat.lt_pow_self (n:=S) (a:=2^20) (by decide)).not_ge (all S).2.le

theorem double_fiber {x y K : ℕ} (h : x^2 ≤ K) (g : y^2 ≤ K) :
    x*y ≤ K := by
  rcases le_total x y with e | e
  · exact (Nat.mul_le_mul_right y e).trans (by simpa [sq] using g)
  · exact (Nat.mul_le_mul_left x e).trans (by simpa [sq] using h)

/-- 'full' uses three close spacers on the odd-numbered families.
'first' and 'last' are the separate pair-of-length estimates. -/
theorem seven_hops {d₁ d₃ d₅ d₇ : ℕ} (hT : 0 < T)
    (ma : 256*T ≤ d₁*a) (mb : 256*T ≤ d₃*b)
    (mc : 256*T ≤ d₅*c) (me : 256*T ≤ d₇*e)
    (small : M^2 ≤ 100*T) (full : a*b*c*e ≤ M)
    (first : (d₁*d₃)^2 ≤ T^2*(15*M^3)) (last : (d₅*d₇)^2 ≤ T^2*(15*M^3)) :
    False := by
  have size := double_fiber first last
  have bad : 256^4*T^4 ≤ 150000*T^4 := by
    calc
      _ = (256*T)*(256*T)*((256*T)*(256*T)) := by ring
      _ ≤ d₁*a*(d₃*b)*(d₅*c*(d₇*e)) := Nat.mul_le_mul (Nat.mul_le_mul ma mb) (Nat.mul_le_mul mc me)
      _ = (d₁*d₃*(d₅*d₇))*(a*b*c*e) := by ring
      _ ≤ (T^2*(15*M^3))*M := Nat.mul_le_mul size full
      _ = 15*T^2*(M^2)^2 := by ring
      _ ≤ 15*T^2*(100*T)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2)
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right bad (by positivity)
  omega

#print axioms half_block
#print axioms budget
#print axioms last_budget
#print axioms block_size
#print axioms hop_mass
#print axioms support_size
#print axioms patch_bound
#print axioms outer_count
#print axioms early_growth
#print axioms reach_threshold
#print axioms double_fiber
#print axioms seven_hops
end PhaseCost.Growth

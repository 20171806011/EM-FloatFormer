import Words
import Marks

noncomputable section
namespace Marginal

variable {M : Type} {p : ℕ} {η δ : ℝ}

/-- This stronger comparator knows the exact date on every write and at
    stopping, including in all its answer coefficients. -/
structure Machine (M : Type) where
  init : M
  next : ℕ → M → Input → M
  stop : ℕ → M → Plan

def label (c : Machine M) : Word → M
  | [] => c.init
  | a::w => c.next w.length (label c w) a

structure Certified (M : Type) (p : ℕ) (η δ : ℝ) extends Machine M where
  x : Word → ℝ
  pos : ∀ w, 0 < x w
  bound : ∀ w, x w ≤ 1
  exact_age : ∀ w, age η w * (x w)^p = 1
  risk : ∀ w, excess (stop w.length (label toMachine w)) (x w) ≤ δ^2

def privateClock (c : Machine M) :=
  (∀ t m a, c.next t m a = c.next 0 m a) ∧ (∀ t m, c.stop t m = c.stop 0 m)

/-- Powers instead of real roots: x and z stand for inverse ages to 1/p. -/
theorem power_error {x z : ℝ} (a : 0 ≤ x) (b : x ≤ z) (p : ℕ) :
    z*(z^p-x^p) ≤ p*(z-x)*z^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have u := mul_le_mul_of_nonneg_left ih (a.trans b)
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b p)
      (mul_nonneg (a.trans b) (sub_nonneg.mpr b))
    rw [Nat.cast_succ,pow_succ,pow_succ]
    linarith

theorem age_error {x z u v R U : ℝ} (hp : 0 < p)
    (a : 0 < x) (b : 0 < z) (c : 0 < u) (d : 0 < v)
    (r : 0 < R) (k : u ≤ U) (l : v ≤ R^p)
    (e : u*x^p = 1) (f : v*z^p = 1) (hd : 0 ≤ δ)
    (g : |x-z| ≤ 3*δ) : u-v ≤ R*p*(3*δ)*U := by
  have ub : 0 < U := c.trans_le k
  by_cases q : u ≤ v
  · exact (sub_nonpos.mpr q).trans (by positivity)
  have xz : x ≤ z := by
    apply le_of_pow_le_pow_left₀ hp.ne' b.le
    apply le_of_mul_le_mul_left _ c
    rw [e,← f]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have rz : 1 ≤ R*z := by
    apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
    rw [one_pow,mul_pow,← f]
    exact mul_le_mul_of_nonneg_right l (by positivity)
  have j : z*(u-v) ≤ p*(z-x)*u := by
    calc
      _ = u*v*(z*(z^p-x^p)) := by linear_combination v*z*e - u*z*f
      _ ≤ u*v*(p*(z-x)*z^p) :=
        mul_le_mul_of_nonneg_left (power_error a.le xz p) (by positivity)
      _ = _ := by linear_combination (u*p*(z-x))*f
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr xz)] at g
  calc
    _ ≤ R*(z*(u-v)) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by linarith) rz
    _ ≤ R*(p*(z-x)*u) := mul_le_mul_of_nonneg_left j r.le
    _ ≤ R*(p*(3*δ)*U) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left g (by positivity))
        k c.le (by positivity)) r.le
    _ = _ := by ring

variable (C : Certified M p η δ)

theorem common_date {w v : Word} (hd : 0 ≤ δ) (t : w.length = v.length)
    (same : label C.toMachine w = label C.toMachine v) :
    |C.x w-C.x v| ≤ 3*δ := by
  have z := C.risk w
  rw [t,same] at z
  exact same_plan (C.pos _).le (C.bound _) (C.pos _).le (C.bound _) hd z (C.risk v)

theorem same_age {w v : Word} (hp : 0 < p) (hd : 0 ≤ δ) (e : 0 ≤ η)
    (t : w.length = v.length) (same : label C.toMachine w = label C.toMachine v)
    {U R : ℝ} (r : 0 < R) (k : age η w ≤ U) (l : age η v ≤ R^p) :
    age η w-age η v ≤ R*p*(3*δ)*U :=
  age_error hp (C.pos _) (C.pos _) (lt_of_lt_of_le zero_lt_one (age_one η e w))
    (lt_of_lt_of_le zero_lt_one (age_one η e v)) r k l
    (C.exact_age _) (C.exact_age _) hd (common_date C hd t same)

end Marginal
#print axioms Marginal.power_error
#print axioms Marginal.age_error
#print axioms Marginal.common_date
#print axioms Marginal.same_age

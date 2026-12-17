import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Frozen Round 4 B.  Local lemmas; see README for the written assembly. -/
namespace ClockB
variable {M U G : Type*}

def run (f : M → U → M) (m : M) : List (Bool × U) → M
| [] => m
| x :: xs => run f (f m x.2) xs

def codes (g : ℕ → U → G) (T : ℕ) (i j : ℕ) : List (Bool × U) → List G
| [] => []
| x :: xs =>
  (if x.1 = true ∧ j < T then g j x.2 else g i x.2) ::
    codes g T (i+1) (j+1) xs

variable [AddCommMonoid G]

/-- Both dates really use the same physical row. A marked step can use the
later increment in the proof, even in a noncancellative monoid. -/
theorem dualRun {f : M → U → M} {valid : ℕ → M → Prop}
    {z : M → G} {g : ℕ → U → G} {T : ℕ}
    (reach : ∀ t m u, valid t m → valid (t+1) (f m u))
    (step : ∀ t m u, t < T → valid t m → z (f m u) = z m + g t u)
    (xs : List (Bool × U)) {m : M} {i j : ℕ}
    (hi : valid i m) (hj : valid j m) (ht : i + xs.length ≤ T) :
    z (run f m xs) = z m + (codes g T i j xs).sum := by
  induction xs generalizing i j m with
  | nil => simp [run, codes]
  | cons a xs ih =>
    simp only [List.length_cons] at ht
    rw [run, ih (reach _ _ _ hi) (reach _ _ _ hj) (by omega), codes, List.sum_cons]
    by_cases h : a.1 = true ∧ j < T
    · rw [ite_eq_left h, step _ _ _ h.2 hj, add_assoc]
    · rw [ite_eq_right h, step _ _ _ (by omega : i < T) hi, add_assoc]

theorem permutationInvisible {f : M → U → M} {valid : ℕ → M → Prop}
    {z : M → G} {g : ℕ → U → G} {T : ℕ}
    (reach : ∀ t m u, valid t m → valid (t+1) (f m u))
    (step : ∀ t m u, t < T → valid t m → z (f m u) = z m + g t u)
    (xs ys : List (Bool × U)) {m : M} {i j : ℕ}
    (hi : valid i m) (hj : valid j m)
    (hx : i + xs.length ≤ T) (hy : i + ys.length ≤ T)
    (hperm : (codes g T i j xs).Perm (codes g T i j ys)) :
    z (run f m xs) = z (run f m ys) := by
  rw [dualRun reach step xs hi hj hx, dualRun reach step ys hi hj hy, hperm.sum_eq]

/-- Pairwise swap totals computed on the two axes. -/
theorem swapMass {a b k T δ : ℝ}
    (hk : T / 4 ≤ k) (hδ : 2 < T * δ) (hp : 0 < δ)
    (hm : k * δ ≤ a + b) : 1 / 4 < max a b := by
  have h1 : T / 4 * δ ≤ k * δ := mul_le_mul_of_nonneg_right hk hp.le
  have h2 := le_max_left a b
  have h3 := le_max_right a b
  nlinarith

theorem nearPeriodFails {D T ε k : ℝ} (ht : 0 < T)
    (hd : 2 < T * D) (he : T * ε ≤ 1) (hk : 1 ≤ k) :
    ε / 2 < k * D := by
  have hp : 0 < D := by nlinarith
  have h : ε / 2 < D := by nlinarith
  nlinarith

theorem scaledCollision {d σ ε : ℝ} (hε : 0 < ε) (hne : ε < σ) (hd : 2*ε < d) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ 2*ε < a*d ∧ a*d ≤ 2*σ := by
  by_cases h : d ≤ 2*σ
  · exact ⟨1, one_pos, le_rfl, by simpa, by simpa⟩
  have hp : 0 < d := by linarith
  refine ⟨2*σ/d, div_pos (by linarith) hp,
    (div_le_one hp).2 (le_of_not_ge h), ?_⟩
  rw [div_mul_cancel₀ _ hp.ne']
  constructor <;> linarith

theorem incompatibleReceipt {x y r ε : ℝ} (h : 2*ε < |x-y|)
    (hx : |x-r| ≤ ε) (hy : |y-r| ≤ ε) : False := by
  rw [abs_le] at hx hy
  have hh : |x-y| ≤ 2*ε := abs_le.2 ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge hh) h

/-- A scalar residual about a median and a frozen half-input offset. -/
theorem residual {a m u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    |a*u - (m*u + (a-m)/2)| ≤ |a-m|/2 := by
  rw [show a*u - (m*u + (a-m)/2) = (a-m) * (u-1/2) by ring, abs_mul]
  have h : |u-1/2| ≤ 1/2 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (a-m))]

/-- Strict period at the full error budget on the record path. -/
theorem strictModulus {T σ ε : ℝ} (ht : 0 < T) (he : 0 < ε) (hs : σ = T*ε) :
    2*(σ+ε) < (2*ε/T)*(T^2+T+1) := by
  rw [hs]
  field_simp
  nlinarith

/-- Centering does not require a running correction register. -/
theorem centered (x y c d u t : ℝ) :
    (3*(x-c)-4*(y-d))/5+(u-1/2)*t =
    ((3*x-4*y)/5+u*t)-((3*c-4*d)/5+t/2) := by ring

/-- The error in each of the two legal writes is strictly within the inball. -/
theorem twoCycle {a : ℝ} (ha : 0 < a) :
    (3*(2*a)-4*(-a))/5 = 2*a ∧ (4*(2*a)+3*(-a))/5 = a ∧
    a^2 < (5*a^2)/4 := by
  exact ⟨by ring, by ring, by nlinarith [sq_pos_of_pos ha]⟩

/-- Centered input controls for that physical two-cycle. -/
theorem cycleInputs {a T : ℝ} (ha : 0 < a) (ht : 0 < T) (h : 4*T*a ≤ 1) :
    0 ≤ 1/2+2*T*a ∧ 1/2+2*T*a ≤ 1 ∧
    0 ≤ 1/2-2*T*a ∧ 1/2-2*T*a ≤ 1 := by
  have hp := mul_pos ht ha
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Algebraic constant after inserting the two support-function limits. -/
theorem capConstant {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (he : s^2 = 3) :
    p * (1/p)^2 * (3/p)^2 / (3*s/2) = 2*s/p^3 := by
  field_simp
  nlinarith

#print axioms dualRun
#print axioms permutationInvisible
#print axioms swapMass
#print axioms nearPeriodFails
#print axioms scaledCollision
#print axioms incompatibleReceipt
#print axioms residual
#print axioms strictModulus
#print axioms centered
#print axioms twoCycle
#print axioms cycleInputs
#print axioms capConstant
end ClockB

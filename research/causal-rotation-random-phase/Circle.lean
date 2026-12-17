import Pulse
import Mathlib.Analysis.Real.Sqrt

/-! A pair of real rotation inputs, actual noise offsets, and a gap
     guaranteeing that the two accuracy intervals are disjoint. -/
noncomputable section
namespace Pulse.Circle

abbrev Vec := Bool → ℝ
def one : Vec := fun i => if i then 0 else 1
def turn (x : Vec) : Vec := fun i =>
  if i then (4*x false + 3*x true)/5 else (3*x false - 4*x true)/5

def plant (u : ℕ → ℝ) : ℕ → Vec
  | 0 => fun _ => 0
  | n+1 => fun i => turn (plant u n) i + one i * u n

def pulse (j : ℕ) : ℕ → ℝ := fun n => if n = j then 1 else 0

def spin : ℕ → Vec
  | 0 => one
  | n+1 => turn (spin n)

def answerAt (T j : ℕ) (i : Bool) := plant (pulse j) T i / T
def noise (T : ℕ) := 1/Real.sqrt T
def eps (T : ℕ) := noise T / T

theorem first_input (n : ℕ) : plant (pulse 0) (n+1) = spin n := by
  induction n with
  | zero => funext i; cases i <;> norm_num [plant, spin, turn, one, pulse]
  | succ n ih => rw [plant, ih]; simp [pulse, spin]

theorem third_input (n : ℕ) : plant (pulse 2) (n+3) = spin n := by
  induction n with
  | zero => funext i; cases i <;> norm_num [plant, spin, turn, one, pulse]
  | succ n ih =>
    rw [show n.succ+3 = (n+3)+1 by omega, plant, ih]
    simp [pulse, spin, show n+3 ≠ 2 by omega]

theorem norm (n : ℕ) : spin n false ^ 2 + spin n true ^ 2 = 1 := by
  induction n with
  | zero => norm_num [spin, one]
  | succ n ih =>
    simp only [spin, turn, ite_false, ite_true, Bool.false_eq_true]
    linarith

theorem chord (n : ℕ) :
    (spin (n+2) false - spin n false)^2 + (spin (n+2) true - spin n true)^2 = 64/25 := by
  rw [spin, spin]
  simp only [turn, ite_false, ite_true, Bool.false_eq_true]
  linarith [norm n]

theorem big_axis (n : ℕ) : ∃ i, 1 < |spin (n+2) i - spin n i| := by
  by_contra! h
  have h1 := abs_le.mp (h false)
  have h2 := abs_le.mp (h true)
  have fact (x : ℝ) (h : -1 ≤ x ∧ x ≤ 1) : x^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
  linarith [fact _ h1, fact _ h2, chord n]

theorem legal {T : ℕ} (hT : 6 ≤ T) (n : ℕ) (i : Bool) :
    |-(spin n i / T)| ≤ noise T := by
  have h : (6:ℝ) ≤ T := by exact_mod_cast hT
  have p : (0:ℝ) < T := by linarith
  have a : |spin n i| ≤ 1 := by
    apply abs_le.mpr
    cases i <;> constructor <;>
      nlinarith [norm n, sq_nonneg (spin n false), sq_nonneg (spin n true)]
  have r := Real.sq_sqrt p.le
  have s : Real.sqrt T ≤ T := by nlinarith [Real.sqrt_nonneg (T:ℝ)]
  rw [abs_neg, abs_div, abs_of_pos p]
  exact (div_le_div_of_nonneg_right a p.le).trans
    (one_div_le_one_div_of_le (Real.sqrt_pos.2 p) s)

theorem geometry {T : ℕ} (hT : 6 ≤ T) :
    (∀ i, |-answerAt T 0 i| ≤ noise T ∧ |-answerAt T 2 i| ≤ noise T) ∧
    ∃ i, 2*eps T < |answerAt T 0 i - answerAt T 2 i| := by
  let n := T-3
  have f : plant (pulse 0) T = spin (n+2) := by
    exact (congrArg (plant (pulse 0)) (show T = n+2+1 by omega)).trans (first_input (n+2))
  have g : plant (pulse 2) T = spin n := by
    exact (congrArg (plant (pulse 2)) (show T = n+3 by omega)).trans (third_input n)
  simp only [answerAt, f, g]
  refine ⟨fun i => ⟨legal hT _ i, legal hT _ i⟩, ?_⟩
  obtain ⟨i,hi⟩ := big_axis n
  have h : (6:ℝ) ≤ T := by exact_mod_cast hT
  have p : (0:ℝ) < T := by linarith
  have s : 2 < Real.sqrt T := by
    nlinarith [Real.sq_sqrt p.le, Real.sqrt_nonneg (T:ℝ)]
  have small : 2*noise T < 1 := by
    rw [noise, ← mul_div_assoc, mul_one, div_lt_one (by linarith : 0 < Real.sqrt T)]
    exact s
  refine ⟨i, ?_⟩
  rw [← sub_div, abs_div, abs_of_pos p, eps, ← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right p).mpr (small.trans hi)

theorem disjoint {a b y δ : ℝ} (h : 2*δ < |a-b|) (hb : |y-b| ≤ δ) :
    δ < |y-a| := by
  by_contra! ha
  have := abs_le.mp ha
  have := abs_le.mp hb
  exact h.not_ge (abs_le.mpr ⟨by linarith [abs_le.mp ha, abs_le.mp hb],
    by linarith [abs_le.mp ha, abs_le.mp hb]⟩)

theorem physical_test {T : ℕ} (hT : 6 ≤ T) (f g h : Row) (rs : List Row)
    {x : ℝ} (hx : Prob x) (d : Bool → Decision) :
    (∀ i, |-answerAt T 0 i| ≤ noise T ∧ |-answerAt T 2 i| ≤ noise T) ∧
    (∃ i, 2*eps T < |answerAt T 0 i - answerAt T 2 i|) ∧
    3/4 ≤ risk d (tail rs (first f g h x)) (tail rs (third f g h x))
      (answerAt T 0) (answerAt T 2) :=
  ⟨(geometry hT).1, (geometry hT).2, per_seed _ _ _ _ hx _ _ _⟩

#print axioms first_input
#print axioms third_input
#print axioms norm
#print axioms chord
#print axioms big_axis
#print axioms legal
#print axioms geometry
#print axioms disjoint
#print axioms physical_test

end Pulse.Circle

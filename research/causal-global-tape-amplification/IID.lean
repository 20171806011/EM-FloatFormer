import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One chronological iid product law. All words are checked against that same tape. -/
noncomputable section
namespace Dimension
open Finset

structure Law (D : Type) [Fintype D] where
  p : D → ℝ
  ok : ∀ d, 0 ≤ p d
  total : ∑ d, p d = 1

def bit (h : Prop) : ℝ := by classical exact if h then 1 else 0
theorem yes {h} (u : h) : bit h=1 := by simp [bit,u]
theorem no {h} (u : ¬h) : bit h=0 := by simp [bit,u]

variable {D K : Type} [Fintype D]
def E (μ : Law D) : ℕ → (List D → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => ∑ d, μ.p d * E μ n (fun xs => f (d::xs))

def mass (μ : Law D) (n : ℕ) (G : List D → Prop) := E μ n (fun ds => bit (G ds))

variable {μ : Law D} {n m : ℕ} {f g : List D → ℝ} {G H : List D → Prop}

theorem mono (h : ∀ ds, ds.length=n → f ds ≤ g ds) : E μ n f ≤ E μ n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [E,E]
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
      (ih fun ds hds => h (d::ds) (by simp [hds])) (μ.ok d)

theorem same (h : ∀ ds, ds.length=n → f ds = g ds) : E μ n f = E μ n g :=
  le_antisymm (mono fun ds l => (h ds l).le) (mono fun ds l => (h ds l).ge)

theorem constant (μ : Law D) (n : ℕ) (c : ℝ) : E μ n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [E,ih,←sum_mul,μ.total,one_mul]

theorem scale (μ : Law D) (n : ℕ) (f : List D → ℝ) (c : ℝ) :
    E μ n (fun x => c*f x) = c*E μ n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [E,E,mul_sum]
    apply sum_congr rfl
    intro d _
    rw [ih (fun xs => f (d::xs)),mul_left_comm]

theorem minus (μ : Law D) (n : ℕ) (f g : List D → ℝ) :
    E μ n (fun x => f x - g x) = E μ n f - E μ n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [E,E,E,←sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    rw [←mul_sub,ih (fun xs => f (d::xs)) (fun xs => g (d::xs))]

theorem exchange [Fintype K] (μ : Law D) (n : ℕ) (f : K → List D → ℝ) :
    E μ n (fun ds => ∑ k, f k ds) = ∑ k, E μ n (f k) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [E]
    rw [sum_comm (γ:=K)]
    apply sum_congr rfl
    intro d _
    rw [ih (fun k xs => f k (d::xs)),mul_sum]

theorem bounds (μ : Law D) (n : ℕ) (G : List D → Prop) :
    0 ≤ mass μ n G ∧ mass μ n G ≤ 1 := by
  unfold mass
  constructor
  · rw [← constant μ n 0]
    exact mono fun _ _ => by unfold bit; split <;> simp
  · rw [← constant μ n 1]
    exact mono fun _ _ => by unfold bit; split <;> simp

theorem subset (imp : ∀ ds, ds.length=n → G ds → H ds) :
    mass μ n G ≤ mass μ n H := by
  apply mono
  intro ds l
  by_cases h : G ds
  · rw [yes h,yes (imp ds l h)]
  · rw [no h]
    unfold bit
    split <;> simp

theorem positive (h : 0 < mass μ n G) : ∃ ds, ds.length=n ∧ G ds := by
  by_contra! none
  have e : mass μ n G ≤ 0 := by
    rw [←constant μ n 0]
    exact mono fun ds l => (no (none ds l)).le
  exact h.not_ge e

theorem combine (μ : Law D) (n m : ℕ) (f : List D → ℝ) :
    E μ (n+m) f = E μ n (fun xs => E μ m (fun ys => f (xs++ys))) := by
  induction n generalizing f with
  | zero => simp [E]
  | succ n ih =>
    rw [Nat.succ_add,E,E]
    apply sum_congr rfl
    intro d _
    rw [ih (fun xs => f (d::xs))]
    rfl

theorem commute (μ : Law D) (n m : ℕ) (f : List D → List D → ℝ) :
    E μ n (fun x => E μ m (f x)) = E μ m (fun y => E μ n (fun x => f x y)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [E]
    rw [exchange μ m (fun d ys => μ.p d * E μ n (fun xs => f (d::xs) ys))]
    apply sum_congr rfl
    intro d _
    rw [scale μ m (fun ys => E μ n (fun xs => f (d::xs) ys)),ih (fun xs => f (d::xs))]

theorem rev (μ : Law D) (n : ℕ) (f : List D → ℝ) :
    E μ n (fun ds => f ds.reverse) = E μ n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [combine μ n 1 f,commute μ n 1 (fun xs ys => f (xs++ys))]
    rw [E,E]
    apply sum_congr rfl
    intro d _
    simp only [List.reverse_cons,E]
    exact congrArg (μ.p d * ·) (ih (fun xs => f (xs++[d])))

theorem prod (μ : Law D) (n m : ℕ) (G H : List D → Prop) :
    E μ n (fun x => E μ m (fun y => bit (G x ∧ H y))) = mass μ n G * mass μ m H := by
  have h (x : List D) : E μ m (fun y => bit (G x ∧ H y))=mass μ m H * bit (G x) := by
    by_cases a : G x
    · rw [yes a,mul_one]; exact same fun y _ => congrArg bit (propext (and_iff_right a))
    · simp [a,bit,constant]
  simp only [h]
  rw [scale μ n (fun x => bit (G x)),mul_comm]
  rfl

theorem force {A : List D → Prop} (h : ∀ x y, x.length=n → y.length=m →
    G x → H y → A (x++y)) : mass μ n G * mass μ m H ≤ mass μ (n+m) A := by
  unfold mass at *
  rw [combine]
  change mass μ n G * mass μ m H ≤ _
  rw [← prod]
  apply mono
  intro x lx
  apply mono
  intro y ly
  by_cases b : G x ∧ H y
  · rw [yes b,yes (h x y lx ly b.1 b.2)]
  · rw [no b]
    unfold bit
    split <;> simp

theorem avoid {A : List D → Prop} (h : ∀ x y, x.length=n → y.length=m →
    G x → H y → ¬A (x++y)) :
    mass μ (n+m) A ≤ 1 - mass μ n G * mass μ m H := by
  have z := force (μ:=μ) (A:=fun ds => ¬ A ds) h
  have e : mass μ (n+m) (fun ds => ¬A ds)=1-mass μ (n+m) A := by
    unfold mass
    rw [← constant μ (n+m) 1,←minus]
    apply same
    intro ds _
    by_cases b : A ds <;> simp [bit,b]
  linarith

theorem pick [Fintype K] (μ : Law D) (n : ℕ) (f : List D → K) {r : ℝ}
    (small : Fintype.card K * r < (1:ℝ)) :
    ∃ y, r < mass μ n (fun ds => f ds=y) := by
  classical
  by_contra! bad
  have e : (∑ k : K, mass μ n (fun ds => f ds=k))=1 := by
    unfold mass
    rw [←exchange μ n (fun k ds => bit (f ds=k))]
    simp [bit,constant]
  have h := sum_le_sum (s:=univ) (fun k _ => bad k)
  rw [e,sum_const,card_univ,nsmul_eq_mul] at h
  exact small.not_ge h

#print axioms yes
#print axioms no
#print axioms mono
#print axioms same
#print axioms constant
#print axioms scale
#print axioms minus
#print axioms exchange
#print axioms bounds
#print axioms subset
#print axioms positive
#print axioms combine
#print axioms commute
#print axioms rev
#print axioms prod
#print axioms force
#print axioms avoid
#print axioms pick

end Dimension

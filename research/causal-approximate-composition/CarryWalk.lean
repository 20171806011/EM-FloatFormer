import CarryBands
import CarryUpper

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k h : ℕ} {R : ℕ → ℕ → Prop} {a : ℕ → ℕ}

structure Walk (n : ℕ) (R : ℕ → ℕ → Prop) (a : ℕ → ℕ) (h k : ℕ) : Prop where
  first : a 0 = h
  done : a k = n
  up : ∀ i, i < k → a i < a (i+1)
  need : ∀ i, i < k → ¬ R (a i) (a (i+1))
  skip : ∀ i, i < k → ∀ j, a i < j → j < a (i+1) → R (a i) j

theorem walk_exists (last : ∀ h, h < n → ¬ R h n) (v : h ≤ n) :
    ∃ k a, Walk n R a h k := by
  induction d : n-h using Nat.strongRecOn generalizing h with
  | ind j ih =>
    by_cases g : h = n
    · subst h
      exact ⟨0,fun _ => n,rfl,rfl,by simp,by simp,by simp⟩
    have b : ∃ x, h < x ∧ ¬ R h x := ⟨n,by omega,last h (by omega)⟩
    have f := Nat.find_spec b
    have z := Nat.find_min' b (show h < n ∧ ¬ R h n from ⟨by omega,last h (by omega)⟩)
    obtain ⟨k,a,w⟩ := ih (n-Nat.find b) (by omega) z rfl
    let a' : ℕ → ℕ := fun i => Nat.casesOn i h a
    refine ⟨k+1,a',rfl,w.done,?_,?_,?_⟩
    · rintro (_|i) u
      · change h < a 0
        rw [w.first];exact f.1
      exact w.up i (by omega)
    · rintro (_|i) u
      · change ¬ R h (a 0)
        rw [w.first];exact f.2
      exact w.need i (by omega)
    · rintro (_|i) u
      · change ∀ j, h < j → j < a 0 → R h j
        rw [w.first]
        intro i r s
        by_contra m
        exact (Nat.find_min b s) ⟨r,m⟩
      exact w.skip i (by omega)

theorem walk_mono (w : Walk n R a h k) {i j : ℕ} (b : i ≤ j) (e : j ≤ k) :
    a i ≤ a j := by
  induction j, b using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (w.up j e).le

theorem walk_next (w : Walk n R a h k) (i : Fin k) :
    0 < a (i.val+1) ∧ a (i.val+1) ≤ n := by
  have d := walk_mono w i.isLt le_rfl
  rw [w.done] at d
  exact ⟨Nat.zero_lt_of_lt (w.up _ i.isLt),d⟩

def cutAt (w : Walk n R a h k) (i : Fin k) : Fin n :=
  posIndex (a (i.val+1)) (walk_next w i).1 (walk_next w i).2

theorem cut_rank (w : Walk n R a h k) (i : Fin k) :
    rank (cutAt w i) = a (i.val+1) := pos_rank _ _

theorem walk_bracket (w : Walk n R a h k) {x : ℕ} (u : h < x) (d : x ≤ n) :
    ∃ i, i < k ∧ a i < x ∧ x ≤ a (i+1) := by
  have e : ∃ j, x ≤ a j := ⟨k,by rw [w.done];exact d⟩
  have s := Nat.find_spec e
  have m := Nat.find_min' e (show x ≤ a k by rw [w.done];exact d)
  have f : ∀ t, t < Nat.find e → ¬ x ≤ a t := fun _ z => Nat.find_min e z
  cases r : Nat.find e with
  | zero =>
    rw [r,w.first] at s
    omega
  | succ j =>
    rw [r] at m s f
    exact ⟨j,m,lt_of_not_ge (f j (by omega)),s⟩

end Carry

#print axioms Carry.walk_exists
#print axioms Carry.walk_mono
#print axioms Carry.walk_next
#print axioms Carry.cut_rank
#print axioms Carry.walk_bracket

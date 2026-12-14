import Std
namespace TropicalPort

def push (s : Nat → Nat) (c : Nat → Nat → Nat) (i j : Nat) := s i + c i j

theorem join_distributes (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

theorem safe_join (a b B : Nat) : max a b ≤ B ↔ a ≤ B ∧ b ≤ B := by omega

theorem operational_isolator (a b B : Nat) (h : a < b) (hb : b ≤ B) :
    B-a ≤ B ∧ a+(B-a) ≤ B ∧ B < b+(B-a) := by omega

theorem attained_edge (a b k : Nat) (h : a ≤ b) : a+k ≤ b+k :=
  Nat.add_le_add_right h k

def add (a b : Option Nat) : Option Nat := do
  let x ← a
  let y ← b
  return x+y

theorem zero_support_left (k : Option Nat) : add none k = none := by rfl

theorem zero_support_right (k : Option Nat) : add k none = none := by cases k <;> rfl

def spend (v₀ v₁ c₀ c₁ : Nat) := max (v₀+c₀) (v₁+c₁)

theorem matched_probe : spend 1 0 0 1 ≤ 1 ∧ ¬ spend 0 1 0 1 ≤ 1 := by decide

theorem same_marginals_distinct_continuations :
    max 1 0 = max 0 1 ∧ (1+0 : Nat) = 0+1 ∧
    spend 1 0 0 1 ≠ spend 0 1 0 1 := by decide

theorem no_shared_probe (action : Bool) :
    ¬ (spend 1 0 (if action then 1 else 0) (if action then 0 else 1) ≤ 1 ∧
       spend 0 1 (if action then 1 else 0) (if action then 0 else 1) ≤ 1) := by
  cases action <;> decide
end TropicalPort

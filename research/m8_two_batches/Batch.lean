import Std
namespace M8Batch

def tail : Nat → Nat
  | 0 => 0
  | s+1 => tail s + s+2

theorem tail_step (s : Nat) : tail (s+1)=tail s+s+2 := rfl

theorem tail_grows {u s : Nat} (h : s≤u) : tail s+(u-s)≤tail u := by
  induction u with
  | zero =>
    have he : s=0 := by omega
    subst s
    decide
  | succ u ih =>
    by_cases he : s=u+1
    · rw [he]
      omega
    · have h' : s≤u := by omega
      have lo := ih h'
      have hs := tail_step u
      omega

theorem tail_monotone {u s : Nat} (h : s≤u) : tail s≤tail u := by
  have h' := tail_grows h
  omega

def price (n s : Nat) : Nat := n-s+max n (tail s)

theorem cost_at {n s : Nat} (hs : s≤n) (hn : tail s≤n) :
    price n s = 2*n-s := by
  simp [price,Nat.max_eq_left hn]
  omega

theorem staircase_lower {n s s0 : Nat} (hs : s≤n) (hs0 : s0≤n)
    (hcut : n < tail (s0+1)) :
    2*n-s0 ≤ price n s := by
  unfold price
  by_cases h : s≤s0
  · have hn : n≤max n (tail s) := Nat.le_max_left _ _
    omega
  · have ht : tail (s0+1)+(s-(s0+1)) ≤ tail s := tail_grows (by omega)
    have ht' : tail s≤max n (tail s) := Nat.le_max_right _ _
    omega

theorem staircase_exact {n s0 : Nat} (hs0 : s0<n)
    (low : tail s0≤n) (high : n<tail (s0+1)) :
    price n s0=2*n-s0 ∧ ∀ s, s<n → price n s0≤price n s := by
  have he := cost_at (Nat.le_of_lt hs0) low
  refine ⟨he,?_⟩
  intro s hs
  rw [he]
  exact staircase_lower (Nat.le_of_lt hs) (Nat.le_of_lt hs0) high

theorem tail_twice {n : Nat} (hn : 1≤n) : 2*n≤tail n := by
  cases n with
  | zero => omega
  | succ k =>
    have hl : tail 1+(k+1-1)≤tail (k+1) := tail_grows (by omega)
    cases k with
    | zero => decide
    | succ k =>
      have hh := tail_step (k+1)
      have hl' : tail 1+(k+1-1)≤tail (k+1) := tail_grows (by omega)
      change 2+(k+1-1)≤tail (k+1) at hl'
      omega

theorem save_dominates {b z l r z' l' : Nat}
    (hr : r≤b) (hz : z'≤z+r) (hl : l'≤l+r) :
    b-r+max z' l' ≤ b+max z l := by
  have hh : max z' l' ≤ max z l+r := by
    exact Nat.max_le.mpr ⟨Nat.le_trans hz (by have := Nat.le_max_left z l; omega),
      Nat.le_trans hl (by have := Nat.le_max_right z l; omega)⟩
  omega

theorem removing_partial_leaves {b z l r : Nat} (hr : r≤b) :
    b-r+max (z+r) l ≤ b+max z l :=
  save_dominates hr (Nat.le_refl _) (by omega)

theorem removing_leaves_at_chosen_center {b z l r l' : Nat}
    (hr : r≤b) (hl : l'≤l+r) :
    b-r+max z l' ≤ b+max z l :=
  save_dominates hr (by omega) hl

theorem swap_wholly_selected_star {b z l n : Nat}
    (hn : 1≤n) (hl : 1≤l) (hb : n-1≤b) :
    b-(n-1)+max z (max l n) ≤ b+max z l := by
  have hn' : max l n≤l+(n-1) := Nat.max_le.mpr ⟨by omega,by omega⟩
  exact save_dominates hb (by omega) hn'

theorem example_n7 : price 7 2 = 12 ∧ (∀ s, s<7 → 12≤price 7 s) := by
  have h := staircase_exact (n:=7) (s0:=2) (by decide) (by decide) (by decide)
  exact h

#print axioms tail_step
#print axioms tail_grows
#print axioms tail_monotone
#print axioms cost_at
#print axioms staircase_lower
#print axioms staircase_exact
#print axioms tail_twice
#print axioms save_dominates
#print axioms removing_partial_leaves
#print axioms removing_leaves_at_chosen_center
#print axioms swap_wholly_selected_star
#print axioms example_n7
end M8Batch

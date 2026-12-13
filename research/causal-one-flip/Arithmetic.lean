import Aliases
namespace FlipBudget

/-- Standalone finite sums, no dependency beyond Lean's Init. -/
def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

variable {n i : Nat} {f g : Nat → Nat} {P : Nat → Prop}

theorem le_sum (h : ∀ i, i<n → f i≤g i) : total n f≤total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i e => h i (by omega))) (h n (by omega))

theorem eq_sum (h : ∀ i, i<n → f i=g i) : total n f=total n g :=
  Nat.le_antisymm (le_sum (fun i e => Nat.le_of_eq (h i e)))
    (le_sum (fun i e => Nat.le_of_eq (h i e).symm))

theorem sum_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem sum_const (n k : Nat) : total n (fun _ => k)=n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

theorem sum_scale (n k : Nat) (f : Nat → Nat) : total n (fun i => k*f i)=k*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.mul_add]

theorem sum_right (n k : Nat) (f : Nat → Nat) : total n (fun i => f i*k)=total n f*k := by
  simp only [Nat.mul_comm _ k,sum_scale]

theorem sum_swap (n m : Nat) (F : Nat → Nat → Nat) :
    total n (fun i => total m (F i)) = total m (fun j => total n (fun i => F i j)) := by
  induction n with
  | zero => simp [total,sum_const]
  | succ n ih =>
    rw [total,ih]
    simp only [total,sum_add]

theorem hit_le_one (p : Prop) : hit p ≤ 1 := by
  unfold hit
  split <;> omega

theorem zero_hits (empty : ∀ i, i<n → ¬P i) : total n (fun i => hit (P i))=0 := by
  have h : total n (fun i => hit (P i))=total n (fun _ => 0) := by
    apply eq_sum
    intro i e
    unfold hit
    rw [ite_eq_right (empty i e)]
  rw [h,sum_const,Nat.mul_zero]

theorem one_hit (single : ∀ i j, i<n → j<n → P i → P j → i=j) :
    total n (fun i => hit (P i)) ≤ 1 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    by_cases last : P n
    · have empty (i : Nat) (e : i<n) (p : P i) : False := by
        have := single i n (by omega) (by omega) p last; omega
      rw [zero_hits empty,hits last]; omega
    · have a : hit (P n)=0 := by unfold hit; rw [ite_eq_right last]
      rw [a,Nat.add_zero]
      exact ih (fun i j x y => single i j (by omega) (by omega))

theorem exact_hit (single : ∀ i j, i<n → j<n → P i → P j → i=j) :
    total n (fun i => hit (P i)) = hit (∃ i, i<n ∧ P i) := by
  by_cases ex : ∃ i, i<n ∧ P i
  · have m := one_hit single
    rw [hits ex]
    obtain ⟨i,e,p⟩ := ex
    have low (v : Nat) (e : i<v) : 1≤total v (fun j => hit (P j)) := by
      induction v with
      | zero => omega
      | succ v ih =>
        rw [total]
        by_cases t : i=v
        · subst v; rw [hits p]; omega
        · have := ih (by omega); omega
    exact Nat.le_antisymm m (low n e)
  · rw [zero_hits (P:=P) (n:=n) (fun i e p => ex ⟨i,e,p⟩)]
    unfold hit
    rw [ite_eq_right ex]

theorem two_hits
    (triple : ∀ i j k, i<n → j<n → k<n → P i → P j → P k → i=j ∨ i=k ∨ j=k) :
    total n (fun i => hit (P i))≤2 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    by_cases last : P n
    · have small : total n (fun i => hit (P i))≤1 := by
        apply one_hit
        intro i j x y a b
        have := triple i j n (by omega) (by omega) (by omega) a b last
        omega
      rw [hits last]
      omega
    · have a : hit (P n)=0 := by unfold hit; rw [ite_eq_right last]
      rw [a,Nat.add_zero]
      exact ih (fun i j k x y z => triple i j k (by omega) (by omega) (by omega))

theorem square_sum (n : Nat) (f : Nat → Nat) :
    total n f * total n f = total n (fun i => total n (fun j => f i*f j)) := by
  simp only [sum_scale,sum_right]

theorem two_ab (a b : Nat) : a*b+a*b≤a*a+b*b := by
  by_cases h : a≤b
  · have t := Nat.mul_le_mul_right (b-a) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at t
    have x := Nat.mul_le_mul_left a h
    have y := Nat.mul_le_mul_right b h
    omega
  · have t := Nat.mul_le_mul_right (a-b) (Nat.le_of_not_le h)
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at t
    have x := Nat.mul_le_mul_left a (Nat.le_of_not_le h)
    have y := Nat.mul_le_mul_right b (Nat.le_of_not_le h)
    omega

theorem cauchy (n : Nat) (f : Nat → Nat) :
    total n f * total n f ≤ n*total n (fun i => f i*f i) := by
  have t : total n (fun i => total n (fun j => f i*f j+f i*f j)) ≤
      total n (fun i => total n (fun j => f i*f i+f j*f j)) :=
    le_sum (fun i _ => le_sum (fun j _ => two_ab (f i) (f j)))
  rw [square_sum]
  simp only [sum_scale]
  simp only [sum_add,sum_const,sum_scale] at t
  omega

end FlipBudget

#print axioms FlipBudget.le_sum
#print axioms FlipBudget.eq_sum
#print axioms FlipBudget.sum_add
#print axioms FlipBudget.sum_const
#print axioms FlipBudget.sum_scale
#print axioms FlipBudget.sum_right
#print axioms FlipBudget.sum_swap
#print axioms FlipBudget.hit_le_one
#print axioms FlipBudget.zero_hits
#print axioms FlipBudget.one_hit
#print axioms FlipBudget.exact_hit
#print axioms FlipBudget.two_hits
#print axioms FlipBudget.square_sum
#print axioms FlipBudget.two_ab
#print axioms FlipBudget.cauchy

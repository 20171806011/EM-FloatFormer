import Register
namespace Rolling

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

noncomputable def hit (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

theorem hits {p : Prop} (a : p) : hit p=1 := by
  unfold hit
  exact ite_eq_left a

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

end Rolling

#print axioms Rolling.le_sum
#print axioms Rolling.eq_sum
#print axioms Rolling.sum_add
#print axioms Rolling.sum_const
#print axioms Rolling.sum_scale
#print axioms Rolling.sum_right
#print axioms Rolling.sum_swap
#print axioms Rolling.hits
#print axioms Rolling.hit_le_one
#print axioms Rolling.zero_hits
#print axioms Rolling.one_hit

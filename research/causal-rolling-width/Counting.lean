import Bank
namespace Rolling

variable {b n m : Nat} {P : Nat → Prop}

theorem exact_hit (single : ∀ i j, i<n → j<n → P i → P j → i=j) :
    total n (fun i => hit (P i)) = hit (∃ i, i<n ∧ P i) := by
  by_cases ex : ∃ i, i<n ∧ P i
  · have q := one_hit single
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
    exact Nat.le_antisymm q (low n e)
  · rw [zero_hits (P:=P) (n:=n) (fun i e p => ex ⟨i,e,p⟩)]
    unfold hit
    rw [ite_eq_right ex]

theorem mark_sum {f : Nat → Nat} (h : Marks m n f) :
    total m (fun j => hit (∃ i, i<n ∧ f i=j))=n := by
  have at_j (j : Nat) :
      total n (fun i => hit (f i=j))=hit (∃ i, i<n ∧ f i=j) := by
    apply exact_hit
    intro i k hi hk ei ek
    by_cases c : i=k
    · exact c
    · rcases Nat.lt_or_gt_of_ne c with a|a
      · exact False.elim (h.2 i k a hk (ei.trans ek.symm))
      · exact False.elim (h.2 k i a hi (ek.trans ei.symm))
  have at_i (i : Nat) (hi : i<n) : total m (fun j => hit (f i=j))=1 := by
    rw [exact_hit (fun _ _ _ _ e t => e.symm.trans t)]
    exact hits ⟨_,h.1 i hi,rfl⟩
  calc
    _ = total m (fun j => total n (fun i => hit (f i=j))) := eq_sum (fun j _ => (at_j j).symm)
    _ = total n (fun i => total m (fun j => hit (f i=j))) := sum_swap _ _ _
    _ = total n (fun _ => 1) := eq_sum at_i
    _ = _ := Eq.trans (sum_const n 1) (Nat.mul_one _)

/-- Sum over the first n binary choices starting at p, counting paths.
We need only its translation invariance, not any external cardinality API. -/
def cube (p : Reg b) : Nat → (Reg b → Nat) → Nat
  | 0,f => f p
  | n+1,f => cube p n f + cube (flip p (n+1)) n f

theorem cube_le (p : Reg b) (n : Nat) {f g : Reg b → Nat} (h : ∀ q, f q≤g q) :
    cube p n f≤cube p n g := by
  induction n generalizing p with
  | zero => exact h p
  | succ _ ih => exact Nat.add_le_add (ih _) (ih _)

theorem cube_const (p : Reg b) (n : Nat) : cube p n (fun _ => 1)=2^n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [cube,ih,ih,Nat.pow_succ,Nat.mul_two]

theorem cube_floor (p : Reg b) (n : Nat) (f : Reg b → Nat) : f p≤cube p n f := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [cube]; omega

theorem cube_add (p : Reg b) (n : Nat) (f g : Reg b → Nat) :
    cube p n (fun i => f i+g i)=cube p n f+cube p n g := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [cube,ih]; omega

theorem cube_scale (p : Reg b) (n k : Nat) (f : Reg b → Nat) :
    cube p n (fun i => k*f i)=k*cube p n f := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [cube,ih,Nat.mul_add]

theorem cube_total (p : Reg b) (n m : Nat) (A : Reg b → Nat → Nat) :
    cube p n (fun q => total m (A q)) = total m (fun i => cube p n (fun q => A q i)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [cube,ih,ih]
    simp only [cube,sum_add]

theorem cube_transport (p : Reg b) (n i : Nat) (f : Reg b → Nat) :
    cube p n (fun q => f (flip q i))=cube (flip p i) n f := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [cube,ih]
    rw [commute p (n+1) i]

theorem cube_invariant (p : Reg b) (n i : Nat) (h : i≤n) (f : Reg b → Nat) :
    cube (flip p i) n f=cube p n f := by
  induction n generalizing p with
  | zero => rw [show i=0 by omega,zero_move]
  | succ n ih =>
    by_cases x : i=n+1
    · subst i
      simp only [cube,twice]
      omega
    · simp only [cube]
      rw [commute p i (n+1),ih _ (by omega),ih _ (by omega)]

theorem cube_reverse (p : Reg b) (A : Reg b → Nat → Nat) :
    cube p b (fun q => total (b+1) (fun i => A (flip q i) i)) =
    cube p b (fun q => total (b+1) (A q)) := by
  rw [cube_total,cube_total]
  apply eq_sum
  intro i e
  exact (cube_transport p b i (fun x => A x i)).trans (cube_invariant p b i (by omega) _)

end Rolling

#print axioms Rolling.exact_hit
#print axioms Rolling.mark_sum
#print axioms Rolling.cube_le
#print axioms Rolling.cube_const
#print axioms Rolling.cube_floor
#print axioms Rolling.cube_add
#print axioms Rolling.cube_scale
#print axioms Rolling.cube_total
#print axioms Rolling.cube_transport
#print axioms Rolling.cube_invariant
#print axioms Rolling.cube_reverse

import Lean

namespace StochasticCells

theorem bounded_sum (xs : List Nat) (b : Nat)
    (h : ∀ x ∈ xs, x ≤ b) : xs.sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ z ∈ xs, z ≤ b := by
      intro z hz
      exact h z (List.mem_cons_of_mem x hz)
    have hs := ih ht
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem replicate_sum (k b : Nat) : (List.replicate k b).sum = k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]
    omega

/-- Uniform positive row and k retained negative rows, with denominator d.
    xs are decoder-one numerators on retained symbols. -/
def Feasible (n k d b : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = k ∧ (∀ x ∈ xs, x ≤ b) ∧
    xs.sum + (n-k)*d + n*b ≥ n*d

theorem feasible_iff (n k d b : Nat) (hk : k ≤ n) :
    Feasible n k d b ↔ k*d ≤ (n+k)*b := by
  have hsplit : (n-k)*d + k*d = n*d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hk]
  rw [Nat.add_mul]
  constructor
  · rintro ⟨xs, hlen, hb, hs⟩
    have hsum := bounded_sum xs b hb
    rw [hlen] at hsum
    omega
  · intro hc
    refine ⟨List.replicate k b, by simp, ?_, ?_⟩
    · intro x hx
      exact Nat.le_of_eq (List.eq_of_mem_replicate hx)
    · rw [replicate_sum]
      omega

theorem exact_rational_threshold (n k : Nat) (hk : k ≤ n) :
    Feasible n k (n+k) k := by
  rw [feasible_iff n k (n+k) k hk]
  rw [Nat.mul_comm k (n+k)]
  exact Nat.le_refl _

theorem fixed_third (n k : Nat) (hk : k ≤ n) :
    Feasible n k 3 1 ↔ 2*k ≤ n := by
  rw [feasible_iff n k 3 1 hk]
  simp only [Nat.mul_one]
  omega

theorem full_cell_fails_at_third (n : Nat) (hn : 0 < n) :
    ¬ Feasible n n 3 1 := by
  rw [fixed_third n n (Nat.le_refl n)]
  omega

theorem arbitrary_locality_misses (s : Nat) (hs : 0 < s) :
    (∀ k ≤ s, Feasible (2*s) k 3 1) ∧
    ¬ Feasible (2*s) (2*s) 3 1 := by
  constructor
  · intro k hk
    rw [fixed_third _ _ (by omega)]
    omega
  · exact full_cell_fails_at_third _ (by omega)

theorem full_is_only_obstruction_at (n k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    Feasible n k (2*n-1) (n-1) ↔ k < n := by
  rw [feasible_iff _ _ _ _ hk]
  have hn' : 2*n-1 = (n-1)+n := by omega
  have hx : n = (n-1)+1 := by omega
  have hA : k * n = k * (n-1) + k := by
    conv => lhs; rw [hx]
    rw [Nat.mul_add, Nat.mul_one]
  rw [hn', Nat.mul_add, Nat.add_mul]
  constructor
  · intro h
    by_cases hlt : k < n
    · exact hlt
    · have heq : k = n := by omega
      subst k
      rw [hA] at h
      omega
  · intro h
    have hb : k ≤ n-1 := by omega
    have hB : k*n ≤ (n-1)*n := Nat.mul_le_mul_right n hb
    rw [Nat.mul_comm (n-1) n] at hB
    omega

#print axioms bounded_sum
#print axioms replicate_sum
#print axioms feasible_iff
#print axioms exact_rational_threshold
#print axioms fixed_third
#print axioms full_cell_fails_at_third
#print axioms arbitrary_locality_misses
#print axioms full_is_only_obstruction_at
end StochasticCells

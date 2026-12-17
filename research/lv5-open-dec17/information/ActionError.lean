import Std
namespace ActionError

def zprod : List Int → Int
  | [] => 1
  | x :: xs => x * zprod xs

/-- Local absolute bound for an even-moment expansion term. -/
theorem product_natAbs_bound
    (xs : List Int) (h : ∀ a ∈ xs, a.natAbs ≤ 1) :
    (zprod xs).natAbs ≤ 1 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
     have h1 := h x (by simp)
     have h2 : ∀ a ∈ xs, Int.natAbs a ≤ 1 := by
       intro a ha
       exact h a (List.mem_cons_of_mem x ha)
     simpa [zprod, Int.natAbs_mul] using Nat.mul_le_mul h1 (ih h2)

/-- The parity filter's surviving coefficient is maximal for all-plus input. -/
theorem filtered_product_upper
    (xs : List Int) (h : ∀ a ∈ xs, a.natAbs ≤ 1) (survives : Bool) :
    (if survives then (zprod xs) else 0) ≤ (if survives then (1 : Int) else 0) := by
  cases survives with
  | false => simp
  | true =>
     simp only [if_true, Bool.true_eq]
     have hz := product_natAbs_bound xs h
     exact Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr hz)

/-- Conditional on one fair input bit, the two output parities are opposite. -/
theorem fair_flip_averages
    (known : Bool) :
    (if xor known false then (1 : Nat) else 0) +
    (if xor known true then (1 : Nat) else 0) = 1 := by
  cases known <;> decide

/-- The charge for the shared-across-blocks m-bit private seed is not zero. -/
theorem paid_seed_charge
    (m n k : Nat) (h1 : 1 ≤ k) (h2 : k*m ≤ n) :
    m + (n-k*m) = n-(k-1)*m := by
  have hk : k*m = (k-1)*m + m := by
    have hkm : k-1+1 = k := by omega
    calc
      k*m = (k-1+1)*m := congrArg (fun j => j*m) hkm.symm
      _ = (k-1)*m + m := by simp [Nat.add_mul]
  omega

#print axioms ActionError.product_natAbs_bound
#print axioms ActionError.filtered_product_upper
#print axioms ActionError.fair_flip_averages
#print axioms ActionError.paid_seed_charge
end ActionError


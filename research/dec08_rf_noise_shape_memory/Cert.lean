import Lean
namespace ShapeCert

-- Cleared nonnegative integer arithmetic for a set of frequency bins.
theorem sum_multiplicative (xs : List (Nat × Nat)) (a b : Nat)
    (h : ∀ p ∈ xs, b*p.1 ≤ a*p.2) :
    b*(xs.map Prod.fst).sum ≤ a*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    have hd := h p (by simp)
    have ht := ih (by intro z hz; exact h z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

-- Apply to the subset maximizing the first top-k sum, using a common
-- scaling factor for every element. Reverse the roles for the other side.
theorem transfer_optimum (bs : Nat) (xs : List (Nat × Nat)) (a b : Nat)
    (h : ∀ p ∈ xs, b*p.1 ≤ a*p.2) (hb : (xs.map Prod.snd).sum ≤ bs) :
    b*(xs.map Prod.fst).sum ≤ a*bs := by
  exact Nat.le_trans (sum_multiplicative xs a b h) (Nat.mul_le_mul_left a hb)

-- A common additive decibel offset cancels in a twice-contrast.
theorem common_offset (t j k c : Int) :
    2*(t+c)-(j+c)-(k+c) = 2*t-j-k := by omega

-- Bounds on all three window maxima imply the twice-contrast certificate.
theorem contrast_error (t j k T J K r : Int)
    (h1 : -r ≤ t-T ∧ t-T ≤ r) (h2 : -r ≤ j-J ∧ j-J ≤ r)
    (h3 : -r ≤ k-K ∧ k-K ≤ r) :
    -4*r ≤ (2*t-j-k)-(2*T-J-K) ∧ (2*t-j-k)-(2*T-J-K) ≤ 4*r := by omega

theorem comparison_error (p q P Q r s : Int)
    (hp : -4*r ≤ p-P ∧ p-P ≤ 4*r)
    (hq : -4*s ≤ q-Q ∧ q-Q ≤ 4*s) :
    -4*(r+s) ≤ (p-q)-(P-Q) ∧ (p-q)-(P-Q) ≤ 4*(r+s) := by omega

theorem certify_sign (x y r : Int) (d : -r ≤ x-y ∧ x-y ≤ r) :
    (r < x → 0 < y) ∧ (x < -r → y < 0) := by omega

#print axioms sum_multiplicative
#print axioms transfer_optimum
#print axioms common_offset
#print axioms contrast_error
#print axioms comparison_error
#print axioms certify_sign
end ShapeCert

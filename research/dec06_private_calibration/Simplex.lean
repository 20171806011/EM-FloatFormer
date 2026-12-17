import Std

namespace Simplex

theorem sum_bound (a b w : Nat) (ws : List Nat)
    (h : ∀ u ∈ ws, a*w ≤ (a+b)*u) :
    ws.length*(a*w) ≤ (a+b)*ws.sum := by
  induction ws with
  | nil => simp
  | cons u us ih =>
    have hu := h u (by simp)
    have hs := ih (fun v hv => h v (by simp [hv]))
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul]
    simp only [Nat.add_mul] at hu hs
    omega

theorem barycentric_bound (a b w n : Nat) (ws : List Nat)
    (hw : 0 < w) (length : ws.length = n+1) (tot : ws.sum = w)
    (h : ∀ u ∈ ws, a*w ≤ (a+b)*u) : n*a ≤ b := by
  have hh := sum_bound a b w ws h
  rw [length, tot, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.add_mul] at hh
  by_cases hle : n*a ≤ b
  · exact hle
  have hc : b < n*a := by omega
  have hlt := Nat.mul_lt_mul_of_pos_right hc hw
  omega

-- For d0 = -1 and dj = ej, weights share denominator (2n-1)(n+1).
theorem simplex_weight (n u : Int) (h : 1 ≤ n) (hnu : u ≤ n) :
    0 ≤ (2*n-1) - (2*u-n) ∧
    (u < n → 0 ≤ (2*n-1) - (2*u-n) - (n+1)) := by omega

theorem signed_coordinate (w n s : Int) :
    w + (n+1)*s - w = (n+1)*s := by omega

def v (j : Fin 4) (i : Fin 3) : Int :=
  if j = 0 then 1 else if j.val = i.val+1 then 1 else -1
def sgn (b : Bool) : Int := if b then 1 else -1
def w3 (j : Fin 4) (a b c : Bool) : Int :=
  3 + v j 0 * sgn a + v j 1 * sgn b + v j 2 * sgn c

theorem tetra_weights : ∀ a b c, 0 ≤ w3 0 a b c ∧ 0 ≤ w3 1 a b c ∧
    0 ≤ w3 2 a b c ∧ 0 ≤ w3 3 a b c ∧
    w3 0 a b c + w3 1 a b c + w3 2 a b c + w3 3 a b c = 12 := by decide

theorem tetra_coordinates : ∀ a b c, ∀ i : Fin 3,
    w3 0 a b c * v 0 i + w3 1 a b c * v 1 i +
    w3 2 a b c * v 2 i + w3 3 a b c * v 3 i =
      4 * (if i = 0 then sgn a else if i = 1 then sgn b else sgn c) := by decide

#print axioms sum_bound
#print axioms barycentric_bound
#print axioms simplex_weight
#print axioms signed_coordinate
#print axioms tetra_weights
#print axioms tetra_coordinates
end Simplex

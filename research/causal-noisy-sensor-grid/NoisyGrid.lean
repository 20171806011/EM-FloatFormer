import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NoisyGrid

theorem gap_sum (u : ℕ → ℕ) (d k : ℕ)
    (h : ∀ i < k, u i + d ≤ u (i+1)) :
    ∀ i j, i + j ≤ k → u i + j*d ≤ u (i+j) := by
  intro i j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hbound
    have a := ih (by omega)
    have b := h (i+j) (by omega)
    rw [Nat.succ_mul]
    have eq : i + (j+1) = (i+j)+1 := by omega
    rw [eq]
    omega

theorem size_bound (u : ℕ → ℕ) (d k r : ℕ) (hr : r < d)
    (h : ∀ i < k+1, u i + d ≤ u (i+1))
    (last : u (k+1) < k*d+r) : False := by
  have t := gap_sum u d (k+1) h 0 (k+1) (by omega)
  rw [Nat.zero_add, Nat.add_mul, Nat.one_mul] at t
  omega

theorem full_cell_stripe (u : ℕ → ℕ) (d k r : ℕ)
    (h : ∀ i < k, u i + d ≤ u (i+1)) (last : u k < k*d+r) :
    ∀ j ≤ k, j*d ≤ u j ∧ u j < j*d+r := by
  intro j hj
  have l := gap_sum u d k h 0 j (by omega)
  have q := gap_sum u d k h j (k-j) (by omega)
  have eq : j+(k-j)=k := by omega
  have prod : k*d = j*d + (k-j)*d := by
    conv_lhs => rw [← eq]
    rw [Nat.add_mul]
  rw [Nat.zero_add] at l
  rw [eq] at q
  rw [prod] at last
  omega

theorem stripe_residue {x j d r : ℕ} (hr : r ≤ d) (h₁ : j*d ≤ x) (h₂ : x < j*d+r) :
    ∃ a < r, x = j*d+a ∧ x % d = a := by
  refine ⟨x-j*d, by omega, by omega, ?_⟩
  have hh : x = j*d+(x-j*d) := by omega
  conv_lhs => rw [hh]
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

def cost (k g b : ℕ) : ℕ := k*g+(k+1)*b

theorem small_fiber_cost {g b k : ℕ} (h : g+b ≤ k) :
    cost k g b ≤ k*(k+1) := by
  unfold cost
  have a := Nat.mul_le_mul_left (k+1) h
  nlinarith

theorem every_fiber_cost {g b k : ℕ} (small_or_pure : g+b ≤ k ∨ (g ≤ k+1 ∧ b = 0)) :
    cost k g b ≤ k*(k+1) := by
  rcases small_or_pure with h | ⟨h, rfl⟩
  · exact small_fiber_cost h
  · simpa [cost] using Nat.mul_le_mul_left k h

theorem cover_dual (k : ℕ) (cells : List (ℕ × ℕ))
    (admitted : ∀ p ∈ cells, p.1+p.2 ≤ k ∨ (p.1 ≤ k+1 ∧ p.2 = 0)) :
    cost k (cells.map Prod.fst).sum (cells.map Prod.snd).sum ≤ cells.length*(k*(k+1)) := by
  induction cells with
  | nil => simp [cost]
  | cons p ps ih =>
    have a := every_fiber_cost (admitted p (by simp))
    have b := ih (by intro z hz; exact admitted z (by simp [hz]))
    change cost k (p.1 + (ps.map Prod.fst).sum) (p.2 + (ps.map Prod.snd).sum)
      ≤ (ps.length+1)*(k*(k+1))
    unfold cost at *
    nlinarith

def n (k r s : ℕ) : ℕ := (k+1)*r+k*s
def classes (k r s : ℕ) : ℕ := n k r s*r + (k*s)*r + (k*s)*s

theorem exact_partition_mass (k r s : ℕ) :
    cost k (((k+1)*r) * (n k r s + k*s)) ((k*s)*(k*s))
      = classes k r s * (k*(k+1)) := by
  unfold cost classes n
  ring

theorem saving (k r s : ℕ) :
    classes k r s + r*s = n k r s*(r+s) := by
  unfold classes n
  ring

theorem width_lower (k r s w : ℕ) (hk : 0 < k)
    (h : cost k (((k+1)*r) * (n k r s + k*s)) ((k*s)*(k*s)) ≤ w * (k*(k+1))) :
    classes k r s ≤ w := by
  rw [exact_partition_mass] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

example : n 1 5 1 = 11 ∧ classes 1 5 1 = 61 ∧ n 1 4 2 = 10 ∧ classes 1 4 2 = 52 := by decide

#print axioms gap_sum
#print axioms size_bound
#print axioms full_cell_stripe
#print axioms stripe_residue
#print axioms small_fiber_cost
#print axioms every_fiber_cost
#print axioms cover_dual
#print axioms exact_partition_mass
#print axioms saving
#print axioms width_lower

end NoisyGrid

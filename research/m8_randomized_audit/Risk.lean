import Std
namespace M8Random

-- A deterministic decision tree: each read has at most n possible branches.
inductive Bounded : Nat → Nat → Nat → Prop
  | leaf (n d : Nat) : Bounded n d 1
  | node {n d leaves : Nat}
      (children : List Nat) (arity : children.length ≤ n)
      (child : ∀ c, c∈children → Bounded n d c)
      (total : leaves = children.sum) : Bounded n (d+1) leaves

theorem sum_le_mul (xs : List Nat) (b : Nat) (hb : ∀ x, x∈xs → x≤b) :
    xs.sum≤xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hb x (by simp)
    have hxs := ih (by intro y hy; exact hb y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem bag_bound (n d leaves : Nat) (positive : 1≤n)
    (tree : Bounded n d leaves) : leaves≤n^d := by
  induction tree with
  | leaf d =>
    have h : 0 < n^d := Nat.pow_pos (by omega)
    omega
  | @node d leaves children arity _ total ih =>
    rw [total, Nat.pow_succ]
    have h := sum_le_mul children (n^d) ih
    have h' := Nat.mul_le_mul_right (n^d) arity
    rw [Nat.mul_comm n (n^d)] at h'
    exact Nat.le_trans h h'

-- Minimax AND upper bound: after d distinct uniform queries,
-- the only hard negative inputs have one zero, which is missed
-- with probability (k-d)/k; on the all-ones reply answer yes
-- with probability k/(2k-d). Both errors have the same numerator.
theorem and_upper_match {k d : Nat} (h : d≤k) :
    (2*k-d)-k = k-d ∧ (k-d)*k = k*((2*k-d)-k) := by
  have he : (2*k-d)-k = k-d := by omega
  exact ⟨he, by rw [he,Nat.mul_comm]⟩

-- For a fixed seed, either the all-ones input is answered wrongly
-- or every missed single-zero input is answered wrongly. The prior
-- gives the all-ones input weight k-d and each single zero weight 1.
theorem and_weighted_lower {k d missed : Nat} {answersYes : Bool}
    (hm : k-d≤missed) :
    k-d ≤ (if answersYes then missed else k-d) := by
  cases answersYes <;> simp [hm]

theorem and_third_threshold {k d : Nat} (h : d≤k) :
    3*(k-d)≤2*k-d ↔ k≤2*d := by omega

theorem missing_digit_half {n d k : Nat} (hn : 2≤n) (hd : d<k) :
    2*n^d≤n^k := by
  have h1 : 2*n^d≤n*n^d := Nat.mul_le_mul_right _ hn
  have h2 : n*n^d=n^(d+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms sum_le_mul
#print axioms bag_bound
#print axioms and_upper_match
#print axioms and_weighted_lower
#print axioms and_third_threshold
#print axioms missing_digit_half
end M8Random

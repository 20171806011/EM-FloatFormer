import Std

namespace OnlineLong

def dist : List Bool → List Bool → Nat
  | [], ys => ys.length
  | xs, [] => xs.length
  | x::xs, y::ys => (if x = y then 0 else 1) + dist xs ys

theorem dist_self_zero (x : List Bool) : dist x x = 0 := by
  induction x with
  | nil => rfl
  | cons h t ih => simp [dist, ih]

theorem dist_eq_zero_iff (x y : List Bool) : dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    induction x generalizing y with
    | nil => cases y <;> simp [dist] at h ⊢
    | cons a xs ih =>
      cases y with
      | nil => simp [dist] at h
      | cons b ys =>
        have hh : (if a = b then 0 else 1) + dist xs ys = 0 := h
        have hv : dist xs ys = 0 := by omega
        have heq : a = b := by
          by_cases hq : a = b
          · exact hq
          · simp [hq] at hh
        rw [heq, ih ys hv]
  · intro h
    subst y
    exact dist_self_zero x

theorem exact_prefix_injective
    (cache : P → List Bool → S)
    (position : S → List Bool → P) (long : S → List Bool → Nat)
    (okP : ∀ p x w, position (cache p x) w = p)
    (okL : ∀ p x w, long (cache p x) w = dist x w)
    (p q : P) (x y : List Bool) (collision : cache p x = cache q y) :
    p = q ∧ x = y := by
  constructor
  · rw [← okP p x x, ← okP q y x, collision]
  · have h : dist y x = 0 := by
      rw [← okL q y x, ← collision, okL p x x]
      exact dist_self_zero x
    exact ((dist_eq_zero_iff _ _).1 h).symm

theorem rectangular_diagonal_distinct
    (record : P → List Bool → List Bool → S)
    (position : S → List Bool → P) (answer : S → List Bool → Nat)
    (rect : ∀ p q x w u v, record p x u = record q w v → record p x v = record q w v)
    (okP : ∀ p x w, position (record p x w) w = p)
    (okL : ∀ p x w, answer (record p x w) w = dist x w)
    (p q : P) (x y : List Bool) (collision : record p x x = record q y y) :
    p = q ∧ x = y := by
  have cross := rect p q x y x y collision
  constructor
  · rw [← okP p x y, ← okP q y y, cross]
  · apply (dist_eq_zero_iff _ _).1
    rw [← okL p x y, cross, okL q y y]
    exact dist_self_zero y

theorem counter_fits_freed_slots (t : Nat) : t+1 ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ]
    omega

theorem simultaneous_count_by_prefix (n t : Nat) (le : t ≤ n) :
    2^(n-t)*(t+1) ≤ 2^n := by
  calc
    2^(n-t)*(t+1) ≤ 2^(n-t)*2^t := Nat.mul_le_mul_left _ (counter_fits_freed_slots _)
    _ = 2^((n-t)+t) := (Nat.pow_add _ _ _).symm
    _ = 2^n := by rw [Nat.sub_add_cancel le]

theorem interval_contains_at_most_width_plus_one (lo hi slots : Nat)
    (h : hi-lo ≤ slots) : hi-lo+1 ≤ slots+1 := by omega

theorem far_pair_blocks_shared_center (truth0 truth1 pred eps : Int)
    (hfar : truth1-truth0 > 2*eps) :
    ¬(-eps ≤ truth0-pred ∧ truth0-pred ≤ eps ∧
      -eps ≤ truth1-pred ∧ truth1-pred ≤ eps) := by omega

theorem replication_retains_at_least_half (n d used rem : Nat)
    (sum : n = used+rem) (remLt : rem < d) (usedGe : d ≤ used) :
    n ≤ 2*used := by omega

def tailRun (rem ys : List Bool) (acc : Nat) : Nat :=
  match rem, ys with
  | [], ys => acc+ys.length
  | rem, [] => acc+rem.length
  | x::xs, y::ys => tailRun xs ys (acc + if x=y then 0 else 1)

theorem run_counts_exactly (x y : List Bool) (acc : Nat) :
    tailRun x y acc = acc+dist x y := by
  induction x generalizing y acc with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      unfold tailRun dist
      rw [ih]
      omega

end OnlineLong

#print axioms OnlineLong.dist_self_zero
#print axioms OnlineLong.dist_eq_zero_iff
#print axioms OnlineLong.exact_prefix_injective
#print axioms OnlineLong.rectangular_diagonal_distinct
#print axioms OnlineLong.counter_fits_freed_slots
#print axioms OnlineLong.simultaneous_count_by_prefix
#print axioms OnlineLong.interval_contains_at_most_width_plus_one
#print axioms OnlineLong.far_pair_blocks_shared_center
#print axioms OnlineLong.replication_retains_at_least_half
#print axioms OnlineLong.run_counts_exactly

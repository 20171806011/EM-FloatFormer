import Std
namespace M8RankK

/- a = proxy successes, u = erased successes, v = added successes. -/
theorem before_failure_iff {a q u v : Nat} (hu : u ≤ a) :
    a - u + v < q ↔ a + v < q + u := by omega

theorem before_requires_full_budget
    {a q u v k : Nat} (ha : q + k ≤ a + 1) (hu : u ≤ a)
    (hk : u + v ≤ k) (h : a - u + v < q) :
    a + 1 = q + k ∧ u = k ∧ v = 0 := by omega

theorem at_failure_requires_full_budget
    {a q u v k : Nat} (ha : a + k ≤ q) (hu : u ≤ a)
    (hk : u + v ≤ k) (h : q ≤ a - u + v) :
    a + k = q ∧ v = k ∧ u = 0 := by omega

theorem full_erasure_suffices {a q k : Nat}
    (h : a + 1 = q + k) (hk : k ≤ a) :
    a - k < q := by omega

theorem full_addition_suffices {a q k : Nat}
    (h : a + k = q) : q ≤ a + k := by omega

theorem positive_critical_transcript
    {a q m k : Nat} (ha : m ≤ a) (hm : 0 < m) (h : a+1=q+m)
    (hk : m < k) :
    q ≤ a-(m-1) ∧ a-m<q ∧ q≤a-m+1 ∧ m+1≤k := by omega

theorem negative_critical_transcript
    {a q m k : Nat} (ha : 0 < a) (hm : 0 < m) (h : a+m=q)
    (hk : m < k) :
    a+(m-1)<q ∧ q≤a+m ∧ a-1+m<q ∧ m+1≤k := by omega

theorem nonempty_uniform_edge_requires_rank {k yes unseen : Nat}
    (live : k ≤ yes + unseen) (unknown : yes < k) :
    0 < unseen := by omega

theorem envelope_pascal_positive {a b p u v : Nat}
    (ha : 0 < a) (hb : 0 < b) (hp : p ≤ 1+u+v)
    (hu : u ≤ a-1) (hv : v ≤ b-1) :
    p ≤ (a+b)-1 := by omega

theorem envelope_pascal_rank_boundary {b p v : Nat}
    (hp : p ≤ 1+v) (hv : v+1 ≤ b+1) : p ≤ b+1 := by omega

theorem envelope_cone_equality {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    1+(a-1)+(b-1) = a+b-1 := by omega

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n (k+1) + choose n k

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [choose, ih]

theorem choose_pos (n k : Nat) (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    decide
  | succ n ih =>
    cases k with
    | zero => simp [choose]
    | succ k =>
      have hp := ih k (by omega)
      change 0 < choose n (k+1) + choose n k
      omega

/- A rank/depth certificate for the union-size argument. It abstracts away
the map from radio panels to game trees, which is proved in the report. -/
inductive CountCert : Nat → Nat → Nat → Prop
  | empty (k d : Nat) : CountCert k d 0
  | rankOne {d p : Nat} (h : p ≤ d) : CountCert 1 d p
  | split {k d p u v : Nat}
      (hrank : k+2 ≤ d+1) (hp : p ≤ 1+u+v)
      (del : CountCert (k+2) d u) (link : CountCert (k+1) d v) :
      CountCert (k+2) (d+1) p

theorem certified_bound {k d p : Nat} (cert : CountCert k d p) :
    p ≤ choose (d+1) k - 1 := by
  induction cert with
  | empty => omega
  | @rankOne d p h =>
    rw [choose_one]
    omega
  | @split k d p u v hrank hp _ _ ihdel ihlink =>
    change p ≤ choose (d+1) (k+2) + choose (d+1) (k+1) - 1
    exact envelope_pascal_positive (choose_pos _ _ hrank)
      (choose_pos _ _ (by omega)) hp ihdel ihlink

#print axioms before_failure_iff
#print axioms before_requires_full_budget
#print axioms at_failure_requires_full_budget
#print axioms full_erasure_suffices
#print axioms full_addition_suffices
#print axioms positive_critical_transcript
#print axioms negative_critical_transcript
#print axioms nonempty_uniform_edge_requires_rank
#print axioms envelope_pascal_positive
#print axioms envelope_pascal_rank_boundary
#print axioms envelope_cone_equality
#print axioms choose_one
#print axioms choose_pos
#print axioms certified_bound
end M8RankK

import Std
set_option autoImplicit false
namespace RouteCapacity

def active (k s j : Nat) : Prop := s ≤ j ∧ j < s+k

def blanks (k d : Nat) := d+min k d

def spanLimit (k A : Nat) := if A ≤ 2*k then A/2 else A-k

theorem exact_prefix (k L t s : Nat) (ht : 0 < t) (hk : t ≤ k) (hs : L ≤ s) :
    active k s (L+t-1) ↔ s < L+t := by
  unfold active
  omega

theorem ambiguity_lower_from_counts (k d u i : Nat)
    (hu : k+d ≤ u) (hi : i ≤ k-d) : blanks k d ≤ u-i := by
  unfold blanks
  by_cases h : k ≤ d
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

theorem consecutive_ambiguity (k d : Nat) :
    (k+d)-(k-d) = blanks k d := by
  unfold blanks
  by_cases h : k ≤ d
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

theorem exact_span_limit (k d A : Nat) : blanks k d ≤ A ↔ d ≤ spanLimit k A := by
  unfold blanks spanLimit
  by_cases hk : k ≤ d
  · rw [Nat.min_eq_left hk]
    split <;> omega
  · rw [Nat.min_eq_right (by omega)]
    split <;> omega

def cap (k leaf : Nat) : Nat → Nat
  | 0 => leaf
  | q+1 => cap k leaf q+min k (cap k leaf q)

inductive Tree (k leaf : Nat) : Nat → Nat → Prop where
  | stop {q m : Nat} : m ≤ leaf → Tree k leaf q m
  | ask {q yes no : Nat} : yes ≤ k → Tree k leaf q yes → Tree k leaf q no →
      Tree k leaf (q+1) (yes+no)

theorem leaf_le_cap (k leaf q : Nat) : leaf ≤ cap k leaf q := by
  induction q with
  | zero => exact Nat.le_refl _
  | succ q ih => simp only [cap]; omega

theorem abstract_tree_capacity (k leaf q m : Nat) (h : Tree k leaf q m) :
    m ≤ cap k leaf q := by
  induction h with
  | stop hm => exact Nat.le_trans hm (leaf_le_cap _ _ _)
  | ask hy _ _ iy ino =>
      have hc : _ ≤ min k _ := Nat.le_min.mpr ⟨hy,iy⟩
      simp only [cap]
      omega

theorem cap_splits (k leaf q m : Nat) (hm : m ≤ cap k leaf (q+1)) :
    ∃ yes no, yes+no=m ∧ yes≤k ∧ yes≤cap k leaf q ∧ no≤cap k leaf q := by
  let no := min m (cap k leaf q)
  let yes := m-no
  have hn : no ≤ cap k leaf q := Nat.min_le_right _ _
  have hn' : no ≤ m := Nat.min_le_left _ _
  simp only [cap] at hm
  have hstep : min k (cap k leaf q) ≤ k := Nat.min_le_left _ _
  have hprev : min k (cap k leaf q) ≤ cap k leaf q := Nat.min_le_right _ _
  refine ⟨yes,no,by omega,?_,?_,hn⟩
  · by_cases h : m ≤ cap k leaf q
    · have hn0 : no = m := Nat.min_eq_left h
      omega
    · have hn0 : no = cap k leaf q := Nat.min_eq_right (by omega)
      omega
  · by_cases h : m ≤ cap k leaf q
    · have hn0 : no = m := Nat.min_eq_left h
      omega
    · have hn0 : no = cap k leaf q := Nat.min_eq_right (by omega)
      omega

theorem abstract_capacity_attained (k leaf q m : Nat) (hm : m ≤ cap k leaf q) :
    Tree k leaf q m := by
  induction q generalizing m with
  | zero => exact Tree.stop hm
  | succ q ih =>
      obtain ⟨y,n,hc,hy,hyc,hnc⟩ := cap_splits k leaf q m hm
      rw [← hc]
      exact Tree.ask hy (ih y hyc) (ih n hnc)

theorem two_line_overlap (d e : Int) (hd : 0 ≤ d) :
    (∃ y : Int, -e ≤ y ∧ y ≤ e ∧ d-e ≤ y ∧ y ≤ d+e) ↔ d ≤ 2*e := by
  constructor
  · rintro ⟨y,h1,h2,h3,h4⟩
    omega
  · intro h
    exact ⟨d-e,by omega,by omega,by omega,by omega⟩

theorem fixed_budget_fixture :
    cap 3 1 3=7 ∧ cap 3 1 4=10 ∧
    2*cap 3 1 3<16 ∧ 16≤2*cap 3 1 4 ∧
    cap 3 (1+spanLimit 3 2) 2=7 ∧ cap 3 (1+spanLimit 3 4) 2=9 := by decide

#print axioms exact_prefix
#print axioms ambiguity_lower_from_counts
#print axioms consecutive_ambiguity
#print axioms exact_span_limit
#print axioms leaf_le_cap
#print axioms abstract_tree_capacity
#print axioms cap_splits
#print axioms abstract_capacity_attained
#print axioms two_line_overlap
#print axioms fixed_budget_fixture
end RouteCapacity

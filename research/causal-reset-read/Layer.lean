import Order
namespace Reset

def layer (s z : ℕ) := (s+z).choose s

def fullTest (s z w : ℕ) (cs : List ℕ) :=
  s=0 ∨ z=0 ∨ (s≤w ∧ s≤rank (cs.drop (z-1)))

theorem pascal (s z : ℕ) : layer (s+1) (z+1)=layer s (z+1)+layer (s+1) z := by
  unfold layer
  change (s+1+z).succ.choose s.succ=_
  rw [Nat.choose_succ_succ,show s+1+z=s+(z+1) by omega]

theorem many (s z : ℕ) : 1<layer (s+1) (z+1) := by
  have a : 0<layer s (z+1) := Nat.choose_pos (by omega)
  have b : 0<layer (s+1) z := Nat.choose_pos (by omega)
  rw [pascal];omega

theorem layer_bound (s z w : ℕ) (cs : List ℕ) : capacity s z w cs≤layer s z := by
  induction cs generalizing s z w with
  | nil => exact Nat.choose_pos (Nat.le_add_right _ _)
  | cons c cs ih =>
    by_cases h : 0<s ∧ 0<z ∧ 0<min w (c+cs.sum)
    · rw [split _ _ _ _ _ h.1 h.2.1 h.2.2]
      have e := pascal (s-1) (z-1)
      rw [Nat.sub_add_cancel h.1,Nat.sub_add_cancel h.2.1] at e
      rw [e]
      exact Nat.add_le_add (ih _ _ _) (ih _ _ _)
    have e : capacity s z w (c::cs)=1 := by rw [capacity];exact ite_eq_right h
    rw [e]
    exact Nat.choose_pos (Nat.le_add_right _ _)

theorem drop_slots (cs : List ℕ) (j : ℕ) : rank (cs.drop j)≤cs.sum := by
  induction j with
  | zero => exact rank_slots cs
  | succ j ih => exact (adjacent cs j).1.trans ih

theorem split_test (s z w c : ℕ) (cs : List ℕ) (live : 0<min w (c+cs.sum)) :
    (fullTest s (z+1) (min w (c+cs.sum)-1) cs ∧
     fullTest (s+1) z (min w (c+cs.sum)) cs) ↔ fullTest (s+1) (z+1) w (c::cs) := by
  unfold fullTest
  cases z with
  | zero =>
    simp only [Nat.add_sub_cancel,Nat.zero_sub,List.drop_zero,rank,le_min_iff,true_or,or_true,and_true]
    have e := rank_slots cs
    omega
  | succ z =>
    simp only [Nat.add_sub_cancel,List.drop_succ_cons]
    have e := adjacent cs z
    have h := drop_slots cs z
    omega

theorem full_layer (s z w : ℕ) (cs : List ℕ) :
    capacity s z w cs=layer s z ↔ fullTest s z w cs := by
  induction cs generalizing s z w with
  | nil =>
    cases s with
    | zero => simp [capacity,layer,fullTest]
    | succ s =>
      cases z with
      | zero => simp [capacity,layer,fullTest]
      | succ z =>
        have e := many s z
        simp only [capacity,fullTest,List.drop_nil,rank]
        omega
  | cons c cs ih =>
    cases s with
    | zero => simp [zero_ones,layer,fullTest]
    | succ s =>
      cases z with
      | zero => simp [zero_blanks,layer,fullTest]
      | succ z =>
        by_cases h : 0<min w (c+cs.sum)
        · rw [split _ _ _ _ _ (by omega) (by omega) h,pascal,
              ←split_test _ _ _ _ _ h,←ih,←ih]
          have a := layer_bound s (z+1) (min w (c+cs.sum)-1) cs
          have b := layer_bound (s+1) z (min w (c+cs.sum)) cs
          rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
          omega
        have e := many s z
        have f := drop_slots (c::cs) (z+1-1)
        rw [List.sum_cons] at f
        have price : capacity (s+1) (z+1) w (c::cs)=1 := by
          rw [capacity];exact ite_eq_right (by omega)
        rw [price,fullTest]
        omega

#print axioms pascal
#print axioms many
#print axioms layer_bound
#print axioms drop_slots
#print axioms split_test
#print axioms full_layer
end Reset

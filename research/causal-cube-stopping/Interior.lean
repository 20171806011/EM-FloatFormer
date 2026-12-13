import Offset
noncomputable section
namespace Transcript

theorem choose_ridge (d j : ℕ) :
    min (d.choose j) (d.choose (j+1+1)) ≤ d.choose (j+1) := by
  by_cases u : j < d/2
  · exact min_le_of_left_le (Nat.choose_le_succ_of_lt_half_left u)
  apply min_le_of_right_le
  by_cases q : j+1+1 ≤ d
  · have e := Nat.choose_le_succ_of_lt_half_left
      (show d-(j+1+1) < d/2 by omega)
    rw [show d-(j+1+1)+1=d-(j+1) by omega,
      Nat.choose_symm q,Nat.choose_symm (show j+1 ≤ d by omega)] at e
    exact e
  rw [Nat.choose_eq_zero_of_lt (by omega : d < j+1+1)]
  omega

theorem corner_ridge (d j : ℕ) :
    min (ibill (d+1) (layerSum (d+1) j)) (ibill (d+1) (layerSum (d+1) (j+1+1))) ≤
    ibill (d+1) (layerSum (d+1) (j+1)) := by
  cases j with
  | zero =>
    rw [layer_empty]
    have t := ibill_bound (d+1) 0
    omega
  | succ j =>
    rw [layer_bill,layer_bill,layer_bill]
    exact choose_ridge d j

theorem layer_floor (d : ℕ) :
    ∀ j x, layerSum (d+1) j ≤ x → x ≤ layerSum (d+1) (j+1) →
    min (ibill (d+1) (layerSum (d+1) j)) (ibill (d+1) (layerSum (d+1) (j+1))) ≤
      ibill (d+1) x := by
  induction d with
  | zero =>
    intro j x _ _
    cases j with
    | zero =>
      rw [layer_empty]
      have t := ibill_bound (0+1) 0
      omega
    | succ j =>
      rw [layer_bill 0 (j+1),Nat.choose_eq_zero_of_lt (by omega)]
      omega
  | succ d ih =>
    intro j z l r
    cases j with
    | zero =>
      rw [layer_empty]
      have t := ibill_bound (d+1+1) 0
      omega
    | succ j =>
      let x := z-layerSum (d+1) (j+1)
      rw [layer_pascal (d+1) j] at l
      rw [layer_pascal (d+1) (j+1)] at r
      have p : layerSum (d+1) j ≤ x := by unfold x; omega
      have q : x ≤ layerSum (d+1) (j+1+1) := by unfold x; omega
      have e : z=layerSum (d+1) (j+1)+x := by unfold x; omega
      have g := corner_ridge d j
      have s := p.trans q
      rw [e,layer_pascal (d+1) j,layer_pascal (d+1) (j+1),
        Nat.add_comm (layerSum (d+1) (j+1+1)) (layerSum (d+1) (j+1)),
        offset_bill d j _ le_rfl s,offset_bill d j _ s le_rfl,offset_bill d j _ p q]
      rcases le_total x (layerSum (d+1) (j+1)) with t|t
      · have v := ih j x p t
        omega
      have v := ih (j+1) x t q
      omega

-- A complete middle layer has equal endpoint bills.
theorem middle_floor (m x : ℕ) (l : layerSum (2*m) m ≤ x)
    (r : x ≤ layerSum (2*m) (m+1)) :
    ibill (2*m) (layerSum (2*m) m) = ibill (2*m) (layerSum (2*m) (m+1)) ∧
    ibill (2*m) (layerSum (2*m) m) ≤ ibill (2*m) x := by
  cases m with
  | zero => simp [ibill]
  | succ m =>
    rw [show 2*(m+1)=2*m+1+1 by omega] at *
    have u := layer_floor (2*m+1) (m+1) x l r
    have v := Nat.choose_symm (show m ≤ 2*m+1 by omega)
    rw [show 2*m+1-m=m+1 by omega] at v
    rw [layer_bill,layer_bill,v] at u ⊢
    omega

end Transcript
end

#print axioms Transcript.choose_ridge
#print axioms Transcript.corner_ridge
#print axioms Transcript.layer_floor
#print axioms Transcript.middle_floor

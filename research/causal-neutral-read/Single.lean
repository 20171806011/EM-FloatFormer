import Obstruction
noncomputable section
namespace Gate
variable {I A : Type} [Fintype A] [DecidableEq I] (G : Game I A) (c : Quote A)
variable {K : ℕ} (r a : ℝ) (v : Cell K) (e : Option (Cell K) ≃ I)

def side (j : Option (Cell K)) := (j.getD v).2

def carrier (j : Option (Cell K)) :=
  buyAs G c (e j) (luck v r j) (side v j)

def direct (i : I) (j : Option (Cell K)) :=
  branch G c i (side v j) (carrier G c r v e j)-c.start

def purchase : Rule A K where
  enter := fun _ => true
  paid := {v}
  allowed := fun _ _ => rfl
  high := fun x => carrier G c r v e (some x)
  low := fun _ => carrier G c r v e none

omit [DecidableEq I] in
theorem purchase_gain (i : I) :
    turnover G c r a (purchase G c r v e) i =
      (∑ j,atom v r j*direct G c r v e i j) - a*U G := by
  rw [weight_expand v r (direct G c r v e i)]
  have q (x : Cell K) :
      takeAt G c r a (purchase G c r v e) i x=direct G c r v e i (some x)+
      if x=v then r*(direct G c r v e i none-direct G c r v e i (some x))-a*U G else 0 := by
    by_cases h : x=v
    · subst x
      simp [takeAt,purchase,act,direct,side]
      ring
    simp [takeAt,purchase,act,direct,side,h]
  simp only [turnover,q,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

variable {z : ℝ}
omit [DecidableEq I] in
theorem affordable (p : 0 < z) (q : z ≤ 1/2) (h : ∀ i, 0 < spare G c z i)
    (i : I) (b : Bool) : c.start+tagFee G c i b ≤ 2*U G*z^2 := by
  have u := positive G
  have t := h i
  unfold spare floorV at t
  have w := expensive_history G c (h:=i)
    (by linarith [mul_nonneg u.le (show 0 ≤ 1/4-z^2 by nlinarith)])
  cases b <;>linarith [fee_nonneg G c i false,fee_nonneg G c i true,c.first]

theorem on_slot (k : 0 < K) (rp : 0 < r) (rq : r ≤ 1/2)
    (p : 0 < z) (q : z ≤ 1/2) (h : ∀ i, 0 < spare G c z i)
    (i : I) (j : Option (Cell K)) :
    (if e j=i then 2*U G*cutoff (Fintype.card (Cell K)) r else 0) -
      U G*(atom v r j*(luck v r j)^2) - (2*U G*z^2)*atom v r j ≤
      atom v r j*direct G c r v e i j := by
  have u := positive G
  have y := atom_pos v r rp rq j
  have price := mul_le_mul_of_nonneg_left (affordable G c p q h (e j) (side v j)) y.le
  have m : atom v r j*luck v r j=cutoff (Fintype.card (Cell K)) r :=
    mul_div_cancel₀ _ y.ne'
  rw [direct,carrier]
  by_cases b : e j=i
  · subst i
    rw [ite_eq_left (rfl : e j=e j),match_gain]
    linarith only [price,congrArg (fun x => U G*x) m]
  rw [ite_eq_right b]
  have d := safe_gain G c (e j) i (side v j) ((lucky v r (cell_lower k) rp rq).1 j)
  linarith only [price,mul_le_mul_of_nonneg_left d y.le]

variable [Fintype I]
theorem all_affordable (k : 0 < K) (rp : 0 < r) (rq : r ≤ 1/2)
    (p : 0 < z) (q : z ≤ 1/2) (h : ∀ i, 0 < spare G c z i) (i : I) :
    U G*(cutoff (Fintype.card (Cell K)) r-a-2*Fintype.card (Cell K)*z^2) ≤
      turnover G c r a (purchase G c r v e) i := by
  rw [purchase_gain]
  have b := Finset.sum_le_sum (s:=Finset.univ) fun j _ => on_slot G c r v e k rp rq p q h i j
  have t : (∑ j, if e j=i then 2*U G*cutoff (Fintype.card (Cell K)) r else 0) =
      2*U G*cutoff (Fintype.card (Cell K)) r := by
    rw [e.sum_comp (fun y => if y=i then 2*U G*cutoff (Fintype.card (Cell K)) r else 0)]
    simp
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,t,
    weighted_square v r (cell_lower k) rp rq,atom_mass] at b
  linarith only [b]

end Gate
end

#print axioms Gate.purchase_gain
#print axioms Gate.affordable
#print axioms Gate.on_slot
#print axioms Gate.all_affordable

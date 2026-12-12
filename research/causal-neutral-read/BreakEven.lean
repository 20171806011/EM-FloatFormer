import Bypass
noncomputable section
namespace Gate
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] (G : Game I A)
variable {K : ℕ} {m r a : ℝ}

theorem room (d : 2 ≤ m) (h : a < cutoff m r) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1/2 ∧ m*z ≤ 1 ∧ 2*m*z^2 + z^2/4 ≤ cutoff m r-a := by
  have b : 0 < m := by linarith
  let z := min (1/m) ((cutoff m r - a)/(4*m))
  have y : 0 < z := lt_min (by positivity) (div_pos (sub_pos.mpr h) (by positivity))
  have c : z ≤ 1/m := min_le_left _ _
  have e : z ≤ 1/2 := c.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) d)
  have v : m*z ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ b).mp c
  refine ⟨z,y,e,v,?_⟩
  have q : z ≤ (cutoff m r - a)/(4*m) := min_le_right _ _
  have t := (le_div_iff₀ (by positivity)).mp q
  linarith only [t,mul_nonneg (show 0 ≤ 4*z-2*z^2 by nlinarith)
    (show 0 ≤ m-2 by linarith),(show 0 ≤ 8*z-4*z^2-z^2/4 by nlinarith)]

theorem sufficient (k : 0 < K) (s : Fintype.card I=Fintype.card (Cell K)+1)
    (q : r ≤ 1/2) (ap : 0 ≤ a) (h : a < cutoff (Fintype.card (Cell K)) r) :
    clears G K r a := by
  have rp : 0 < r := by
    by_contra y
    rw [cutoff,ite_eq_right y] at h
    exact (not_lt.mpr ap) h
  have d := cell_lower k
  have u := positive G
  obtain ⟨z,p,t,nz,b⟩ := room d h
  refine ⟨U G*z^2/4, by positivity,?_⟩
  intro c
  by_cases high : ∀ i,0 < spare G c z i
  · let e := Fintype.equivOfCardEq (show Fintype.card (Option (Cell K))=Fintype.card I by
      rw [Fintype.card_option,s])
    let v : Cell K := (⟨0,k⟩,false)
    refine ⟨purchase G c r v e,?_⟩
    intro i
    apply le_trans _ (all_affordable G c r a v e k rp q p t high i)
    have w := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Cell K)))
      (sub_nonpos.mpr (W_bounds G c i).2)
    linarith only [w,mul_le_mul_of_nonneg_left b u.le]
  by_cases y : ∃ i,U G*z^2/2 < spare G c z i
  · obtain ⟨i,g⟩ := y
    obtain ⟨j,hj⟩ := not_forall.mp high
    exact some_unprofitable G c r a s p t nz i g j (le_of_not_gt hj)
  refine ⟨bypass (fun _ => .stop 0),?_⟩
  intro i
  rw [decline]
  have w : spare G c z i ≤ U G*z^2/2 := le_of_not_gt fun g => y ⟨i,g⟩
  unfold spare floorV at w
  have x : W G c i-U G ≤ -(U G*z^2/2) := by linarith
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (Fintype.card (Cell K))),
    mul_le_mul_of_nonneg_right d (show 0 ≤ U G*z^2 by positivity),
    (show 0 ≤ U G*z^2 by positivity)]

variable [DecidableEq A] [Nonempty I]

theorem break_even (k : 0 < K) (s : Fintype.card I=Fintype.card (Cell K)+1)
    (p : 0 ≤ r) (q : r ≤ 1/2) (ap : 0 ≤ a) :
    clears G K r a ↔ a < cutoff (Fintype.card (Cell K)) r :=
  ⟨needed r G k s p q,sufficient G k s q ap⟩

variable {H : Type} [Fintype H] [DecidableEq H]
theorem switched_probe (S : Finset H) (u : ℝ) (up : 0 < u) (uq : u < 1/2)
    (k : 0 < K) (s : S.card=2*K+1) (p : 0 ≤ r) (q : r ≤ 1/2) (ap : 0 ≤ a) :
    clears (switched S u up uq) K r a ↔ a < cutoff (2*(K:ℝ)) r := by
  have n : Fintype.card (↥S)=Fintype.card (Cell K)+1 := by rw [Fintype.card_coe,cell_count,s]
  have : Nonempty (↥S) := Fintype.card_pos_iff.mp (by omega)
  simpa only [cell_count,Nat.cast_mul,Nat.cast_ofNat] using
    break_even (switched S u up uq) k n p q ap

end Gate
end

#print axioms Gate.room
#print axioms Gate.sufficient
#print axioms Gate.break_even
#print axioms Gate.switched_probe

import Certificate

noncomputable section
namespace Gate
variable {I A : Type} [Fintype A] (G : Game I A) (c : Quote A)

theorem expensive_history {h : I} (v : 3*U G/4 < W G c h) :
    c.start+(tagFee G c h false+tagFee G c h true)/2 = U G-W G c h := by
  have q := W_identity G c h (by linarith [positive G])
  have l : 0 < V G c h false := by linarith [(V_bounds G c h true).2,c.first,positive G]
  have r : 0 < V G c h true := by linarith [(V_bounds G c h false).2,c.first,positive G]
  rw [cost_identity G c h false l,cost_identity G c h true r] at q
  linarith

def orderedPair (i j : I) :=
  ∃ p, W G c i-net G c i p ≤ 15*U G/16 ∧ W G c j-net G c j p ≤ 15*U G/16

def dividePair (i j : I) : Plan A := .buy (fun r =>
  if r then buyAs G c j (1/2) true else buyAs G c i (1/2) false)

theorem split_pair {i j : I}
    (q : c.start+(tagFee G c i false+tagFee G c j true)/2 ≤ 3*U G/16) :
    orderedPair G c i j := by
  refine ⟨dividePair G c i j,?_,?_⟩
  · simp only [dividePair,net,ite_true,Bool.false_eq_true,ite_false,match_gain]
    linarith only [q,(W_bounds G c i).2,safe_gain G c j i true (show (0:ℝ) ≤ 1/2 by norm_num)]
  simp only [dividePair,net,ite_true,Bool.false_eq_true,ite_false,match_gain]
  linarith only [q,(W_bounds G c j).2,safe_gain G c i j false (show (0:ℝ) ≤ 1/2 by norm_num)]

theorem switch_pair {i j : I} (q : orderedPair G c i j) : orderedPair G c j i := by
  obtain ⟨p,a,b⟩ := q
  exact ⟨p,b,a⟩

theorem high_pair {i j : I} (v : 15*U G/16 < W G c i) : orderedPair G c i j := by
  have a := expensive_history G c (h:=i) (by linarith [positive G])
  rcases le_or_gt (W G c j) (3*U G/4) with h|h
  · refine ⟨.buy (fun r => if r then .stop 0 else buyAs G c i (1/2) false),?_,?_⟩
    · change W G c i-((branch G c i false (buyAs G c i (1/2) false)+ - (0:ℝ)^2)/2-c.start) ≤ _
      rw [match_gain]
      linarith [fee_nonneg G c i true,(W_bounds G c i).2,positive G]
    change W G c j-((branch G c j false (buyAs G c i (1/2) false)+ - (0:ℝ)^2)/2-c.start) ≤ _
    linarith [fee_nonneg G c i true,safe_gain G c i j false (show (0:ℝ) ≤ 1/2 by norm_num)]
  have b := expensive_history G c h
  rcases le_total (tagFee G c j true) (tagFee G c j false) with e|e
  · apply split_pair
    linarith [c.first,fee_nonneg G c i true]
  apply switch_pair
  apply split_pair
  linarith [c.first,fee_nonneg G c i false]

theorem every_pair (i j : I) : orderedPair G c i j := by
  rcases le_or_gt (W G c i) (15*U G/16) with a|a
  · rcases le_or_gt (W G c j) (15*U G/16) with b|b
    · exact ⟨.stop 0,by simpa [net] using a,by simpa [net] using b⟩
    exact switch_pair G c (high_pair G c b)
  exact high_pair G c a

variable [Fintype I] [DecidableEq A]

omit [Fintype A] in
theorem at_most_one [Nonempty I] (r : Bool) (b : Arm A) :
    ∃ i, ∀ h, h≠i → branch G (testQuote G) h r b ≤ 0 := by
  cases b with
  | stop d => exact ⟨Classical.arbitrary I,fun _ _ => neg_nonpos.mpr (sq_nonneg d)⟩
  | use a x y =>
    by_cases h : ∃ i, G.key r i=a
    · obtain ⟨i,rfl⟩ := h
      refine ⟨i,fun j ne => ?_⟩
      rw [branch,level,ite_eq_right (mt (G.exclusive r i j).mp ne)]
      linarith [best_forecast 0 x y,(testQuote G).fee r (G.key r i)]
    refine ⟨Classical.arbitrary I,fun j _ => ?_⟩
    have p : (testQuote G).price r a=U G := ite_eq_right h
    rw [branch,p,level,sub_nonpos]
    split
    · exact best_forecast _ _ _
    exact (best_forecast _ _ _).trans (by simpa using (positive G).le)

omit [Fintype A] in
theorem missed (n : 3 ≤ Fintype.card I) (p : Plan A) :
    ∃ h, net G (testQuote G) h p ≤ 0 := by
  classical
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  cases p with
  | stop d => exact ⟨Classical.arbitrary I,neg_nonpos.mpr (sq_nonneg d)⟩
  | buy f =>
    obtain ⟨i,a⟩ := at_most_one G false (f false)
    obtain ⟨j,b⟩ := at_most_one G true (f true)
    have e : ∃ h, h ∉ ({i,j} : Finset I) := by
      by_contra! q
      have c : ({i,j} : Finset I)=Finset.univ := Finset.eq_univ_of_forall q
      have d := Finset.card_insert_le i ({j} : Finset I)
      rw [c,Finset.card_univ,Finset.card_singleton] at d
      omega
    obtain ⟨h,u⟩ := e
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at u
    refine ⟨h,?_⟩
    rw [net,show (testQuote G).start=0 from rfl]
    linarith [a h u.1,b h u.2]

theorem pure_threshold (n : 3 ≤ Fintype.card I) (ε : ℝ) :
    pure G ε ↔ U G ≤ ε := by
  constructor
  · intro d
    obtain ⟨p,b⟩ := d (testQuote G)
    obtain ⟨h,e⟩ := missed G n p
    have q := b h
    rw [test_full] at q
    linarith
  intro v d
  obtain ⟨p,b⟩ := immediate G d
  exact ⟨p,fun i => (b i).trans v⟩

end Gate
end

#print axioms Gate.expensive_history
#print axioms Gate.split_pair
#print axioms Gate.switch_pair
#print axioms Gate.high_pair
#print axioms Gate.every_pair
#print axioms Gate.at_most_one
#print axioms Gate.missed
#print axioms Gate.pure_threshold

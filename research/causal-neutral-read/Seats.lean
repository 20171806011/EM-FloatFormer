import Switch
noncomputable section
namespace Gate

variable {I A : Type} [Fintype A] [DecidableEq I] (G : Game I A) (c : Quote A)

def floorV (u z : ℝ) := u*(1-z^2)
def spare (z : ℝ) (i : I) := W G c i - floorV (U G) z
def voice (z : ℝ) (i : I) := spare G c z i /(2*U G*z)
def play (z : ℝ) (i j : I) : Plan A := .buy fun r =>
  if r then buyAs G c j (voice G c z j) true else buyAs G c i (voice G c z i) false

def bonusAt (z : ℝ) (i h : I) := if i=h then spare G c z i else 0
def loadAtSlot (z : ℝ) (i h : I) := (z/2)*spare G c z i + bonusAt G c z i h

variable {z : ℝ}
omit [DecidableEq I] in
theorem voice_control (p : 0 < z) (i : I) (a : 0 < spare G c z i) :
    0 ≤ voice G c z i ∧
    2*U G*z*voice G c z i=spare G c z i ∧
    U G*(voice G c z i)^2 ≤ spare G c z i/2 := by
  have u := positive G
  have v : 0 ≤ voice G c z i := div_nonneg a.le (by positivity)
  have e : 2*U G*z*voice G c z i=spare G c z i := mul_div_cancel₀ _ (by positivity)
  have b : voice G c z i ≤ z := by
    rw [voice,div_le_iff₀ (by positivity),spare,floorV]
    linarith only [(W_bounds G c i).2,mul_nonneg u.le (sq_nonneg z)]
  refine ⟨v,e,?_⟩
  linarith only [e,mul_le_mul_of_nonneg_left b (mul_nonneg u.le v)]

theorem arm_control (p : 0 < z) (i h : I) (r : Bool) (a : 0 < spare G c z i) :
    z*(floorV (U G) z-tagFee G c i r-W G c i) + loadAtSlot G c z i h ≤
      z*branch G c h r (buyAs G c i (voice G c z i) r) := by
  obtain ⟨v,e,b⟩ := voice_control G c p i a
  have w := mul_le_mul_of_nonneg_left b p.le
  have t : spare G c z i=W G c i-floorV (U G) z := rfl
  unfold loadAtSlot bonusAt
  by_cases q : i=h
  · subst h
    rw [ite_eq_left (rfl : i=i),match_gain]
    linarith only [e,w,congrArg (fun x => z*x) t]
  rw [ite_eq_right q]
  have f := mul_le_mul_of_nonneg_left (safe_gain G c i h r v) p.le
  linarith only [w,f,congrArg (fun x => z*x) t]

theorem ordered_play (p : 0 < z) (i j : I) (a : 0 < spare G c z i)
    (b : 0 < spare G c z j)
    (fees : 2*c.start+tagFee G c i false+tagFee G c j true ≤ 2*U G-W G c i-W G c j)
    (h : I) :
    2*z*(floorV (U G) z-U G) + loadAtSlot G c z i h + loadAtSlot G c z j h ≤
      2*z*net G c h (play G c z i j) := by
  simp only [play,net,Bool.false_eq_true,ite_false,ite_true]
  linarith only [arm_control G c p i h false a, arm_control G c p j h true b,
    mul_le_mul_of_nonneg_left fees p.le]

theorem pair_play (p : 0 < z) (q : z ≤ 1/2) (i j : I) (a : 0 < spare G c z i)
    (b : 0 < spare G c z j) :
    ∃ t : Plan A, ∀ h,
      2*z*(floorV (U G) z-U G) + loadAtSlot G c z i h + loadAtSlot G c z j h ≤
      2*z*net G c h t := by
  have w : 3*U G/4 ≤ floorV (U G) z := by
    unfold floorV
    linarith only [mul_nonneg (positive G).le
      (show 0 ≤ 1/4-z^2 by nlinarith)]
  have e := expensive_history G c (h:=i) (w.trans_lt (sub_pos.mp a))
  have f := expensive_history G c (h:=j) (w.trans_lt (sub_pos.mp b))
  by_cases d : 2*c.start+tagFee G c i false+tagFee G c j true ≤ 2*U G-W G c i-W G c j
  · exact ⟨_,ordered_play G c p i j a b d⟩
  have r : 2*c.start+tagFee G c j false+tagFee G c i true ≤ 2*U G-W G c j-W G c i := by
    linarith only [d,e,f]
  refine ⟨play G c z j i,fun h => ?_⟩
  linarith only [ordered_play G c p j i b a r h]

variable [Fintype I] [Nonempty I] {K : ℕ}
omit [DecidableEq I] in
theorem seat_map (m : Fintype.card I ≤ 2*K)
    (i : I) (a : 0 < spare G c z i) :
    ∃ f : Fin K × Bool → I,
      (∀ v, 0 < spare G c z (f v)) ∧ (∀ j, 0 < spare G c z j → ∃ v, f v=j) := by
  have h : Fintype.card I ≤ Fintype.card (Fin K × Bool) := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin];omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let g := Function.invFun e
  have sur : Function.Surjective g := Function.invFun_surjective e.injective
  let f := fun v => if 0 < spare G c z (g v) then g v else i
  refine ⟨f,?_,?_⟩
  · intro v
    unfold f
    split
    · assumption
    exact a
  intro j b
  obtain ⟨v,q⟩ := sur j
  exact ⟨v,by simp [f,q,b]⟩

end Gate
end

#print axioms Gate.voice_control
#print axioms Gate.arm_control
#print axioms Gate.ordered_play
#print axioms Gate.pair_play
#print axioms Gate.seat_map

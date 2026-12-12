import Hardware
noncomputable section
namespace Recovery

variable {H W : Type}


def challenge : Tariff Unit Field :=
  isolate (tax center (1/8)) () (17/72)

def tickets (P : Plant H W) (_ : Unit) (i : Field) := reference (graded P i)

variable (P : Plant H W)

theorem delivered (h : H) (a : Unit) (i : Field) : opt h (tickets P a i) free=0 :=
  extension_law.exactFree _ _

theorem middle (h : H) : gain h (tickets P () center) free=1/4 := by
  have e := delivered P h () center
  rw [opt,sub_eq_zero] at e
  rw [← e]
  norm_num [risk,tickets,reference,desk,graded,mean,center]

theorem priced (h : H) :
    bid (initial P) (receipt P) (tickets P) h challenge ()= -(P.knob h)/90 := by
  rw [challenge,isolated_bid _ _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 17/72)]
  have w : (1:ℝ)/8 ≤ gain h (tickets P () center) free := by rw [middle]; norm_num
  rw [cap_tax _ _ _ _ _ _ (by norm_num) w,value_full _ _ _ _ (delivered P h),first_floor]
  change (1:ℝ)/4-joint (P.knob h) center*(1/8)-17/72=_
  rw [one_cell]; ring

theorem sole_action (u : Unit → ℝ) : best u=max 0 (u ()) := by
  apply le_antisymm
  · apply best_le (le_max_left _ _)
    rintro ⟨⟩; exact le_max_right _ _
  exact max_le (rest _) (offer _ _)

theorem optimal_bill (h : H) :
    opt h (long P) challenge=(1:ℝ)/4-max 0 (-(P.knob h)/90) := by
  change opt h (.ask (initial P) (receipt P) (tickets P)) challenge=_
  rw [opt,desk,bellman,first_floor,sole_action,priced]

theorem forced_regret (h : H) (π : Policy Unit Field W) :
    max 0 (-(P.knob h)/90)-pick (fun _ : Unit => -(P.knob h)/90) (π []).buy ≤
    loss h (long P) challenge π-opt h (long P) challenge := by
  rw [optimal_bill]
  change _ ≤ loss h (.ask (initial P) (receipt P) (tickets P)) challenge π-_
  rw [loss]
  cases z : (π []).buy with
  | none =>
    rw [pick]
    change _ ≤ brier (initial P |>.p h) (π []).say-_
    rw [floor_score,first_floor]
    nlinarith
  | some a =>
    cases a
    rw [pick]
    have d := Finset.sum_le_sum (s:=Finset.univ) (fun o _ =>
      mul_le_mul_of_nonneg_left (floor_loss h (tickets P () o) (child challenge () o)
        (child π () o)) ((receipt P).pos h () o).le)
    have u := priced P h
    rw [bid,amount,first_floor] at u
    unfold opt at d
    dsimp only
    linarith

theorem cost_conflict (h k : H) (x : P.knob h=1) (y : P.knob k= -1)
    (π : Policy Unit Field W) :
    1/90 ≤ loss h (long P) challenge π-opt h (long P) challenge ∨
    1/90 ≤ loss k (long P) challenge π-opt k (long P) challenge := by
  have u := forced_regret P h π
  have v := forced_regret P k π
  cases z : (π []).buy with
  | none =>
    right
    rw [z,y,pick] at v
    norm_num at v
    exact v
  | some a =>
    left
    rw [z,x,pick] at u
    norm_num at u
    exact u

end Recovery

#print axioms Recovery.delivered
#print axioms Recovery.middle
#print axioms Recovery.priced
#print axioms Recovery.sole_action
#print axioms Recovery.optimal_bill
#print axioms Recovery.forced_regret
#print axioms Recovery.cost_conflict

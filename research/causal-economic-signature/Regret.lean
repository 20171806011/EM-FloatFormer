import QuoteTest
noncomputable section
namespace Recovery

variable {H W : Type}


def tailPlan (w : W) (i : Field) : Policy Unit Field W :=
  stitch ⟨some (),0,w⟩ (fun _ j _ => ⟨none,tagValue (mean i) j,w⟩)

def plan (w : W) (a : Option Unit) : Policy Unit Field W :=
  stitch ⟨a,1/2,w⟩ (fun _ i => tailPlan w i)

variable (P : Plant H W)

theorem legal_plan (h : H) {w : W} (u : P.valid h w) (a : Option Unit) :
    allowed h (long P) (plan w a) := by
  cases a
  · exact u
  exact fun _ _ => u

theorem certain (p : ℝ) (t : p=0 ∨ p=1) : brier p p=0 := by
  rcases t with e|e <;> rw [brier,e] <;> norm_num

theorem tariff_after (i : Field) :
    price (child challenge () i) ()=if i=center then 1/8 else 0 := by
  change price (child (tax center (1/8)) () i) ()=_
  split
  next u => rw [taxed u,price_top (by norm_num : (0:ℝ) ≤ 1/8)]
  next u => rw [untaxed u,price_free]

theorem paid_tail (h : H) (w : W) (i : Field) :
    loss h (tickets P () i) (child challenge () i) (tailPlan w i)=
    if i=center then 1/8 else 0 := by
  rw [tickets,reference,loss]
  change price (child challenge () i) () +
    (∑ j, (liveLaw (graded P i)).q h () j *
      brier (tagValue (mean i) j) (tagValue (mean i) j))=_
  have z (j : Field) := certain _ (tag_bit _ (mean_inside i).1.le (mean_inside i).2.le j)
  simp only [z,mul_zero,Finset.sum_const_zero,add_zero,tariff_after]

theorem skip_bill (h : H) (w : W) :
    loss h (long P) challenge (plan w none)=1/4 := by
  change brier (1/2) (1/2)=1/4
  norm_num [brier]

theorem buy_bill (h : H) (w : W) :
    loss h (long P) challenge (plan w (some ()))=1/4+P.knob h/90 := by
  change price challenge ()+(∑ i, joint (P.knob h) i *
    loss h (tickets P () i) (child challenge () i) (tailPlan w i))=_
  have e : price challenge ()=17/72 :=
    isolate_price _ _ (by norm_num : (0:ℝ) ≤ 17/72)
  rw [e]
  simp only [paid_tail,mul_ite,mul_zero,Fintype.sum_ite_eq']
  rw [one_cell]; ring

def excess (h : H) (π : Policy Unit Field W) :=
  loss h (long P) challenge π-opt h (long P) challenge

theorem pair_lower (h k : H) (x : P.knob h=1) (y : P.knob k= -1)
    (π : Policy Unit Field W) : 1/90 ≤ excess P h π + excess P k π := by
  have u : 0 ≤ excess P h π := sub_nonneg.mpr (floor_loss _ _ _ _)
  have v : 0 ≤ excess P k π := sub_nonneg.mpr (floor_loss _ _ _ _)
  rcases cost_conflict P h k x y π with a|a
  · exact a.trans (le_add_of_nonneg_right v)
  exact a.trans (le_add_of_nonneg_left u)

theorem fair_pair (h : H) (x : P.knob h=1 ∨ P.knob h= -1) (w : W) :
    (excess P h (plan w none)+excess P h (plan w (some ())))/2=1/180 := by
  unfold excess
  rw [skip_bill,buy_bill,optimal_bill]
  rcases x with e|e <;> rw [e] <;> norm_num

end Recovery

#print axioms Recovery.legal_plan
#print axioms Recovery.certain
#print axioms Recovery.tariff_after
#print axioms Recovery.paid_tail
#print axioms Recovery.skip_bill
#print axioms Recovery.buy_bill
#print axioms Recovery.pair_lower
#print axioms Recovery.fair_pair

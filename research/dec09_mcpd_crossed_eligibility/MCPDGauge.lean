import Std

namespace MCPDGauge

def received (x y ref : Int) : Int × Int := (x + ref, y - ref)

def receivedWrapped (n x y ref : Int) : Int × Int :=
  ((x + ref) % n, (y - ref) % n)

theorem observed_pair_invariant (x y ref a : Int) :
    received (x+a) (y-a) (ref-a) = received x y ref := by
  unfold received
  congr 1 <;> omega

theorem wrapped_observed_pair_invariant (n x y ref a : Int) :
    receivedWrapped n (x+a) (y-a) (ref-a) = receivedWrapped n x y ref := by
  unfold receivedWrapped
  have hx : x+a+(ref-a)=x+ref := by omega
  have hy : y-a-(ref-a)=y-ref := by omega
  simp only [hx,hy]

theorem matched_sum_cancels_reference (x y ref : Int) :
    (received x y ref).1 + (received x y ref).2 = x+y := by
  unfold received
  omega

theorem physical_difference_changes (x y a : Int) :
    (x+a)-(y-a) = (x-y)+2*a := by omega

theorem crossed_observation_offset (x y refX refY : Int) :
    (x+refX)+(y-refY) = x+y+(refX-refY) := by omega

theorem crossed_target_gauge (x y a b : Int) :
    (x+a)+(y-b) = x+y+(a-b) := by omega

theorem reference_difference_recovers_cross (x y refX refY : Int) :
    ((x+refX)+(y-refY))-(refX-refY)=x+y := by omega

theorem doubled_reference_recovers_late (x y ref : Int) :
    ((x+ref)-(y-ref))-2*ref = x-y := by omega

def reciprocalObserved (h g : Int) : Int × Int := (h*g, h*g)

theorem reciprocal_sign_alias (h g : Int) :
    reciprocalObserved (-h) (-g) = reciprocalObserved h g := by
  simp only [reciprocalObserved, Int.neg_mul_neg]

theorem reciprocal_sign_keeps_two_way (h : Int) : (-h)*(-h) = h*h := by
  exact Int.neg_mul_neg _ _

theorem reciprocal_sign_changes_cross (h h' : Int) : (-h)*h' = -(h*h') :=
  Int.neg_mul _ _

theorem two_distinct_truths_no_same_exact_prediction (predict : R → Int) (raw : R)
    (truth truth' : Int) (distinct : truth ≠ truth') :
    ¬(predict raw = truth ∧ predict raw = truth') := by
  intro ok
  exact distinct (ok.1.symm.trans ok.2)

end MCPDGauge

#print axioms MCPDGauge.observed_pair_invariant
#print axioms MCPDGauge.wrapped_observed_pair_invariant
#print axioms MCPDGauge.matched_sum_cancels_reference
#print axioms MCPDGauge.physical_difference_changes
#print axioms MCPDGauge.crossed_observation_offset
#print axioms MCPDGauge.crossed_target_gauge
#print axioms MCPDGauge.reference_difference_recovers_cross
#print axioms MCPDGauge.doubled_reference_recovers_late
#print axioms MCPDGauge.reciprocal_sign_alias
#print axioms MCPDGauge.reciprocal_sign_keeps_two_way
#print axioms MCPDGauge.reciprocal_sign_changes_cross
#print axioms MCPDGauge.two_distinct_truths_no_same_exact_prediction

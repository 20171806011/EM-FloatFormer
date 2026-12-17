import Std

namespace Prescored

def sign (x : Nat) (i : Nat) : Int := if x / 2^i % 2 = 1 then 1 else -1

def posterior (u v : Int) (a b c d : Int) : Int :=
   3*a+b+4*(c+d)+u*a*b*c+v*a*b*d

def mass (u v : Int) (x : Nat) : Int :=
   32+sign x 0 * posterior u v (sign x 1) (sign x 2) (sign x 3) (sign x 4)

theorem strict_full_support :
    ∀ t : Fin 32, 0<mass 4 (-4) t.val ∧ 0<mass 12 4 t.val ∧
       0<mass (-4) 4 t.val := by decide

theorem unlabelled_complete_table :
    ∀ x : Fin 16, mass 4 (-4) (2*x.val)+mass 4 (-4) (2*x.val+1)=64 ∧
       mass 12 4 (2*x.val)+mass 12 4 (2*x.val+1)=64 ∧
       mass (-4) 4 (2*x.val)+mass (-4) 4 (2*x.val+1)=64 := by decide

def project (u v : Int) (mask row : Nat) : Int :=
   ((List.finRange 32).map (fun val =>
      if val.val &&& mask = row then mass u v val.val else 0)).sum

def allPairMasks (x : Fin 6) : Nat := [7,11,19,13,21,25][x.val]!

set_option maxRecDepth 4096 in
theorem truth_and_every_two_reports_agree :
    ∀ (mask : Fin 6) (row : Fin 32),
      project 4 (-4) (allPairMasks mask) row.val =
      project 12 4 (allPairMasks mask) row.val ∧
      project 4 (-4) (allPairMasks mask) row.val =
      project (-4) 4 (allPairMasks mask) row.val := by decide

theorem full_disagreement_truth_cannot_separate :
    ∀ t : Fin 32, sign t.val 3 ≠ sign t.val 4 →
      mass 4 (-4) t.val=mass 12 4 t.val := by decide

theorem full_agreement_truth_cannot_separate :
    ∀ t : Fin 32, sign t.val 3 = sign t.val 4 →
      mass 4 (-4) t.val=mass (-4) 4 t.val := by decide

theorem conditional_average_over_unseen_window (u v a b c : Int) :
    posterior u v a b c 1 + posterior u v a b c (-1) =
       (3*a+b+4*c+u*a*b*c)+(3*a+b+4*c+u*a*b*c) := by
  simp only [posterior,Int.add_mul,Int.mul_add,Int.mul_one,Int.mul_neg,
    Int.mul_sub,Int.neg_mul]
  omega

def mag (x : Int) : Int := max x (-x)

theorem bayes_two_sign_value (d v : Int) (hd : 0≤d) :
    mag (d+v)+mag (d-v)=max d (mag v)+max d (mag v) := by
  simp only [mag,Int.max_def]
  repeat first | split | omega

theorem frozen_vs_recalibrated_rank (s d : Int) :
    (s+d)*(s+d)-(s-d)*(s-d)=s*d+s*d+s*d+s*d := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm]
  omega

theorem exact_disputed_prefix_reversal :
    mag (4-4)<2 ∧ 2<mag (4-(-4)) ∧
       2<mag (4-12) ∧ mag (4-4)<2 ∧
       (4 : Int)-12<0 ∧ 0<(4 : Int)-(-4) := by decide

#print axioms strict_full_support
#print axioms unlabelled_complete_table
#print axioms truth_and_every_two_reports_agree
#print axioms full_disagreement_truth_cannot_separate
#print axioms full_agreement_truth_cannot_separate
#print axioms conditional_average_over_unseen_window
#print axioms bayes_two_sign_value
#print axioms frozen_vs_recalibrated_rank
#print axioms exact_disputed_prefix_reversal

end Prescored

import Std

namespace SelectiveAudit

def sq (x : Int) : Int := x*x

theorem forecast_difference_cancels_parent_square (p a b : Int) :
    sq (p-a)-sq (p-b) = p*(b-a)+p*(b-a)+sq a-sq b := by
  unfold sq
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem support_moment_envelope (lo hi p : Int) (hp : lo ≤ p ∧ p ≤ hi) :
    sq p ≤ (lo+hi)*p-lo*hi := by
  have h : 0 ≤ (p-lo)*(hi-p) := Int.mul_nonneg (by omega) (by omega)
  unfold sq
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h ⊢
  omega

theorem chord_attains_envelope (lo hi mu : Int) :
    (hi-mu)*sq lo+(mu-lo)*sq hi =
      (hi-lo)*((lo+hi)*mu-lo*hi) := by
  unfold sq
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem chord_matches_mean (lo hi mu : Int) :
    (hi-mu)*lo+(mu-lo)*hi = (hi-lo)*mu := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem centered_prior_same_mean (p h : Int) :
    (p+h)+(p-h)=p+p := by omega

theorem centered_prior_distinct_moment (p h : Int) :
    sq (p+h)+sq (p-h) = sq p+sq p+sq h+sq h := by
  unfold sq
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

def pairCounts (n p : Int) : Int × Int × Int × Int :=
    ((n-p)*(n-p), (n-p)*p, p*(n-p), p*p)

theorem pair_agreement_moment (n p : Int) :
    (pairCounts n p).1 + (pairCounts n p).2.2.2 =
      sq n-(n*p+n*p)+(sq p+sq p) := by
  simp only [pairCounts, sq, Int.sub_mul, Int.mul_sub, Int.add_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem identifies_candidate_cancellation
    (a b M H qA qB : Int) :
    (a*M+b*H+a*qA+b*qB)-(a*H+b*M+a*qA+b*qB) = (a-b)*(M-H) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem positive_weight_extremes (w lo hi x : Int) (hw : 0 ≤ w)
    (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    w*lo ≤ w*x ∧ w*x ≤ w*hi :=
  ⟨Int.mul_le_mul_of_nonneg_left hxlo hw, Int.mul_le_mul_of_nonneg_left hxhi hw⟩

theorem negative_weight_extremes (w lo hi x : Int) (hw : w ≤ 0)
    (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    w*hi ≤ w*x ∧ w*x ≤ w*lo := by
  have h := positive_weight_extremes (-w) lo hi x (by omega) hxlo hxhi
  simp only [Int.neg_mul] at h
  omega

theorem equal_single_report_different_pair_table :
    (1+3 : Int) = 2+2 ∧
    (pairCounts 4 1).2.2.2+(pairCounts 4 3).2.2.2 ≠
    (pairCounts 4 2).2.2.2+(pairCounts 4 2).2.2.2 := by decide

end SelectiveAudit

#print axioms SelectiveAudit.forecast_difference_cancels_parent_square
#print axioms SelectiveAudit.support_moment_envelope
#print axioms SelectiveAudit.chord_attains_envelope
#print axioms SelectiveAudit.chord_matches_mean
#print axioms SelectiveAudit.centered_prior_same_mean
#print axioms SelectiveAudit.centered_prior_distinct_moment
#print axioms SelectiveAudit.pair_agreement_moment
#print axioms SelectiveAudit.identifies_candidate_cancellation
#print axioms SelectiveAudit.positive_weight_extremes
#print axioms SelectiveAudit.negative_weight_extremes
#print axioms SelectiveAudit.equal_single_report_different_pair_table

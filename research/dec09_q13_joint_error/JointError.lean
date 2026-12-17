import Std

namespace JointError

def reports (delta bias err1 err2 : Int) : Int × Int :=
  (delta+bias+err1, delta+2*bias+err2)

def radius (bound x : Int) : Prop := -bound ≤ x ∧ x ≤ bound

theorem true_same_midpoint_telescopes (a b c ea eb ec : Int) :
    ((b+eb)-(a+ea))+((c+ec)-(b+eb)) = (c-a)+(ec-ea) := by omega

theorem different_read_identity_contributes (a b c ea ebLeft ebRight ec : Int) :
    ((b+ebLeft)-(a+ea))+((c+ec)-(b+ebRight)) =
      (c-a)+(ec-ea)+(ebLeft-ebRight) := by omega

theorem same_report_does_not_add_constraints (a b : Int) :
    (a=b ∧ a=b) ↔ a=b := ⟨And.left, fun h => ⟨h,h⟩⟩

theorem two_route_signed (delta theta e1 e2 : Int) :
    2*(reports delta theta e1 e2).1-(reports delta theta e1 e2).2 =
      delta+2*e1-e2 := by unfold reports; omega

theorem first_route_upper (delta theta e1 e2 B e : Int)
    (hθ : radius B theta) (h1 : radius e e1) :
    radius (B+e) ((reports delta theta e1 e2).1-delta) := by
  unfold reports radius at *
  constructor <;> omega

theorem signed_route_upper (delta theta e1 e2 e : Int)
    (h1 : radius e e1) (h2 : radius e e2) :
    radius (3*e) (2*(reports delta theta e1 e2).1-(reports delta theta e1 e2).2-delta) := by
  rw [two_route_signed]
  unfold radius at *
  constructor <;> omega

theorem low_bias_matching_witness (B e : Int) (hB : 0 ≤ B) (h : B ≤ 2*e) :
    reports (B+e) (-B) (-e) (B-e) = (0,0) ∧
    radius B (-B) ∧ radius e (-e) ∧ radius e (B-e) := by
  unfold reports radius
  constructor
  · congr 1 <;> omega
  · omega

theorem high_bias_matching_witness (B e : Int) (he : 0 ≤ e) (h : 2*e ≤ B) :
    reports (3*e) (-2*e) (-e) e = (0,0) ∧
    radius B (-2*e) ∧ radius e (-e) ∧ radius e e := by
  unfold reports radius
  constructor
  · congr 1 <;> omega
  · omega

theorem sign_reversed_report_witness (delta theta e1 e2 : Int)
    (h : reports delta theta e1 e2 = (0,0)) :
    reports (-delta) (-theta) (-e1) (-e2) = (0,0) := by
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  unfold reports at a b ⊢
  congr 1 <;> omega

theorem opposite_truths_force_radius (d z q : Int) (hdq : q < d) :
    ¬(radius q (z-d) ∧ radius q (z+d)) := by unfold radius; omega

theorem blind_noise_relabeling (a b th1 th2 shift1 shift2 : Int) :
    (a+th1,b+th2) = ((a+shift1)+(th1-shift1),(b+shift2)+(th2-shift2)) := by
  congr 1 <;> omega

theorem equal_joint_report_specialization (a b : Int) :
    (a+b,a-b) = (b+a,-b+a) := by congr 1 <;> omega

theorem an_invariant_sham_recovers_control (delta theta : Int) :
    (delta+theta)-theta = delta := by omega

theorem two_path_closure_observes_bias (delta theta : Int) :
    (reports delta theta 0 0).2-(reports delta theta 0 0).1 = theta := by
  unfold reports; omega

end JointError

#print axioms JointError.true_same_midpoint_telescopes
#print axioms JointError.different_read_identity_contributes
#print axioms JointError.same_report_does_not_add_constraints
#print axioms JointError.two_route_signed
#print axioms JointError.first_route_upper
#print axioms JointError.signed_route_upper
#print axioms JointError.low_bias_matching_witness
#print axioms JointError.high_bias_matching_witness
#print axioms JointError.sign_reversed_report_witness
#print axioms JointError.opposite_truths_force_radius
#print axioms JointError.blind_noise_relabeling
#print axioms JointError.equal_joint_report_specialization
#print axioms JointError.an_invariant_sham_recovers_control
#print axioms JointError.two_path_closure_observes_bias

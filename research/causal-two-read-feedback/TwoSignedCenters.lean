import TwoShares

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section SignedCenter

variable {J : Type} [Fintype J]
variable {I M K L : Type}

structure Partners (J : Type) [Fintype J] (M K : Type) where
  point : K → Plane J
  mark : K → Bool
  pick : M → Bool → K

def splitBill (t : Facing J) (P : Partners J M K) (m : M) :=
  fair fun r => 9*‖t.v-P.point (P.pick m r)‖^2

def pairedFit (online : Bool) (W : List I → Facing J) (M K : Type) (E : ℝ) :=
  ∃ (f : List I → M) (P : Partners J M K),writes online f ∧
    ∀ w,(∀ r,P.mark (P.pick (f w) r)=r) ∧ splitBill (W w) P (f w)≤E

def toPartners (B : BallTables J M K L) : Partners J M K :=
  ⟨fun j => (B.slot j).x,fun j => (B.slot j).sign,B.pick⟩

theorem paired_required {W : List I → Facing J} {online : Bool} {E : ℝ}
    (hE : E≤1/4) (h : bladeFits online W M K L E) :
    pairedFit online W M K E := by
  obtain ⟨f,B,hf,hb⟩ := (exact_vector_budgets _ _ _ _ _ hE).mp h
  refine ⟨f,toPartners B,hf,fun w => ⟨fun r => ((hb w).1 r).1,?_⟩⟩
  refine le_trans (fair_mono ?_) (hb w).2
  intro r
  change 9*‖(W w).v-(laneSlot B (f w) r).x‖^2≤socketBill (W w) (laneSlot B (f w) r)
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

def separateEnds (P : Partners J M K) : BallTables J M K (K × Bool) where
  slot j := centerSocket (P.mark j) (P.point j)
  pick := P.pick
  last := Prod.mk
  book l := (P.mark l.1,l.2,√(16+9*‖P.point l.1‖^2))

theorem paired_suffices {W : List I → Facing J} {online : Bool} {E : ℝ}
    (h : pairedFit online W M K E) :
    bladeFits online W M K (K × Bool) E := by
  obtain ⟨f,P,hf,hp⟩ := h
  apply deploy_balls
  refine ⟨f,separateEnds P,hf,fun w => ⟨fun r => ?_,?_⟩⟩
  · simp [separateEnds,laneSlot,centerSocket,(hp w).1 r]
  simp only [ballBill,laneSlot,separateEnds,center_exact]
  exact (hp w).2

theorem signed_equivalence (online : Bool) (W : List I → Facing J)
    (M K : Type) {E : ℝ} (hE : E≤1/4) :
    bladeFits online W M K (K × Bool) E ↔ pairedFit online W M K E :=
  ⟨paired_required hE,paired_suffices⟩

theorem split_center_cost (P : Partners J M K) (m : M) (t : Facing J) :
    splitBill t P m=
      9*‖t.v-bisector (P.point (P.pick m false)) (P.point (P.pick m true))‖^2+
      9*‖P.point (P.pick m false)-P.point (P.pick m true)‖^2/4 := by
  rw [splitBill,fair]
  linarith only [bisector_identity t.v (P.point (P.pick m false)) (P.point (P.pick m true))]

def partnerLift (P : Partners J M K) (j : K) :=
  liftPlane 4 ((3:ℝ) • P.point j)

theorem partner_distance (P : Partners J M K) (j : K) (t : Facing J) :
    ‖targetPlane t-partnerLift P j‖^2=9*‖t.v-P.point j‖^2 := by
  rw [norm_sub_sq_real,target_sq,partnerLift,targetPlane,lift_sq,lift_inner,
      real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,norm_sub_sq_real,t.norm]
  norm_num
  ring

end SignedCenter

section FourAmplitude

variable {J : Type} [Fintype J]

def fourReach (E : ℝ) := (5+√(25-2*E))/2

theorem four_reach_positive (E : ℝ) : 0<fourReach E := by
  unfold fourReach
  positivity

theorem reach_identity {E : ℝ} (hE : E≤1/4) :
    2*fourReach E*(5-fourReach E)=E := by
  unfold fourReach
  linarith only [sq_sqrt (show 0≤25-2*E by linarith only [hE])]

def unitVector (x : Plane J) := ‖x‖⁻¹ • x

theorem vector_cut {E : ℝ} (hE : E≤1/4) (t : Facing J) (x : Plane (Option J))
    (h : ‖targetPlane t-x‖^2≤2*E) :
    2*fourReach E*(5-⟪targetPlane t,unitVector x⟫_ℝ)≤‖targetPlane t-x‖^2 := by
  let q := ⟪targetPlane t,unitVector x⟫_ℝ
  have he : ⟪targetPlane t,x⟫_ℝ=‖x‖*q := by
    unfold q unitVector
    rw [←real_inner_smul_right,(norm_unit_scale (x:=x) le_rfl).2]
  have hq : 0≤q := by
    rw [norm_sub_sq_real,target_sq] at h
    by_contra! hn
    linarith only [h,hE,he,mul_nonpos_of_nonneg_of_nonpos (norm_nonneg x) hn.le,sq_nonneg ‖x‖]
  have ht : q≤5 := by
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [target_plane_norm]
    exact mul_le_of_le_one_right (by norm_num) (price_direction x).1
  have hw : 25-q^2≤‖targetPlane t-x‖^2 := by
    rw [norm_sub_sq_real,target_sq]
    linarith only [he,sq_nonneg (‖x‖-q)]
  have hb : √(25-2*E)≤q := by
    rw [←sq_le_sq₀ (sqrt_nonneg _) hq,sq_sqrt (by linarith only [hE])]
    linarith only [h,hw]
  change 2*fourReach E*(5-q)≤_
  unfold fourReach
  linarith only [hw,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht)]

theorem reach_fee {E : ℝ} (hE : E≤1/4) (t : Facing J) (x : Plane (Option J))
    (h : ‖targetPlane t-x‖^2≤2*E) :
    25+fourReach E^2-2*⟪targetPlane t,fourReach E • unitVector x⟫_ℝ≤
      ‖targetPlane t-x‖^2+(5-fourReach E)^2 := by
  rw [real_inner_smul_right]
  linarith only [vector_cut hE t x h]

theorem reach_small {E : ℝ} (hE : E≤1/4) : (5-fourReach E)^2≤E^2/98 := by
  have hk : 98≤(2*fourReach E)^2 := by
    have hs : (247:ℝ)/50≤√(25-2*E) := by
      rw [←sq_le_sq₀ (by norm_num : (0:ℝ)≤247/50) (sqrt_nonneg _),
        sq_sqrt (by linarith only [hE])]
      linarith only [hE]
    unfold fourReach
    nlinarith only [hs]
  have hs := congrArg (fun q : ℝ => q^2) (reach_identity hE)
  linarith only [hs,mul_le_mul_of_nonneg_right hk (sq_nonneg (5-fourReach E))]

end FourAmplitude

section RecoverFour

variable {J : Type} [Fintype J]
variable {I M K L : Type}

def polarWires (P : Partners J M K) : Wiring M K (Bool × Bool) where
  pick := P.pick
  tag := P.mark
  last j y := (P.mark j,y)
  key l := l

def polarYard (P : Partners J M K) (E : ℝ) : Yard J K (Bool × Bool) :=
  (fun j => fourReach E • unitVector (partnerLift P j),fun _ => fourReach E)

theorem polar_wired (P : Partners J M K) {m : M} (h : ∀ r,P.mark (P.pick m r)=r) :
    keyed (polarWires P) m := by
  intro r
  simp [polarWires,h r]

theorem polar_cones (P : Partners J M K) (E : ℝ) :
    cones (polarWires P) (polarYard P E) := by
  refine ⟨fun j => ?_,fun _ => (four_reach_positive E).le⟩
  change ‖fourReach E • unitVector (partnerLift P j)‖≤fair (fun _ => fourReach E)
  rw [fair_const,norm_smul,Real.norm_eq_abs,abs_of_pos (four_reach_positive E)]
  exact mul_le_of_le_one_right (four_reach_positive E).le (price_direction _).1

theorem recover_four (t : Facing J) (P : Partners J M K) {m : M} {E : ℝ} (hE : E≤1/4)
    (h : splitBill t P m≤E) :
    coneCost (polarWires P) (polarYard P E) t m≤E+(5-fourReach E)^2 := by
  have he (r : Bool) :
      25+variableCharge (polarWires P) (polarYard P E) t (P.pick m r)≤
        9*‖t.v-P.point (P.pick m r)‖^2+(5-fourReach E)^2 := by
    have hh : ‖targetPlane t-partnerLift P (P.pick m r)‖^2≤2*E := by
      rw [partner_distance]
      exact (fair_control (g:=fun r => 9*‖t.v-P.point (P.pick m r)‖^2)
        (fun _ => by positivity) r).trans (mul_le_mul_of_nonneg_left h (by norm_num))
    have hu := reach_fee hE t _ hh
    rw [partner_distance] at hu
    rw [variableCharge,capAvg]
    change 25+(fair (fun _ => fourReach E^2)-2*⟪targetPlane t,
      fourReach E • unitVector (partnerLift P (P.pick m r))⟫_ℝ)≤_
    rw [fair_const]
    linarith only [hu]
  rw [coneCost,fair]
  change 25+(variableCharge (polarWires P) (polarYard P E) t (P.pick m false)+
    variableCharge (polarWires P) (polarYard P E) t (P.pick m true))/2≤_
  rw [splitBill,fair] at h
  linarith only [he false,he true,h]

theorem four_approx {W : List I → Facing J} {online : Bool} {E : ℝ}
    (hE : E≤1/4) (h : bladeFits online W M K L E) :
    bladeFits online W M K (Bool × Bool) (E+(5-fourReach E)^2) := by
  obtain ⟨f,P,hf,hp⟩ := paired_required hE h
  apply cones_suffice
  exact ⟨f,polarWires P,polarYard P E,hf,fun w => polar_wired P (hp w).1,polar_cones P E,
    fun w => recover_four _ P hE (hp w).2⟩

end RecoverFour

end Feedback

#print axioms Feedback.paired_required
#print axioms Feedback.paired_suffices
#print axioms Feedback.signed_equivalence
#print axioms Feedback.split_center_cost
#print axioms Feedback.partner_distance
#print axioms Feedback.four_reach_positive
#print axioms Feedback.reach_identity
#print axioms Feedback.vector_cut
#print axioms Feedback.reach_fee
#print axioms Feedback.reach_small
#print axioms Feedback.polar_wired
#print axioms Feedback.polar_cones
#print axioms Feedback.recover_four
#print axioms Feedback.four_approx

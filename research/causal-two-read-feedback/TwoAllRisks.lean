import TwoReliability

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section FullLane

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]

def baseW (F : Fog J H) := 16+9*‖fogMean F‖^2

def partW (F : Fog J H) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) :=
  baseW F-‖fogResponse F d b‖^2+
    fair (fun y => ‖(f y).w-sg y • fogResponse F d b‖^2)

theorem base_range (F : Fog J H) : 16≤baseW F ∧ baseW F≤25 := by
  unfold baseW
  constructor
  · linarith only [sq_nonneg ‖fogMean F‖]
  linarith only [(sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (fog_bounded F)]

theorem part_formula (F : Fog J H) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) :
    partW F d b f=
      baseW F+radialMean (widths f)^2+radialSpread (widths f)
        -2*⟪bladePrint f,fogResponse F d b⟫_ℝ := by
  simp only [partW,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,one_mul,real_inner_smul_right,
    bladePrint,real_inner_smul_left,inner_sub_left,widths,radialMean,radialSpread,fair,
    show sg true=1 from rfl,show sg false= -1 from rfl]
  ring

theorem complete_lane (F : Fog J H) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) :
    fogLane F d b f=64*(1-d^2)+UError d f+partW F d b f := by
  rw [fog_expanded,part_formula,←mean_response]
  simp only [print_dual,fog_add,fog_const,fog_scale,fog_dual,baseW]
  ring

theorem fog_response_cap (F : Fog J H) {d : ℝ} (hd : |d|≤1) (b : PanelCmd J) :
    ‖fogResponse F d b‖^2≤baseW F := by
  rw [fogResponse]
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (norm_add_le _ _) |>.trans
  rw [ray_norm,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,fan_norm,
    abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<3)]
  refine (sq_le_sq₀ (by positivity) (by positivity : 0≤4*|b.c|+3*(‖fogMean F‖*‖b.v‖))).mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hd]) (by positivity))) |>.trans ?_
  have he := sq_nonneg (4*‖b.v‖-3*‖fogMean F‖*|b.c|)
  have hc : |b.c|^2+‖b.v‖^2=1 := by rw [sq_abs,b.unit]
  unfold baseW
  linarith only [he,hc,congrArg (fun x => x*‖fogMean F‖^2) hc]

theorem part_nonnegative (F : Fog J H) {d : ℝ} (hd : |d|≤1) (b : PanelCmd J)
    (f : Bool → VectorReply J) : 0≤partW F d b f :=
  add_nonneg (sub_nonneg.mpr (fog_response_cap F hd b)) (le_fair fun _ => sq_nonneg _)

theorem loop_part (F : Fog J H) (d : ℝ) (b : PanelCmd J) {f : Bool → VectorReply J}
    (h : (f true).w=(f false).w) :
    partW F d b f=baseW F+‖(f false).w‖^2 := by
  simp [part_formula,bladePrint,radialMean,radialSpread,widths,fair,h]

theorem part_lower (F : Fog J H) {d : ℝ} (hd : |d|≤1) (b : PanelCmd J)
    (f : Bool → VectorReply J) :
    64*(1-d^2)+UError d f≤fogLane F d b f := by
  rw [complete_lane]
  exact le_add_of_nonneg_right (part_nonnegative F hd b f)

end FullLane

section WeakLane

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]

theorem deficient_cap (F : Fog J H) {d : ℝ} (hd : |d|≤1) (b : PanelCmd J) :
    ‖fogResponse F d b‖^2-((fogResponse F d b) none)^2/2≤25/2 := by
  have hv : |d*⟪fogMean F,b.v⟫_ℝ|≤‖b.v‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (fog_bounded F)))
  have hu : 9*d^2*‖fogMean F‖^2*‖b.v‖^2≤9*‖b.v‖^2 := by
    have he : d^2*‖fogMean F‖^2≤1 := by
      have hs : d^2≤1 := by linarith only [sq_le_sq.mpr (hd.trans (le_abs_self 1))]
      apply (mul_le_of_le_one_left (sq_nonneg _) hs).trans
      linarith only [(sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (fog_bounded F)]
    exact mul_le_mul_of_nonneg_right (by linarith only [he]) (sq_nonneg _)
  have hh := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hv
  rw [sq_abs] at hh
  rw [mean_response_sq]
  change _-(4*b.c+3*d*⟪fogMean F,b.v⟫_ℝ)^2/2≤_
  linarith only [hu,hh,b.unit,sq_nonneg (3*b.c-4*d*⟪fogMean F,b.v⟫_ℝ)]

theorem weak_tip {s a b : ℝ} (h : positiveTag a=positiveTag b) :
    s^2≤(a-s)^2+(b+s)^2 := by
  have he : 0≤a*b := by
    unfold positiveTag at h
    by_cases ha : 0≤a
    · simp only [ha,decide_true,true_eq_decide_iff] at h
      exact mul_nonneg ha h
    simp only [ha,decide_false,false_eq_decide_iff] at h
    exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp ha).le (not_le.mp h).le
  linarith only [he,sq_nonneg (a-b-s)]

theorem weak_w (s : Blade J) {f : Bool → VectorReply J}
    (h : positiveTag ((f true).w none)=positiveTag ((f false).w none)) :
    (s none)^2/2≤fair (fun y => ‖(f y).w-sg y • s‖^2) := by
  have hi (y : Bool) := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
    (plane_bound ((f y).w-sg y • s) none)
  simp only [sq_abs,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at hi
  have hg := hi true
  have hh := hi false
  simp only [show sg true=1 from rfl,show sg false= -1 from rfl,one_mul,neg_mul,sub_neg_eq_add] at hg hh
  simp only [fair,show sg true=1 from rfl,show sg false= -1 from rfl]
  linarith only [weak_tip (s:=s none) h,hg,hh]

theorem weak_lane (F : Fog J H) {d : ℝ} (hd : |d|≤1) (b : PanelCmd J)
    {f : Bool → VectorReply J}
    (h : positiveTag ((f true).w none)=positiveTag ((f false).w none)) :
    baseW F-25/2≤fogLane F d b f := by
  rw [complete_lane,partW]
  linarith only [u_nonnegative d f,deficient_cap F hd b,weak_w (fogResponse F d b) h,
    sq_le_sq.mpr (hd.trans (le_abs_self 1))]

end WeakLane

section ClipLane

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]

def clipRay (w : Blade J) : Blade J := if ‖w‖≤5 then w else (5/‖w‖) • w

theorem clip_norm (w : Blade J) : ‖clipRay w‖≤5 := by
  unfold clipRay
  split
  · assumption
  next h =>
    have hp : 0<‖w‖ := by linarith only [h]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne']

theorem clip_contract {s : Blade J} (hs : ‖s‖≤5) (w : Blade J) :
    ‖clipRay w-s‖^2≤‖w-s‖^2 := by
  unfold clipRay
  split
  · exact le_rfl
  next h =>
    have hp : 0<‖w‖ := by linarith only [h]
    have hh : ⟪w,s⟫_ℝ≤‖w‖*5 :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hs hp.le)
    have he := mul_le_mul_of_nonneg_left hh
      (sub_nonneg.mpr (show (5/‖w‖:ℝ)≤1 by rw [div_le_iff₀ hp];linarith only [h]))
    rw [sub_mul (1:ℝ) _ (‖w‖*5),←mul_assoc (5/‖w‖),div_mul_cancel₀ _ hp.ne'] at he
    rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      div_mul_cancel₀ _ hp.ne',real_inner_smul_left]
    linarith only [he,sq_nonneg (‖w‖-5)]

def clipRow (f : Bool → VectorReply J) (y : Bool) : VectorReply J :=
  ⟨(f y).u,clipRay (f y).w⟩

theorem clip_lane (F : Fog J H) {d : ℝ} (hd : |d|≤1) (b : PanelCmd J)
    (f : Bool → VectorReply J) :
    fogLane F d b (clipRow f)≤fogLane F d b f := by
  rw [complete_lane,complete_lane]
  refine add_le_add le_rfl (add_le_add le_rfl (fair_mono fun y => clip_contract ?_ _))
  rw [norm_smul,Real.norm_eq_abs,sg_abs,one_mul,←sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤5)]
  exact (fog_response_cap F hd b).trans ((base_range F).2.trans (by norm_num))

def nameAmp (w : Blade J) := max 4 ‖clipRay w‖

theorem name_range (w : Blade J) : 4≤nameAmp w ∧ nameAmp w≤5 :=
  ⟨le_max_left _ _,max_le (by norm_num) (clip_norm w)⟩

theorem name_paid (w : Blade J) : nameAmp w^2≤‖clipRay w‖^2+8*(nameAmp w-‖clipRay w‖) := by
  rcases le_total 4 ‖clipRay w‖ with h|h
  · rw [nameAmp,max_eq_right h]
    linarith
  rw [nameAmp,max_eq_left h]
  linarith only [sq_nonneg (4-‖clipRay w‖)]

end ClipLane

section PaidLane

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]

def powerPair (f : Bool → VectorReply J) (y : Bool) := nameAmp (f y).w
def supplement (f : Bool → VectorReply J) :=
  radialMean (powerPair f)-radialMean (widths (clipRow f))

def paidPoint (r : Bool) (b : PanelCmd J) (f : Bool → VectorReply J) :=
  liftPlane (anchorAmp b (clipRow f)+supplement f) (sg r • imprint b (clipRow f))

theorem supplement_pos (f : Bool → VectorReply J) : 0≤supplement f :=
  sub_nonneg.mpr (fair_mono fun _ => le_max_right _ _)

theorem supplement_sq (f : Bool → VectorReply J) :
    fair (fun y => powerPair f y^2)≤
      radialMean (widths (clipRow f))^2+radialSpread (widths (clipRow f))+8*supplement f := by
  rw [←sq_mean]
  simp only [powerPair,supplement,radialMean,widths,clipRow,fair]
  linarith only [name_paid (f true).w,name_paid (f false).w]

theorem paid_bounds (f : Bool → VectorReply J) :
    4≤radialMean (powerPair f) ∧ radialMean (powerPair f)≤5 :=
  ⟨le_fair fun y => (name_range (f y).w).1,fair_le fun y => (name_range (f y).w).2⟩

theorem paid_norm (r : Bool) (b : PanelCmd J) (f : Bool → VectorReply J) :
    ‖paidPoint r b f‖≤radialMean (powerPair f) := by
  have he : anchorAmp b (clipRow f)≤radialMean (widths (clipRow f)) := by
    rw [←sq_le_sq₀ (show 0≤anchorAmp b (clipRow f) from sqrt_nonneg _) (mean_pos _)]
    linarith only [anchor_sum b (clipRow f),sq_nonneg ‖imprint b (clipRow f)‖]
  have hp : 0≤radialMean (powerPair f) := le_trans (by norm_num) (paid_bounds f).1
  rw [←sq_le_sq₀ (norm_nonneg _) hp,paidPoint,lift_sq,norm_smul,Real.norm_eq_abs,sg_abs,one_mul]
  have hh := mul_le_mul_of_nonneg_right he (supplement_pos f)
  rw [supplement] at hh ⊢
  linarith only [anchor_sum b (clipRow f),hh]

theorem paid_charge (F : Fog J H) {d : ℝ} (hd : |d|≤1) {r : Bool} (hr : d=sg r*|d|)
    (b : PanelCmd J) (f : Bool → VectorReply J) :
    baseW F+fair (fun y => powerPair f y^2)-2*⟪flatLift (fogMean F),paidPoint r b f⟫_ℝ≤
      fogLane F d b f := by
  have he : |⟪fogMean F,imprint b (clipRow f)⟫_ℝ|≤8 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (fog_bounded F)).trans ((imprint_small _ _).trans ((fair_le fun y =>
        clip_norm (f y).w).trans (by norm_num))))
  refine le_trans ?_ (clip_lane F hd b f)
  rw [fog_expanded,baseW,flatLift,paidPoint,lift_inner,real_inner_smul_left,real_inner_smul_right]
  linarith only [supplement_sq f,u_nonnegative d (clipRow f),sign_debit hd hr he,
    anchor_covers b (clipRow f)]

end PaidLane

section SideParts

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def gateAt (D : VectorTables J M K L) (m : M) (r : Bool) :=
  D.hand m (toPhysical (D.first m) r)

def exitAt (D : VectorTables J M K L) (m : M) (r y : Bool) :=
  D.save (gateAt D m r) y

def uTag (D : VectorTables J M K L) (l : L) := positiveTag (D.decode l).u
def wTag (D : VectorTables J M K L) (l : L) := positiveTag ((D.decode l).w none)
def uniformU (D : VectorTables J M K L) (m : M) := ∀ r y,uTag D (exitAt D m r y)=r

def sideD (D : VectorTables J M K L) (m : M) (r : Bool) := sg r*|(D.first m).x|

def sideU (D : VectorTables J M K L) (m : M) (r : Bool) :=
  UError (sideD D m r) (vectorPair D (gateAt D m r))

def sideW (F : Fog J H) (D : VectorTables J M K L) (m : M) (r : Bool) :=
  partW F (sideD D m r) (D.second (gateAt D m r)) (vectorPair D (gateAt D m r))

def sideBill (F : Fog J H) (D : VectorTables J M K L) (m : M) (r : Bool) :=
  fogLane F (sideD D m r) (D.second (gateAt D m r)) (vectorPair D (gateAt D m r))

theorem side_abs (D : VectorTables J M K L) (m : M) (r : Bool) :
    |sideD D m r|=|(D.first m).x| := by rw [sideD,abs_mul,sg_abs,one_mul,abs_abs]

theorem side_oriented (D : VectorTables J M K L) (m : M) (r : Bool) :
    sideD D m r=sg r*|sideD D m r| := by rw [side_abs];rfl

theorem side_cap (D : VectorTables J M K L) (m : M) (r : Bool) :
    |sideD D m r|≤1 := by rw [side_abs]; exact abs_le.mpr (direction_bound _).1

theorem side_formula (F : Fog J H) (D : VectorTables J M K L) (m : M) (r : Bool) :
    sideBill F D m r=64*(1-(D.first m).x^2)+sideU D m r+sideW F D m r := by
  have he : sideD D m r^2=(D.first m).x^2 := by rw [sideD,mul_pow,sg_sq,sq_abs,one_mul]
  rw [sideBill,complete_lane,he];rfl

theorem side_risk (F : Fog J H) (D : VectorTables J M K L) (m : M) :
    fogCost F (vectorRow D m)=fair (sideBill F D m) := by
  rw [fog_decomposition,←physical_average (D.first m)]
  refine congrArg fair (funext fun r => ?_)
  have he : sg (toPhysical (D.first m) r)*(D.first m).x=sideD D m r := by
    rw [physical_sign,abs_mul,sg_abs,one_mul];rfl
  simp only [fogSlice,vectorRow,he,sideBill,gateAt]

theorem sum_risk (F : Fog J H) (D : VectorTables J M K L) (m : M) :
    fogCost F (vectorRow D m)=64*(1-(D.first m).x^2)+fair (sideU D m)+fair (sideW F D m) := by
  simp only [side_risk,side_formula,fair]
  ring

theorem w_nonneg (F : Fog J H) (D : VectorTables J M K L) (m : M) (r : Bool) :
    0≤sideW F D m r := part_nonnegative _ (side_cap _ _ _) _ _

theorem side_loop (F : Fog J H) {D : VectorTables J M K L} {m : M} {r : Bool}
    (h : exitAt D m r true=exitAt D m r false) : baseW F≤sideW F D m r := by
  have he : (vectorPair D (gateAt D m r) true).w=(vectorPair D (gateAt D m r) false).w :=
    congrArg (fun l => (D.decode l).w) h
  rw [sideW,loop_part _ _ _ he]
  exact le_add_of_nonneg_right (sq_nonneg _)

end SideParts

section ForcedSigns

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

theorem missing_sideW (F : Fog J H) (D : VectorTables J M K L) (m : M) :
    fair (sideW F D m)≤fogCost F (vectorRow D m) := by
  have hu : 0≤fair (sideU D m) := le_fair fun _ => u_nonnegative _ _
  rw [sum_risk]
  have he := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (side_cap D m true)
  rw [side_abs,sq_abs] at he
  linarith only [hu,he]

theorem error_pair (D : VectorTables J M K L) (m : M) (r y : Bool) :
    ((D.decode (exitAt D m r y)).u-8*sideD D m r)^2≤2*sideU D m r :=
  fair_control (g:=fun s => ((D.decode (exitAt D m r s)).u-8*sideD D m r)^2)
    (fun _ => sq_nonneg _) _

theorem forced_u (F : Fog J H) {D : VectorTables J M K L} {m : M}
    (h : fogCost F (vectorRow D m)<16+fair (sideW F D m)) : uniformU D m := by
  intro r y
  apply positive_exact
  by_contra! hn
  have ha := side_cap D m r
  rw [side_abs] at ha
  have hw := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr ha
  rw [sq_abs] at hw
  have he := error_pair D m r y
  have hh := fair_control (g:=sideU D m) (fun _ => u_nonnegative _ _) r
  have hd := mul_nonpos_of_nonpos_of_nonneg hn (abs_nonneg (D.first m).x)
  have hg : sideD D m r^2=(D.first m).x^2 := by rw [sideD,mul_pow,sg_sq,sq_abs,one_mul]
  rw [sum_risk] at h
  have hm : (D.decode (exitAt D m r y)).u*sideD D m r≤0 := by
    rw [sideD,←mul_assoc]
    exact hd
  linarith only [h,hw,he,hh,hg,hm,sq_nonneg (D.decode (exitAt D m r y)).u]

theorem split_needed (F : Fog J H) {D : VectorTables J M K L} {m : M}
    (h : fogCost F (vectorRow D m)<32) (y y' : Bool) :
    exitAt D m true y≠exitAt D m false y' := by
  intro he
  have hh := error_pair D m true y
  rw [he,sideD,show sg true=1 from rfl,one_mul] at hh
  have hu := error_pair D m false y'
  rw [sideD,show sg false= -1 from rfl,neg_one_mul] at hu
  have ha := side_cap D m false
  rw [side_abs] at ha
  have hw := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr ha
  have hc : 0≤fair (sideW F D m) := le_fair (w_nonneg F D m)
  rw [sum_risk,fair] at h
  linarith only [h,hw,hh,hu,hc,sq_abs (D.first m).x,sq_nonneg (D.decode (exitAt D m false y')).u]

theorem no_loop_better (F : Fog J H) {D : VectorTables J M K L} {m : M}
    (h : fogCost F (vectorRow D m)<9*‖fogMean F‖^2) (r : Bool) :
    exitAt D m r true≠exitAt D m r false := by
  intro he
  have hh := (side_loop F he).trans
    ((fair_control (w_nonneg F D m) r).trans (mul_le_mul_of_nonneg_left
      (missing_sideW F D m) (by norm_num)))
  have hb := (base_range F).2
  unfold baseW at hb hh
  linarith only [h,hh,hb]

end ForcedSigns

end Feedback

#print axioms Feedback.base_range
#print axioms Feedback.part_formula
#print axioms Feedback.complete_lane
#print axioms Feedback.fog_response_cap
#print axioms Feedback.part_nonnegative
#print axioms Feedback.loop_part
#print axioms Feedback.part_lower
#print axioms Feedback.deficient_cap
#print axioms Feedback.weak_tip
#print axioms Feedback.weak_w
#print axioms Feedback.weak_lane
#print axioms Feedback.clip_norm
#print axioms Feedback.clip_contract
#print axioms Feedback.clip_lane
#print axioms Feedback.name_range
#print axioms Feedback.name_paid
#print axioms Feedback.supplement_pos
#print axioms Feedback.supplement_sq
#print axioms Feedback.paid_bounds
#print axioms Feedback.paid_norm
#print axioms Feedback.paid_charge
#print axioms Feedback.side_abs
#print axioms Feedback.side_oriented
#print axioms Feedback.side_cap
#print axioms Feedback.side_formula
#print axioms Feedback.side_risk
#print axioms Feedback.sum_risk
#print axioms Feedback.w_nonneg
#print axioms Feedback.side_loop
#print axioms Feedback.missing_sideW
#print axioms Feedback.error_pair
#print axioms Feedback.forced_u
#print axioms Feedback.split_needed
#print axioms Feedback.no_loop_better

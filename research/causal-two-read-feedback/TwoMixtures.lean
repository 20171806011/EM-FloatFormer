import TwoIdentification

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Fog

/-- The latent direction is drawn after stopping. Both the controller
and the full-history comparator know only the conditional distribution. -/
structure Fog (J H : Type) [Fintype J] [Fintype H] where
  law : H → ℝ
  pmf : distribution law
  pole : H → Facing J

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]

def fogAvg (F : Fog J H) (f : H → ℝ) := ∑ h,F.law h*f h

def fogMean (F : Fog J H) : Plane J := ∑ h,F.law h • (F.pole h).v

def fogOffset (F : Fog J H) := 9*(1-‖fogMean F‖^2)

def fogRisk (F : Fog J H) (T : VectorTest J) := fogAvg F fun h => bladeRisk (F.pole h) T
def fogRef (F : Fog J H) := bladeRef J+fogOffset F/8192
def fogCost (F : Fog J H) (T : VectorTest J) := 8192*(fogRisk F T-fogRef F)

theorem fog_const (F : Fog J H) (c : ℝ) : fogAvg F (fun _ => c)=c := by
  rw [fogAvg,←Finset.sum_mul,F.pmf.2,one_mul]

theorem fog_add (F : Fog J H) (f g : H → ℝ) :
    fogAvg F (fun h => f h+g h)=fogAvg F f+fogAvg F g := by
  simp only [fogAvg,mul_add,Finset.sum_add_distrib]

theorem fog_sub (F : Fog J H) (f g : H → ℝ) :
    fogAvg F (fun h => f h-g h)=fogAvg F f-fogAvg F g := by
  simp only [fogAvg,mul_sub,Finset.sum_sub_distrib]

theorem fog_scale (F : Fog J H) (c : ℝ) (f : H → ℝ) :
    fogAvg F (fun h => c*f h)=c*fogAvg F f := by
  rw [fogAvg,fogAvg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem fog_mono (F : Fog J H) {f g : H → ℝ}
    (h : ∀ i,f i≤g i) : fogAvg F f≤fogAvg F g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (F.pmf.1 i)

theorem fog_swap (F : Fog J H) (f : H → Bool → ℝ) :
    fogAvg F (fun h => fair (f h))=fair (fun z => fogAvg F (fun h => f h z)) := by
  simp only [fair,fogAvg,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib]

theorem fog_dual (F : Fog J H) (v : Plane J) :
    fogAvg F (fun h => ⟪(F.pole h).v,v⟫_ℝ)=⟪fogMean F,v⟫_ℝ := by
  simp only [fogMean,fogAvg,sum_inner,real_inner_smul_left]

theorem fog_bounded (F : Fog J H) : ‖fogMean F‖≤1 := by
  rw [fogMean]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) F.pmf.2.le)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (F.pmf.1 i),Facing.norm,mul_one]

theorem fogOffset_nonneg (F : Fog J H) : 0≤fogOffset F := by
  unfold fogOffset
  linarith only [(sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (fog_bounded F)]

theorem fog_cost_formula (F : Fog J H) (T : VectorTest J) :
    fogCost F T=fogAvg F (fun h => bladeCost (F.pole h) T)-fogOffset F := by
  rw [fogCost,fogRisk,fogRef]
  simp only [bladeCost,fog_scale,fog_sub,fog_const]
  ring

theorem fog_variance (F : Fog J H) (x : Plane J) :
    fogAvg F (fun h => 9*‖(F.pole h).v-x‖^2)=9*‖fogMean F-x‖^2+fogOffset F := by
  rw [fog_scale]
  simp only [norm_sub_sq_real,Facing.norm,fog_add,fog_sub,fog_scale,fog_dual,fog_const,fogOffset]
  ring

end Fog

section FogOpt

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]

theorem fog_row (F : Fog J H) (T : VectorTest J) :
    9*‖fogMean F-rowBall T‖^2≤fogCost F T := by
  rw [fog_cost_formula,le_sub_iff_add_le,←fog_variance]
  exact fog_mono F (fun _ => row_lower _ _)

theorem fog_center (F : Fog J H) (x : Plane J) :
    fogCost F (vectorCenterTest x)=9*‖fogMean F-x‖^2 := by
  simp only [fog_cost_formula,center_cost,fog_variance,add_sub_cancel_right]

theorem fog_reference (F : Fog J H) :
    fogRisk F (vectorCenterTest (fogMean F))=fogRef F ∧
      ∀ T : VectorTest J,fogRef F≤fogRisk F T := by
  have he := fog_center F (fogMean F)
  rw [sub_self,norm_zero,fogCost] at he
  refine ⟨by linarith only [he],fun T => ?_⟩
  have hg := fog_row F T
  unfold fogCost at hg
  linarith only [hg,sq_nonneg ‖fogMean F-rowBall T‖]

theorem fog_static_floor (F : Fog J H) (a : Direction) (b : PanelCmd J)
    (f : Bool → Bool → VectorReply J) :
    9*‖fogMean F‖^2≤fogCost F (fixedVector a b f) := by
  have he := fog_mono F (fun i => static_lost (F.pole i) a b f)
  rw [fog_const] at he
  rw [fog_cost_formula,fogOffset]
  linarith only [he]

theorem static_answer_common (t u : Facing J) :
    fixedAnswer t axis (staticPanel J)=fixedAnswer u axis (staticPanel J) := by
  funext z y
  have hh (v : Facing J) : fan v.v (staticPanel J).v=0 := by
    rw [←norm_eq_zero,fan_norm,staticPanel]
    simp
  simp only [fixedAnswer,response,hh]

theorem fog_static_reached (F : Fog J H) (u : Facing J) :
    fogCost F (fixedVector axis (staticPanel J) (fixedAnswer u axis (staticPanel J)))=
      9*‖fogMean F‖^2 := by
  rw [fog_cost_formula]
  have he (i : H) :
      bladeCost (F.pole i) (fixedVector axis (staticPanel J) (fixedAnswer u axis (staticPanel J)))=9 := by
    rw [static_answer_common u (F.pole i),static_reached]
  simp only [he,fog_const,fogOffset]
  ring

def flatBill (x : Plane J) (s : Socket J) :=
  9*‖x-s.x‖^2+(s.a-4)^2+radialSpread s.p

theorem fog_socket (F : Fog J H) (s : Socket J) :
    fogAvg F (fun i => socketBill (F.pole i) s)=flatBill (fogMean F) s+fogOffset F := by
  simp only [socketBill,fog_add,fog_const,fog_variance,flatBill]
  ring

theorem fog_ball_exact {M K L : Type} (F : Fog J H) (B : BallTables J M K L)
    {m : M} (h : ballWired B m) :
    fogCost F (vectorRow (useBalls B) m)=fair (fun r => flatBill (fogMean F) (laneSlot B m r)) := by
  simp only [fog_cost_formula,ball_exact _ _ h,ballBill,fog_swap,fog_socket]
  unfold fair
  ring

end FogOpt

section FogLane

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]

def fogLane (F : Fog J H) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) :=
  fogAvg F (fun i => bladeLane (F.pole i) d b f)-fogOffset F

def fogSlice (F : Fog J H) (T : VectorTest J) (z : Bool) :=
  fogLane F (sg z*T.first.x) (T.second z) (T.out z)

theorem fog_decomposition (F : Fog J H) (T : VectorTest J) :
    fogCost F T=fair (fogSlice F T) := by
  simp only [fog_cost_formula,blade_decomposition,fog_swap]
  unfold fair fogSlice fogLane bladeSlice
  ring

def UError (d : ℝ) (f : Bool → VectorReply J) :=
  fair fun y => ((f y).u-8*d)^2

theorem u_nonnegative (d : ℝ) (f : Bool → VectorReply J) : 0≤UError d f :=
  le_fair fun _ => sq_nonneg _

theorem flat_formula (x : Plane J) (b : PanelCmd J) (f : Bool → VectorReply J) (q : ℝ) :
    9*‖x-shadowPoint b f q‖^2+(anchorAmp b f-4)^2+radialSpread (widths f)=
    16+9*‖x‖^2+radialMean (widths f)^2+radialSpread (widths f)-8*anchorAmp b f
      -6*q*⟪x,imprint b f⟫_ℝ-(1-q^2)*‖imprint b f‖^2 := by
  rw [norm_sub_sq_real,
    show ⟪x,shadowPoint b f q⟫_ℝ=(q/3)*⟪x,imprint b f⟫_ℝ from real_inner_smul_right _ _ _]
  linarith only [shadow_sq b f q,anchor_sum b f]

theorem fog_expanded (F : Fog J H) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) :
    fogLane F d b f=
    80+9*‖fogMean F‖^2-64*d^2+UError d f+radialMean (widths f)^2+radialSpread (widths f)
      -8*b.c*bladePrint f none-6*d*⟪fogMean F,imprint b f⟫_ℝ := by
  simp only [fogLane,imprint_average,fog_sub,fog_const,fog_scale,fog_dual,UError,fogOffset]
  ring

theorem fog_gap (F : Fog J H) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) :
    fogLane F d b f=
      64*(1-d^2)+UError d f+(1-d^2)*‖imprint b f‖^2+
      8*(anchorAmp b f-b.c*bladePrint f none)+
      9*‖fogMean F-shadowPoint b f d‖^2+(anchorAmp b f-4)^2+radialSpread (widths f) := by
  rw [fog_expanded]
  linarith only [flat_formula (fogMean F) b f d]

theorem fog_lane_nonneg (F : Fog J H) {d : ℝ} (hd : |d|≤1)
    (b : PanelCmd J) (f : Bool → VectorReply J) :
    0≤fogLane F d b f := by
  rw [fog_gap]
  have he : 0≤1-d^2 := by linarith only [sq_le_sq.mpr (hd.trans (le_abs_self 1))]
  have ha := sub_nonneg.mpr (anchor_covers b f)
  have hu := u_nonnegative d f
  unfold radialSpread
  positivity

end FogLane

section FogSafe

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {F : Fog J H} {d : ℝ} {b : PanelCmd J} {f : Bool → VectorReply J}

structure FogSafe (F : Fog J H) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) : Prop where
  bound : |d|≤1
  dose : 15/16≤ |d|
  first : UError d f≤1/2
  dot : anchorAmp b f-1/16≤b.c*bladePrint f none
  center : ‖fogMean F-shadowPoint b f d‖≤1/4
  high : 3≤anchorAmp b f
  spread : radialSpread (widths f)≤1/2

theorem fog_certify (hd : |d|≤1) (h : fogLane F d b f≤1/2) : FogSafe F d b f := by
  rw [fog_gap] at h
  have he : 0≤1-d^2 := by linarith only [sq_le_sq.mpr (hd.trans (le_abs_self 1))]
  have ha := sub_nonneg.mpr (anchor_covers b f)
  have hu := u_nonnegative d f
  have hr : 0≤radialSpread (widths f) := sq_nonneg _
  have hi := mul_nonneg he (sq_nonneg ‖imprint b f‖)
  have hg := sq_nonneg ‖fogMean F-shadowPoint b f d‖
  have hj := sq_nonneg (anchorAmp b f-4)
  refine ⟨hd,?_,?_,?_,?_,?_,?_⟩
  · rw [←sq_le_sq₀ (by norm_num : (0:ℝ)≤15/16) (abs_nonneg _),sq_abs]
    linarith only [h,ha,hu,hr,hi,hg,hj]
  · linarith only [h,ha,he,hr,hi,hg,hj]
  · linarith only [h,he,hu,hr,hi,hg,hj]
  · rw [←sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1/4)]
    linarith only [h,he,ha,hu,hr,hi,hj]
  · linarith only [h,he,ha,hu,hr,hi,hg,sq_nonneg (anchorAmp b f-3)]
  linarith only [h,he,ha,hu,hi,hg,hj]

theorem fog_safe_at {T : VectorTest J} (h : fogCost F T≤1/4) (z : Bool) :
    FogSafe F (sg z*T.first.x) (T.second z) (T.out z) := by
  rw [fog_decomposition] at h
  apply fog_certify (field_bound _ _)
  have hs (r : Bool) : 0≤fogSlice F T r := fog_lane_nonneg F (field_bound _ _) _ _
  change fogSlice F T z≤1/2
  linarith only [fair_control hs z,h]

theorem fog_imprint (h : FogSafe F d b f) : ‖imprint b f‖≤4 := by
  have hh := abs_norm_sub_norm_le (fogMean F) (shadowPoint b f d)
  have hg : ‖shadowPoint b f d‖≤5/4 := by
    linarith only [(abs_le.mp hh).1,h.center,fog_bounded F]
  have hp := (sq_le_sq₀ (by norm_num : (0:ℝ)≤15/16) (abs_nonneg _)).mpr h.dose
  rw [sq_abs] at hp
  rw [←sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤4)]
  linarith only [(sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤5/4)).mpr hg,
    mul_le_mul_of_nonneg_right hp (sq_nonneg ‖imprint b f‖),shadow_sq b f d]

theorem fog_width (h : FogSafe F d b f) :
    radialMean (widths f)≤anchorAmp b f+2 := by
  rw [←sq_le_sq₀ (mean_pos f) (by linarith only [h.high] : 0≤anchorAmp b f+2)]
  linarith only [h.high,anchor_sum b f,
    (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤4)).mpr (fog_imprint h)]

theorem fog_width_single (h : FogSafe F d b f) (y : Bool) :
    widths f y≤anchorAmp b f+11/4 := by
  have he := h.spread
  unfold radialSpread at he
  have hu : |(widths f true-widths f false)/2|≤3/4 := by
    rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤3/4),sq_abs]
    linarith only [he]
  have hh := fog_width h
  rw [radialMean,fair] at hh
  cases y <;> linarith only [hh,abs_le.mp hu]

end FogSafe

section FogTags

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {F : Fog J H} {d : ℝ} {b : PanelCmd J} {f : Bool → VectorReply J}

theorem fog_signed (h : FogSafe F d b f) :
    anchorAmp b f-1/16≤sg (positiveTag b.c)*bladePrint f none := by
  have he : |b.c| *(sg (positiveTag b.c)*bladePrint f none)=b.c*bladePrint f none := by
    rw [←mul_assoc,mul_comm (|b.c|),chart_sign]
  have hn : 0≤sg (positiveTag b.c)*bladePrint f none := by
    by_contra! hl
    linarith only [he,h.dot,h.high,mul_nonpos_of_nonneg_of_nonpos (abs_nonneg b.c) hl.le]
  exact h.dot.trans (he.symm.trans_le (mul_le_of_le_one_left hn (cmd_bounds b).1))

theorem fog_tips (h : FogSafe F d b f) (y : Bool) :
    0<(f y).w none*sg (bladePerm b.c y) := by
  have hh (z : Bool) : |(f z).w none*sg (positiveTag b.c)|≤anchorAmp b f+11/4 := by
    rw [abs_mul,sg_abs,mul_one]
    exact (plane_bound _ _).trans (fog_width_single h z)
  have he := fog_signed h
  rw [bladePrint,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] at he
  rw [bladePerm,sg_polarity]
  cases y <;> simp only [show sg true=1 from rfl,show sg false= -1 from rfl] <;>
    linarith only [h.high,he,abs_le.mp (hh true),abs_le.mp (hh false)]

theorem fog_width_pos (h : FogSafe F d b f) : 0<radialMean (widths f) := by
  by_contra! hn
  have hz := le_antisymm hn (mean_pos f)
  have he := anchor_sum b f
  rw [hz] at he
  nlinarith only [he,h.high,sq_nonneg ‖imprint b f‖]

theorem fog_u (h : FogSafe F d b f) {r : Bool} (hr : d=sg r*|d|) (y : Bool) :
    positiveTag (f y).u=r := by
  have hh := fair_control (g:=fun b => ((f b).u-8*d)^2) (fun _ => sq_nonneg _) y
  have he : ((f y).u-8*d)^2≤1 := by
    have hu := h.first
    unfold UError at hu
    linarith only [hu,hh]
  apply shifted_tag (show 2<8*|d| by linarith only [h.dose])
  rw [show sg r*(8*|d|)=8*d by linarith only [hr]]
  exact he.trans (by norm_num)

theorem fog_routing (h : FogSafe F d b f) {r : Bool} (hr : d=sg r*|d|) :
    (recoveredSocket b f).sign=r ∧ ∀ y,
      replyTags (f (bladePerm b.c y))=(r,y,(recoveredSocket b f).p y) := by
  rw [recoveredSocket,dite_eq_left (fog_width_pos h)]
  refine ⟨fog_u h hr _,fun y => ?_⟩
  have he := positive_exact (fog_tips h (bladePerm b.c y))
  rw [bladePerm_twice] at he
  rw [replyTags,fog_u h hr,he]
  rfl

theorem fog_recovered (h : FogSafe F d b f) {r : Bool} (hr : d=sg r*|d|) :
    flatBill (fogMean F) (recoveredSocket b f)≤fogLane F d b f := by
  have hd : |⟪fogMean F,imprint b f⟫_ℝ|≤8 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (fog_bounded F)).trans ((fog_imprint h).trans (by norm_num)))
  rw [recoveredSocket,dite_eq_left (fog_width_pos h),fog_expanded]
  simp only [flatBill,orientedSocket,fog_u h hr,spread_perm,flat_formula,sg_sq]
  linarith only [u_nonnegative d f,sign_debit h.bound hr hd,anchor_covers b f]

end FogTags

section FogBall

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def fogFits (online : Bool) (W : List I → Fog J H) (M K L : Type) (E : ℝ) :=
  ∃ (f : List I → M) (D : VectorTables J M K L),writes online f ∧
    ∀ w,fogCost (W w) (vectorRow D (f w))≤E

def flatBalls (online : Bool) (x : List I → Plane J) (M K L : Type) (E : ℝ) :=
  ∃ (f : List I → M) (B : BallTables J M K L),writes online f ∧
    ∀ w,ballWired B (f w) ∧ fair (fun r => flatBill (x w) (laneSlot B (f w) r))≤E

theorem fog_flat_lower (F : Fog J H) (D : VectorTables J M K L) {m : M}
    (h : fogCost F (vectorRow D m)≤1/4) :
    ballWired (extractBalls D) m ∧
      fair (fun r => flatBill (fogMean F) (laneSlot (extractBalls D) m r))≤
        fogCost F (vectorRow D m) := by
  constructor
  · intro r
    exact fog_routing (fog_safe_at h (toPhysical (D.first m) r)) (physical_sign (D.first m) r)
  rw [fog_decomposition,←physical_average (D.first m) (fogSlice F (vectorRow D m))]
  exact fair_mono fun r =>
    fog_recovered (fog_safe_at h (toPhysical (D.first m) r)) (physical_sign (D.first m) r)

theorem fog_deploy {online : Bool} {W : List I → Fog J H} {E : ℝ}
    (h : flatBalls online (fun w => fogMean (W w)) M K L E) :
    fogFits online W M K L E := by
  obtain ⟨f,B,hf,hb⟩ := h
  refine ⟨f,useBalls B,hf,fun w => ?_⟩
  rw [fog_ball_exact _ _ (hb w).1]
  exact (hb w).2

theorem fog_budgets (online : Bool) (W : List I → Fog J H) (M K L : Type)
    {E : ℝ} (hE : E≤1/4) :
    fogFits online W M K L E ↔ flatBalls online (fun w => fogMean (W w)) M K L E := by
  refine ⟨?_,fog_deploy⟩
  rintro ⟨f,D,hf,hd⟩
  refine ⟨f,extractBalls D,hf,fun w => ?_⟩
  obtain ⟨ha,hb⟩ := fog_flat_lower (W w) D ((hd w).trans hE)
  exact ⟨ha,hb.trans (hd w)⟩

theorem fog_same_mean (F G : Fog J H) (he : fogMean F=fogMean G) (T : VectorTest J) :
    fogRisk F T=fogRisk G T := by
  have hu : fogCost F T=fogCost G T := by
    simp only [fog_decomposition,fair,fogSlice,fog_expanded,he]
  have hh : fogRef F=fogRef G := by simp only [fogRef,fogOffset,he]
  rw [fogCost,fogCost,hh] at hu
  linarith only [hu]

theorem fog_common {F G : Fog J H} :
    (∃ T : VectorTest J,fogCost F T=0 ∧ fogCost G T=0) ↔ fogMean F=fogMean G := by
  constructor
  · rintro ⟨T,hu,hv⟩
    have hz (X : Fog J H) (hx : fogCost X T=0) : fogMean X=rowBall T :=
      sub_eq_zero.mp (norm_eq_zero.mp (by
        nlinarith only [fog_row X T,hx,norm_nonneg (fogMean X-rowBall T)]))
    exact (hz F hu).trans (hz G hv).symm
  intro he
  exact ⟨vectorCenterTest (fogMean F),by simp [fog_center],by simp [fog_center,he]⟩

end FogBall

section FogCone

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def fogCone (D : Wiring M K L) (X : Yard J K L) (F : Fog J H) (m : M) :=
  fogAvg F (fun i => coneCost D X (F.pole i) m)-fogOffset F

theorem fog_slack {D : Wiring M K L} {X : Yard J K L} (hx : cones D X)
    (F : Fog J H) {m : M} (hm : keyed D m) :
    fogCost F (vectorRow (coneTables hx) m)≤fogCone D X F m := by
  rw [fog_cost_formula,fogCone]
  exact sub_le_sub (fog_mono F (fun i => cone_tables_sound hx (F.pole i) hm)) le_rfl

theorem fog_cone_debit {B : BallTables J M K L} {m : M}
    (h : ballWired B m) (F : Fog J H) :
    fogCone (toWiring B) (toYard B) F m=
      fair (fun r => flatBill (fogMean F) (laneSlot B m r)) := by
  simp only [fogCone,cone_to_cost h,ballBill,fog_swap,fog_socket]
  unfold fair
  ring

theorem fog_linear (F : Fog J H) (v : Plane (Option J)) :
    fogAvg F (fun i => ⟪targetPlane (F.pole i),v⟫_ℝ)=
    ⟪liftPlane 4 ((3:ℝ) • fogMean F),v⟫_ℝ := by
  simp only [target_inner,fog_add,fog_const,fog_scale,fog_dual]
  have he := lift_inner 4 (v none) ((3:ℝ) • fogMean F) (restPlane v)
  rw [lift_rest,real_inner_smul_left] at he
  exact he.symm

theorem fog_cone_formula (D : Wiring M K L) (X : Yard J K L) (F : Fog J H) (m : M) :
    fogCone D X F m=
      16+9*‖fogMean F‖^2+fair (fun r =>
        capAvg D (fun l => X.2 l^2) (D.pick m r)-
        2*⟪liftPlane 4 ((3:ℝ) • fogMean F),X.1 (D.pick m r)⟫_ℝ) := by
  simp only [fogCone,coneCost,variableCharge,fog_add,fog_const,fog_swap,fog_sub,
    fog_scale,fog_linear,fogOffset]
  ring

theorem fog_cone_continuous (D : Wiring M K L) (F : Fog J H) (m : M) :
    Continuous fun X => fogCone D X F m := by
  unfold fogCone fogAvg
  apply Continuous.sub _ continuous_const
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (cone_continuous D (F.pole i) m)

theorem fog_cone_jensen (D : Wiring M K L) (F : Fog J H) (m : M)
    (X Y : Yard J K L) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (he : a+b=1) :
    fogCone D (a • X+b • Y) F m≤a*fogCone D X F m+b*fogCone D Y F m := by
  have hh := fog_mono F (fun i => cost_jensen D (F.pole i) m X Y ha hb he)
  rw [fog_add,fog_scale,fog_scale] at hh
  unfold fogCone
  linarith only [hh,congrArg (fun x => x*fogOffset F) he]

end FogCone

end Feedback

#print axioms Feedback.fog_const
#print axioms Feedback.fog_add
#print axioms Feedback.fog_sub
#print axioms Feedback.fog_scale
#print axioms Feedback.fog_mono
#print axioms Feedback.fog_swap
#print axioms Feedback.fog_dual
#print axioms Feedback.fog_bounded
#print axioms Feedback.fogOffset_nonneg
#print axioms Feedback.fog_cost_formula
#print axioms Feedback.fog_variance
#print axioms Feedback.fog_row
#print axioms Feedback.fog_center
#print axioms Feedback.fog_reference
#print axioms Feedback.fog_static_floor
#print axioms Feedback.static_answer_common
#print axioms Feedback.fog_static_reached
#print axioms Feedback.fog_socket
#print axioms Feedback.fog_ball_exact
#print axioms Feedback.fog_decomposition
#print axioms Feedback.u_nonnegative
#print axioms Feedback.flat_formula
#print axioms Feedback.fog_expanded
#print axioms Feedback.fog_gap
#print axioms Feedback.fog_lane_nonneg
#print axioms Feedback.fog_certify
#print axioms Feedback.fog_safe_at
#print axioms Feedback.fog_imprint
#print axioms Feedback.fog_width
#print axioms Feedback.fog_width_single
#print axioms Feedback.fog_signed
#print axioms Feedback.fog_tips
#print axioms Feedback.fog_width_pos
#print axioms Feedback.fog_u
#print axioms Feedback.fog_routing
#print axioms Feedback.fog_recovered
#print axioms Feedback.fog_flat_lower
#print axioms Feedback.fog_deploy
#print axioms Feedback.fog_budgets
#print axioms Feedback.fog_same_mean
#print axioms Feedback.fog_common
#print axioms Feedback.fog_slack
#print axioms Feedback.fog_cone_debit
#print axioms Feedback.fog_linear
#print axioms Feedback.fog_cone_formula
#print axioms Feedback.fog_cone_continuous
#print axioms Feedback.fog_cone_jensen

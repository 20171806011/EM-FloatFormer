import TwoWedge
import TwoRawIntervals
import TwoRationalCommands
import TwoHistoryNet

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Socket

variable {J : Type} [Fintype J]

def radialMean (p : Bool → ℝ) := fair p
def radialSpread (p : Bool → ℝ) := ((p true-p false)/2)^2

structure Socket (J : Type) [Fintype J] where
  sign : Bool
  x : Plane J
  a : ℝ
  p : Bool → ℝ
  positive : 0<radialMean p
  radial : ∀ y,0≤p y
  offset : 0≤a
  joins : a^2+9*‖x‖^2=radialMean p^2

def socketBill (t : Facing J) (s : Socket J) :=
  9*‖t.v-s.x‖^2+(s.a-4)^2+radialSpread s.p

def socketCmd (s : Socket J) : PanelCmd J where
  c := s.a/radialMean s.p
  v := (3*sg s.sign/radialMean s.p) • s.x
  unit := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow (|_|),sq_abs,div_pow,div_pow,mul_pow,sg_sq]
    have he := s.positive
    field_simp
    linarith only [s.joins]

def socketReply (J : Type) [Fintype J] (r y : Bool) (p : ℝ) : VectorReply J :=
  ⟨8*sg r,ray J (sg y*p)⟩

theorem sq_mean (p : Bool → ℝ) : fair (fun y => p y^2)=radialMean p^2+radialSpread p := by
  unfold radialMean radialSpread fair
  ring

theorem radial_miss (t : Facing J) (b : PanelCmd J) (r y : Bool) (p : ℝ) :
    bladeMiss t (sg r) b y (socketReply J r y p) =
    p^2-2*p*response t (sg r) b none+‖response t (sg r) b‖^2 := by
  rw [blade_miss_expanded,socketReply]
  simp only [sub_self,ray_sq,ray_inner,mul_pow,sg_sq]
  linarith only [congrArg (fun u => u*p*response t (sg r) b none) (sg_sq y)]

theorem vector_radial_bill (t : Facing J) (r : Bool) (b : PanelCmd J) (p : Bool → ℝ) :
    bladeLane t (sg r) b (fun y => socketReply J r y (p y))=
    25+radialMean p^2+radialSpread p-2*radialMean p*response t (sg r) b none := by
  simp only [bladeLane,sg_sq,radial_miss,radialMean,radialSpread,fair]
  ring

theorem socket_linear (t : Facing J) (s : Socket J) :
    radialMean s.p*response t (sg s.sign) (socketCmd s) none=4*s.a+9*⟪t.v,s.x⟫_ℝ := by
  rw [response_zero]
  simp only [socketCmd,real_inner_smul_right]
  have he := s.positive
  field_simp
  linarith only [congrArg (fun x => x*⟪t.v,s.x⟫_ℝ) (sg_sq s.sign)]

theorem socket_exact (t : Facing J) (s : Socket J) :
    bladeLane t (sg s.sign) (socketCmd s) (fun y => socketReply J s.sign y (s.p y))=
      socketBill t s := by
  rw [vector_radial_bill,socketBill,norm_sub_sq_real,t.norm]
  linarith only [s.joins,socket_linear t s]

def centerSocket (r : Bool) (x : Plane J) : Socket J where
  sign := r
  x := x
  a := 4
  p := fun _ => √(16+9*‖x‖^2)
  positive := by rw [radialMean,fair_const];positivity
  radial := fun _ => sqrt_nonneg _
  offset := by norm_num
  joins := by rw [radialMean,fair_const,sq_sqrt (by positivity)];ring

theorem center_exact (t : Facing J) (r : Bool) (x : Plane J) :
    socketBill t (centerSocket r x)=9*‖t.v-x‖^2 := by
  simp [socketBill,centerSocket,radialSpread]

def vectorCenterTest (x : Plane J) : VectorTest J where
  first := axis
  second r := socketCmd (centerSocket r x)
  out r y := socketReply J r y ((centerSocket r x).p y)

theorem center_cost (t : Facing J) (x : Plane J) :
    bladeCost t (vectorCenterTest x)=9*‖t.v-x‖^2 := by
  rw [blade_decomposition]
  have he (r : Bool) : bladeSlice t (vectorCenterTest x) r=9*‖t.v-x‖^2 := by
    rw [bladeSlice,show (vectorCenterTest x).first.x=1 from rfl,mul_one]
    exact (socket_exact t (centerSocket r x)).trans (center_exact t r x)
  simp only [fair,he]
  ring

theorem vector_reference (t : Facing J) :
    bladeRisk t (vectorCenterTest t.v)=bladeRef J ∧
    ∀ T : VectorTest J,bladeRef J≤bladeRisk t T := by
  have he := center_cost t t.v
  rw [sub_self,norm_zero,bladeCost] at he
  refine ⟨by linarith only [he],fun T => ?_⟩
  have hk := blade_cost_pos t T
  unfold bladeCost at hk
  linarith only [hk]

end Socket

section BladeImprint

variable {J : Type} [Fintype J]

def bladePrint (f : Bool → VectorReply J) := (1/2:ℝ) • ((f true).w-(f false).w)
def widths (f : Bool → VectorReply J) (y : Bool) := ‖(f y).w‖
def imprint (b : PanelCmd J) (f : Bool → VectorReply J) := adjFan b.v (bladePrint f)
def anchorAmp (b : PanelCmd J) (f : Bool → VectorReply J) :=
  √(radialMean (widths f)^2-‖imprint b f‖^2)

theorem mean_pos (f : Bool → VectorReply J) : 0≤radialMean (widths f) :=
  le_fair fun _ => norm_nonneg _

theorem print_norm (f : Bool → VectorReply J) : ‖bladePrint f‖≤radialMean (widths f) := by
  rw [bladePrint,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  unfold radialMean widths fair
  linarith only [norm_sub_le (f true).w (f false).w]

theorem imprint_bound (b : PanelCmd J) (f : Bool → VectorReply J) :
    ‖imprint b f‖≤‖b.v‖*radialMean (widths f) :=
  (adj_norm _ _).trans (mul_le_mul_of_nonneg_left (print_norm f) (norm_nonneg _))

theorem imprint_small (b : PanelCmd J) (f : Bool → VectorReply J) :
    ‖imprint b f‖≤radialMean (widths f) := by
  refine (imprint_bound b f).trans ?_
  exact mul_le_of_le_one_left (mean_pos f) (cmd_bounds b).2

theorem anchor_sum (b : PanelCmd J) (f : Bool → VectorReply J) :
    anchorAmp b f^2+‖imprint b f‖^2=radialMean (widths f)^2 := by
  have he := (sq_le_sq₀ (norm_nonneg _) (mean_pos f)).mpr (imprint_small b f)
  rw [anchorAmp,sq_sqrt (sub_nonneg.mpr he),sub_add_cancel]

theorem anchor_covers (b : PanelCmd J) (f : Bool → VectorReply J) :
    b.c*bladePrint f none≤anchorAmp b f := by
  have he := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mean_pos f))).mpr
    (imprint_bound b f)
  have hp := (sq_le_sq₀ (abs_nonneg _) (mean_pos f)).mpr
    ((plane_bound (bladePrint f) none).trans (print_norm f))
  rw [sq_abs] at hp
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (show 0≤anchorAmp b f from sqrt_nonneg _)).mp ?_)
  rw [sq_abs,mul_pow]
  linarith only [he,anchor_sum b f,
    mul_le_mul_of_nonneg_left hp (sq_nonneg b.c),
    congrArg (fun u => u*radialMean (widths f)^2) b.unit]

theorem print_dual (b : PanelCmd J) (f : Bool → VectorReply J) (t : Facing J) (d : ℝ) :
    ⟪bladePrint f,response t d b⟫_ℝ=4*b.c*bladePrint f none+3*d*⟪t.v,imprint b f⟫_ℝ := by
  rw [response,inner_add_right,inner_ray,real_inner_smul_right,imprint,adj_eval]

theorem imprint_average (t : Facing J) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) :
    bladeLane t d b f=
    89-64*d^2+fair (fun y => ((f y).u-8*d)^2)+radialMean (widths f)^2+radialSpread (widths f)
      -8*b.c*bladePrint f none-6*d*⟪t.v,imprint b f⟫_ℝ := by
  rw [show 8*b.c*bladePrint f none=2*(4*b.c*bladePrint f none) from by ring]
  have he := print_dual b f t d
  rw [show 4*b.c*bladePrint f none=⟪bladePrint f,response t d b⟫_ℝ-
      3*d*⟪t.v,imprint b f⟫_ℝ from by linarith only [he]]
  simp only [bladeLane,blade_miss_expanded,radialMean,radialSpread,widths,
    bladePrint,real_inner_smul_left,inner_sub_left,fair,show sg true=1 from rfl,
    show sg false= -1 from rfl]
  ring

end BladeImprint

section BladeBall

variable {J : Type} [Fintype J]

def shadowPoint (b : PanelCmd J) (f : Bool → VectorReply J) (q : ℝ) :=
  (q/3) • imprint b f

theorem shadow_sq (b : PanelCmd J) (f : Bool → VectorReply J) (q : ℝ) :
    9*‖shadowPoint b f q‖^2=q^2*‖imprint b f‖^2 := by
  rw [shadowPoint,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem shadow_formula (t : Facing J) (b : PanelCmd J) (f : Bool → VectorReply J) (q : ℝ) :
    9*‖t.v-shadowPoint b f q‖^2+(anchorAmp b f-4)^2+radialSpread (widths f)=
    25+radialMean (widths f)^2+radialSpread (widths f)-8*anchorAmp b f
      -6*q*⟪t.v,imprint b f⟫_ℝ-(1-q^2)*‖imprint b f‖^2 := by
  rw [norm_sub_sq_real,t.norm,
    show ⟪t.v,shadowPoint b f q⟫_ℝ=(q/3)*⟪t.v,imprint b f⟫_ℝ from real_inner_smul_right _ _ _]
  linarith only [shadow_sq b f q,anchor_sum b f]

theorem shadow_lane (t : Facing J) {d : ℝ} (hd : |d|≤1) (b : PanelCmd J)
    (f : Bool → VectorReply J) :
    9*‖t.v-shadowPoint b f d‖^2≤bladeLane t d b f := by
  have he : 0≤1-d^2 := by linarith only [sq_le_sq.mpr (hd.trans (le_abs_self 1))]
  have ha : 0≤fair (fun y => ((f y).u-8*d)^2) := le_fair fun _ => sq_nonneg _
  have hw : 0≤radialSpread (widths f) := sq_nonneg _
  rw [imprint_average]
  linarith only [he,ha,hw,shadow_formula t b f d,mul_nonneg he (sq_nonneg ‖imprint b f‖),
    sq_nonneg (anchorAmp b f-4),anchor_covers b f]

def bisector (v w : Plane J) : Plane J := (1/2:ℝ) • (v+w)

theorem bisector_identity (t v w : Plane J) :
    (‖t-v‖^2+‖t-w‖^2)/2=‖t-bisector v w‖^2+‖v-w‖^2/4 := by
  simp only [bisector,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,real_inner_smul_right,
    inner_add_right,mul_pow,sq_abs,norm_add_sq_real]
  ring

def shadowPair (T : VectorTest J) (z : Bool) :=
  shadowPoint (T.second z) (T.out z) (sg z*T.first.x)

def rowBall (T : VectorTest J) := bisector (shadowPair T false) (shadowPair T true)

theorem row_lower (t : Facing J) (T : VectorTest J) : 9*‖t.v-rowBall T‖^2≤bladeCost t T := by
  have h (z : Bool) : 9*‖t.v-shadowPair T z‖^2≤bladeSlice t T z :=
    shadow_lane t (field_bound T.first z) _ _
  rw [blade_decomposition,fair,rowBall]
  linarith only [h false,h true,bisector_identity t.v (shadowPair T false) (shadowPair T true),
    sq_nonneg ‖shadowPair T false-shadowPair T true‖]

theorem shared_optimum (t u : Facing J) :
    (∀ T : VectorTest J,9*‖t.v-u.v‖^2/4≤max (bladeCost t T) (bladeCost u T)) ∧
    (∃ T : VectorTest J,max (bladeCost t T) (bladeCost u T)=9*‖t.v-u.v‖^2/4) := by
  constructor
  · intro T
    have he := bisector_identity (rowBall T) t.v u.v
    rw [norm_sub_rev (rowBall T) t.v,norm_sub_rev (rowBall T) u.v] at he
    linarith only [he,row_lower t T,row_lower u T,
      le_max_left (bladeCost t T) (bladeCost u T),le_max_right (bladeCost t T) (bladeCost u T),
      sq_nonneg ‖rowBall T-bisector t.v u.v‖]
  refine ⟨vectorCenterTest (bisector t.v u.v),?_⟩
  rw [center_cost,center_cost]
  have ht : t.v-bisector t.v u.v=(1/2:ℝ) • (t.v-u.v) := by
    apply PiLp.ext
    intro i
    simp only [bisector,PiLp.sub_apply,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
    ring
  have hu : u.v-bisector t.v u.v=(1/2:ℝ) • (u.v-t.v) := by
    apply PiLp.ext
    intro i
    simp only [bisector,PiLp.sub_apply,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
    ring
  rw [ht,hu,norm_smul,norm_smul,norm_sub_rev u.v t.v,max_self,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  ring

end BladeBall

section BladeSmall

variable {J : Type} [Fintype J]
variable {t : Facing J} {d : ℝ} {b : PanelCmd J} {f : Bool → VectorReply J}

def gentle (t : Facing J) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) :=
  |d|≤1 ∧ bladeLane t d b f≤1/2

theorem fair_control {g : Bool → ℝ} (h : ∀ z,0≤g z) (z : Bool) : g z≤2*fair g := by
  cases z <;> unfold fair <;> linarith only [h true,h false]

theorem gentle_at {T : VectorTest J} (h : bladeCost t T≤1/4) (z : Bool) :
    gentle t (sg z*T.first.x) (T.second z) (T.out z) := by
  rw [blade_decomposition] at h
  refine ⟨field_bound _ _,?_⟩
  change bladeSlice t T z≤1/2
  linarith only [fair_control (blade_slice_pos t T) z,h]

theorem gentle_parts (h : gentle t d b f) :
    1/2≤ |d| ∧ ‖bladeGap t d b‖≤1 ∧ ∀ y,bladeMiss t d b y (f y)≤1 := by
  obtain ⟨hd,hl⟩ := h
  rw [blade_gap_form] at hl
  have he : 0≤1-d^2 := by linarith only [sq_le_sq.mpr (hd.trans (le_abs_self 1))]
  have ha (y : Bool) : 0≤bladeMiss t d b y (f y) := blade_miss_pos _ _ _ _ _
  have hp := le_fair ha
  have hs := sq_nonneg ‖bladeGap t d b‖
  refine ⟨?_,?_,fun y => ?_⟩
  · rw [←sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (abs_nonneg _),sq_abs]
    linarith only [hl,hp,hs]
  · rw [←sq_le_sq₀ (norm_nonneg _) zero_le_one]
    linarith only [hl,hp,he]
  linarith only [fair_control ha y,hl,he,hs]

theorem gentle_scale (h : gentle t d b f) : 1/2≤ |b.c| := by
  have hg := (gentle_parts h).2.1
  have he := norm_sub_norm_le ((4:ℝ) • b.v) ((3*d*b.c) • t.v)
  rw [norm_smul,norm_smul,t.norm,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<4),abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<3)] at he
  unfold bladeGap at hg
  by_contra! hu
  have hm : ‖b.v‖≤5/8 := by
    linarith only [he,hg,mul_le_of_le_one_left (abs_nonneg b.c) h.1,hu]
  have hc := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)).mpr hu.le
  rw [sq_abs] at hc
  linarith only [b.unit,hc,(sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤5/8)).mpr hm]

theorem gentle_errors (h : gentle t d b f) (y : Bool) :
    |(f y).u-8*d|≤1 ∧ ‖(f y).w-sg y • response t d b‖≤1 := by
  have he := (gentle_parts h).2.2 y
  unfold bladeMiss at he
  constructor
  · rw [←sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith only [he,sq_nonneg ‖(f y).w-sg y • response t d b‖]
  rw [←sq_le_sq₀ (norm_nonneg _) zero_le_one]
  linarith only [he,sq_nonneg ((f y).u-8*d)]

theorem gentle_width (h : gentle t d b f) (y : Bool) : widths f y≤8 := by
  have he := norm_sub_norm_le (f y).w (sg y • response t d b)
  rw [norm_smul,Real.norm_eq_abs,sg_abs,one_mul] at he
  have hp := norm_add_le (ray J (4*b.c)) ((3*d) • fan t.v b.v)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at hp
  have hm := mul_le_of_le_one_left (norm_nonneg (fan t.v b.v)) h.1
  have hx : ‖response t d b‖≤7 := by
    unfold response
    linarith only [hp,ray_cap b,hm,fan_cap t b]
  unfold widths
  linarith only [he,(gentle_errors h y).2,hx]

end BladeSmall

section BladeTags

variable {J : Type} [Fintype J]
variable {t : Facing J} {d : ℝ} {b : PanelCmd J} {f : Bool → VectorReply J}

theorem gentle_bottom (h : gentle t d b f) :
    1<sg (positiveTag b.c)*response t d b none := by
  have he : |sg (positiveTag b.c)*d*⟪t.v,bladeGap t d b⟫_ℝ|≤1 := by
    rw [abs_mul,abs_mul,sg_abs,one_mul]
    have hp := abs_real_inner_le_norm t.v (bladeGap t d b)
    rw [t.norm,one_mul] at hp
    exact (mul_le_of_le_one_left (abs_nonneg _) h.1).trans
      (hp.trans (gentle_parts h).2.1)
  have hg := (abs_le.mp he).1
  rw [bladeGap,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,t.norm] at hg
  rw [response_zero]
  have hc := gentle_scale h
  rw [←orient_left] at hc
  linarith only [hg,hc,mul_le_mul_of_nonneg_left hc (sq_nonneg d),sq_nonneg d]

theorem gentle_u (h : gentle t d b f) {r : Bool} (hr : d=sg r*|d|) (y : Bool) :
    positiveTag (f y).u=r := by
  have he := (gentle_errors h y).1
  apply positive_exact
  cases r <;> norm_num [sg] at hr ⊢ <;>
    linarith only [(abs_le.mp he).1,(abs_le.mp he).2,hr,(gentle_parts h).1]

def bladePerm (c : ℝ) (y : Bool) := polarity (positiveTag c) y

theorem bladePerm_twice (c : ℝ) (y : Bool) : bladePerm c (bladePerm c y)=y := by
  unfold bladePerm
  cases positiveTag c <;> cases y <;> rfl

theorem gentle_w (h : gentle t d b f) (y : Bool) :
    0<(f y).w none*sg (bladePerm b.c y) := by
  have he := (plane_bound _ none).trans (gentle_errors h y).2
  rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at he
  have hg : |((f y).w none-sg y*response t d b none)*sg (bladePerm b.c y)|≤1 := by
    rw [abs_mul,sg_abs,mul_one]
    exact he
  have ha := (abs_le.mp hg).1
  rw [bladePerm,sg_polarity] at ha ⊢
  linarith only [ha,gentle_bottom h,
    congrArg (fun u => u*(sg (positiveTag b.c)*response t d b none)) (sg_sq y)]

theorem gentle_tall (h : gentle t d b f) (y : Bool) : 0<widths f y := by
  have he : (f y).w none≠0 := fun hz => by
    have hk := gentle_w h y
    rw [hz,zero_mul] at hk
    exact lt_irrefl _ hk
  exact (abs_pos.mpr he).trans_le (plane_bound _ _)

theorem mean_perm (p : Bool → ℝ) (c : ℝ) :
    radialMean (fun y => p (bladePerm c y))=radialMean p := by
  unfold radialMean fair bladePerm
  cases positiveTag c <;> norm_num [polarity]
  ring

theorem spread_perm (p : Bool → ℝ) (c : ℝ) :
    radialSpread (fun y => p (bladePerm c y))=radialSpread p := by
  unfold radialSpread bladePerm
  cases positiveTag c <;> norm_num [polarity]
  ring

theorem gentle_mean (h : gentle t d b f) : 0<radialMean (widths f) := by
  unfold radialMean fair
  linarith only [gentle_tall h false,gentle_tall h true]

theorem gentle_dual (h : gentle t d b f) : |⟪t.v,imprint b f⟫_ℝ|≤8 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [t.norm,one_mul]
  exact (imprint_small b f).trans (fair_le (gentle_width h))

end BladeTags

section SocketExtract

variable {J : Type} [Fintype J]
variable {t : Facing J} {d : ℝ} {b : PanelCmd J} {f : Bool → VectorReply J}

def replyTags (p : VectorReply J) := (positiveTag p.u, positiveTag (p.w none), ‖p.w‖)

def orientedSocket (b : PanelCmd J) (f : Bool → VectorReply J)
    (hp : 0<radialMean (widths f)) : Socket J where
  sign := positiveTag (f true).u
  x := shadowPoint b f (sg (positiveTag (f true).u))
  a := anchorAmp b f
  p y := widths f (bladePerm b.c y)
  positive := by rw [mean_perm];exact hp
  radial := fun _ => norm_nonneg _
  offset := sqrt_nonneg _
  joins := by rw [mean_perm,shadow_sq,sg_sq,one_mul,anchor_sum]

def recoveredSocket (b : PanelCmd J) (f : Bool → VectorReply J) : Socket J :=
  if hp : 0<radialMean (widths f) then orientedSocket b f hp else centerSocket true 0

theorem recovered_agrees (h : gentle t d b f) :
    recoveredSocket b f=orientedSocket b f (gentle_mean h) := by
  simp [recoveredSocket,gentle_mean h]

theorem recovered_routing (h : gentle t d b f) {r : Bool} (hr : d=sg r*|d|) :
    (recoveredSocket b f).sign=r ∧ ∀ y,
      replyTags (f (bladePerm b.c y))=(r,y,(recoveredSocket b f).p y) := by
  rw [recovered_agrees h]
  refine ⟨gentle_u h hr _,fun y => ?_⟩
  have he := positive_exact (gentle_w h (bladePerm b.c y))
  rw [bladePerm_twice] at he
  rw [replyTags,gentle_u h hr,he]
  rfl

theorem sign_debit {r : Bool} {v : ℝ} (hd : |d|≤1) (hr : d=sg r*|d|) (hv : |v|≤8) :
    6*(d-sg r)*v≤64*(1-d^2) := by
  have he : -8≤sg r*v := (abs_le.mp (show |sg r*v|≤8 by rw [abs_mul,sg_abs,one_mul];exact hv)).1
  have ha := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hd)
  linarith only [ha,hd,sq_abs d,congrArg (fun u => u*v) hr,
    mul_nonneg (abs_nonneg d) (sub_nonneg.mpr hd)]

theorem recovered_le (h : gentle t d b f) {r : Bool} (hr : d=sg r*|d|) :
    socketBill t (recoveredSocket b f)≤bladeLane t d b f := by
  rw [recovered_agrees h,imprint_average]
  simp only [socketBill,orientedSocket,gentle_u h hr,spread_perm,shadow_formula,sg_sq]
  have hu : 0≤fair (fun y => ((f y).u-8*d)^2) := le_fair fun _ => sq_nonneg _
  linarith only [hu,sign_debit h.1 hr (gentle_dual h),anchor_covers b f]

end SocketExtract

section BallTables

/-- A name at the middle cut points to a center, a bias and its two
outgoing amplitudes. Tie these to the last-cut names on all used paths. -/
structure BallTables (J : Type) [Fintype J] (M K L : Type) where
  slot : K → Socket J
  pick : M → Bool → K
  last : K → Bool → L
  book : L → Bool × Bool × ℝ

variable {J : Type} [Fintype J]
variable {I M K L : Type}

def vectorPair (D : VectorTables J M K L) (j : K) (y : Bool) := D.decode (D.save j y)

def vectorRow (D : VectorTables J M K L) (m : M) : VectorTest J :=
  ⟨D.first m,fun z => D.second (D.hand m z),fun z => vectorPair D (D.hand m z)⟩

def laneSlot (B : BallTables J M K L) (m : M) (r : Bool) := B.slot (B.pick m r)

def ballWired (B : BallTables J M K L) (m : M) := ∀ r,
  (laneSlot B m r).sign=r ∧
  ∀ y,B.book (B.last (B.pick m r) y)=(r,y,(laneSlot B m r).p y)

def ballBill (t : Facing J) (B : BallTables J M K L) (m : M) :=
  fair fun r => socketBill t (laneSlot B m r)

def useBalls (B : BallTables J M K L) : VectorTables J M K L where
  first _ := axis
  hand := B.pick
  second j := socketCmd (B.slot j)
  save := B.last
  decode l := socketReply J (B.book l).1 (B.book l).2.1 (B.book l).2.2

theorem ball_exact (t : Facing J) (B : BallTables J M K L) {m : M} (h : ballWired B m) :
    bladeCost t (vectorRow (useBalls B) m)=ballBill t B m := by
  have he (r : Bool) : bladeSlice t (vectorRow (useBalls B) m) r=socketBill t (laneSlot B m r) := by
    have hy : vectorPair (useBalls B) (B.pick m r)=
        fun y => socketReply J r y ((laneSlot B m r).p y) := by
      funext y
      simp only [vectorPair,useBalls,(h r).2 y]
    change bladeLane t (sg r*1) (socketCmd (laneSlot B m r))
      (vectorPair (useBalls B) (B.pick m r))=_
    rw [hy,mul_one,←socket_exact]
    simp only [(h r).1]
  rw [blade_decomposition,ballBill]
  exact congrArg fair (funext he)

def toPhysical (a : Direction) (r : Bool) := bladePerm a.x r

theorem physical_sign (a : Direction) (r : Bool) :
    sg (toPhysical a r)*a.x=sg r*|sg (toPhysical a r)*a.x| := by
  rw [abs_mul,sg_abs,one_mul,toPhysical,bladePerm,sg_polarity]
  rw [←orient_left]
  ring

theorem physical_average (a : Direction) (g : Bool → ℝ) :
    fair (fun r => g (toPhysical a r))=fair g := mean_perm g a.x

def extractBalls (D : VectorTables J M K L) : BallTables J M K L where
  slot j := recoveredSocket (D.second j) (vectorPair D j)
  pick m r := D.hand m (toPhysical (D.first m) r)
  last j y := D.save j (bladePerm (D.second j).c y)
  book l := replyTags (D.decode l)

theorem ball_lower (t : Facing J) (D : VectorTables J M K L) {m : M}
    (h : bladeCost t (vectorRow D m)≤1/4) :
    ballWired (extractBalls D) m ∧
      ballBill t (extractBalls D) m≤bladeCost t (vectorRow D m) := by
  constructor
  · intro r
    exact recovered_routing (gentle_at h (toPhysical (D.first m) r)) (physical_sign _ _)
  rw [blade_decomposition,←physical_average (D.first m),ballBill]
  exact fair_mono fun r =>
    recovered_le (gentle_at h (toPhysical (D.first m) r)) (physical_sign _ _)

def bladeFits (online : Bool) (W : List I → Facing J)
    (M K L : Type) (E : ℝ) :=
  ∃ (f : List I → M) (D : VectorTables J M K L),writes online f ∧
    ∀ w,bladeCost (W w) (vectorRow D (f w))≤E

def ballsFit (online : Bool) (W : List I → Facing J)
    (M K L : Type) (E : ℝ) :=
  ∃ (f : List I → M) (B : BallTables J M K L),writes online f ∧
    ∀ w,ballWired B (f w) ∧ ballBill (W w) B (f w)≤E

theorem deploy_balls {online : Bool} {W : List I → Facing J} {E : ℝ}
    (h : ballsFit online W M K L E) : bladeFits online W M K L E := by
  obtain ⟨f,B,hf,hb⟩ := h
  refine ⟨f,useBalls B,hf,fun w => ?_⟩
  rw [ball_exact _ _ (hb w).1]
  exact (hb w).2

theorem exact_vector_budgets (online : Bool) (W : List I → Facing J)
    (M K L : Type) {E : ℝ} (hE : E≤1/4) :
    bladeFits online W M K L E ↔ ballsFit online W M K L E := by
  refine ⟨?_,deploy_balls⟩
  rintro ⟨f,D,hf,hd⟩
  refine ⟨f,extractBalls D,hf,fun w => ?_⟩
  obtain ⟨ha,hb⟩ := ball_lower (W w) D ((hd w).trans hE)
  exact ⟨ha,hb.trans (hd w)⟩

end BallTables

section BladeNormalize

variable {J : Type} [Fintype J]
variable {I M K L : Type}

def commonNorm (E : ℝ) := √(1-E/9)

def spherical (t : Facing J) (x : Plane J) : Facing J :=
  if he : x=0 then t else
  ⟨‖x‖⁻¹ • x,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)⟩

theorem spherical_rescale (t : Facing J) (x : Plane J) :
    ‖x‖ • (spherical t x).v=x := by
  by_cases hx : x=0
  · simp [hx]
  have hn := norm_ne_zero_iff.mpr hx
  simp [spherical,hx,smul_smul,hn]

theorem common_norm_cost (t u : Facing J) (x : Plane J) {E : ℝ}
    (h : 9*‖t.v-x‖^2≤E) :
    9*‖t.v-commonNorm E • (spherical u x).v‖^2≤E := by
  by_cases hE : 9≤E
  · have he : commonNorm E=0 := sqrt_eq_zero_of_nonpos (by linarith only [hE])
    rw [he,zero_smul,sub_zero,t.norm]
    linarith only [hE]
  have he : commonNorm E^2=1-E/9 := sq_sqrt (by linarith only [hE])
  have hn : 0<commonNorm E := sqrt_pos.mpr (by linarith only [hE])
  rw [norm_sub_sq_real,t.norm] at h
  have hx : 0<‖x‖ := by
    by_contra! hh
    have hx : x=0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    rw [hx,inner_zero_right,norm_zero] at h
    linarith only [h,hE]
  have ht : ⟪t.v,x⟫_ℝ=‖x‖*⟪t.v,(spherical u x).v⟫_ℝ := by
    rw [←real_inner_smul_right,spherical_rescale]
  have hb : commonNorm E≤⟪t.v,(spherical u x).v⟫_ℝ := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [h,he,ht,sq_nonneg (‖x‖-commonNorm E)]
  rw [norm_sub_sq_real,t.norm,real_inner_smul_right,norm_smul,(spherical u x).norm,
    mul_one,Real.norm_eq_abs,sq_abs]
  linarith only [he,mul_le_mul_of_nonneg_left hb hn.le]

end BladeNormalize

end Feedback

#print axioms Feedback.sq_mean
#print axioms Feedback.radial_miss
#print axioms Feedback.vector_radial_bill
#print axioms Feedback.socket_linear
#print axioms Feedback.socket_exact
#print axioms Feedback.center_exact
#print axioms Feedback.center_cost
#print axioms Feedback.vector_reference
#print axioms Feedback.mean_pos
#print axioms Feedback.print_norm
#print axioms Feedback.imprint_bound
#print axioms Feedback.imprint_small
#print axioms Feedback.anchor_sum
#print axioms Feedback.anchor_covers
#print axioms Feedback.print_dual
#print axioms Feedback.imprint_average
#print axioms Feedback.shadow_sq
#print axioms Feedback.shadow_formula
#print axioms Feedback.shadow_lane
#print axioms Feedback.bisector_identity
#print axioms Feedback.row_lower
#print axioms Feedback.shared_optimum
#print axioms Feedback.fair_control
#print axioms Feedback.gentle_at
#print axioms Feedback.gentle_parts
#print axioms Feedback.gentle_scale
#print axioms Feedback.gentle_errors
#print axioms Feedback.gentle_width
#print axioms Feedback.gentle_bottom
#print axioms Feedback.gentle_u
#print axioms Feedback.bladePerm_twice
#print axioms Feedback.gentle_w
#print axioms Feedback.gentle_tall
#print axioms Feedback.mean_perm
#print axioms Feedback.spread_perm
#print axioms Feedback.gentle_mean
#print axioms Feedback.gentle_dual
#print axioms Feedback.recovered_agrees
#print axioms Feedback.recovered_routing
#print axioms Feedback.sign_debit
#print axioms Feedback.recovered_le
#print axioms Feedback.ball_exact
#print axioms Feedback.physical_sign
#print axioms Feedback.physical_average
#print axioms Feedback.ball_lower
#print axioms Feedback.deploy_balls
#print axioms Feedback.exact_vector_budgets
#print axioms Feedback.spherical_rescale
#print axioms Feedback.common_norm_cost

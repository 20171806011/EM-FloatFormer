import TwoFrames

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Wedge

abbrev Plane (J : Type) [Fintype J] := EuclideanSpace ℝ J
abbrev Channel (J : Type) := Option (J × J × Bool)
abbrev Blade (J : Type) [Fintype J] := Plane (Channel J)

structure Facing (J : Type) [Fintype J] where
  v : Plane J
  norm : ‖v‖=1

structure PanelCmd (J : Type) [Fintype J] where
  c : ℝ
  v : Plane J
  unit : c^2+‖v‖^2=1

variable {J : Type} [Fintype J]

def ray (J : Type) [Fintype J] (s : ℝ) : Blade J :=
  WithLp.toLp 2 fun | none => s | some _ => 0

/-- Duplicate skew coordinates make the Euclidean norm exact with
rational coefficients. The first coordinate is the scalar product. -/
def fan (t v : Plane J) : Blade J := WithLp.toLp 2 fun
  | none => ⟪t,v⟫_ℝ
  | some (i,j,_) => (t i*v j-t j*v i)/2

theorem ray_inner (s : ℝ) (w : Blade J) : ⟪ray J s,w⟫_ℝ=s*w none := by
  rw [PiLp.inner_apply,Fintype.sum_option]
  simp [ray,mul_comm]

theorem inner_ray (s : ℝ) (w : Blade J) : ⟪w,ray J s⟫_ℝ=s*w none := by
  rw [real_inner_comm,ray_inner]

theorem ray_sq (J : Type) [Fintype J] (s : ℝ) : ‖ray J s‖^2=s^2 := by
  rw [←real_inner_self_eq_norm_sq,ray_inner]
  exact (sq s).symm

theorem ray_norm (J : Type) [Fintype J] (s : ℝ) : ‖ray J s‖=|s| := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),ray_sq,sq_abs]

theorem plane_product (t v : Plane J) : ⟪t,v⟫_ℝ=∑ i,t i*v i := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

theorem skew_sum (t v : Plane J) (i : J) :
    (∑ j,(((t i*v j-t j*v i)/2)^2+((t i*v j-t j*v i)/2)^2)) =
    t i^2*(‖v‖^2/2)-t i*v i*⟪t,v⟫_ℝ+v i^2*(‖t‖^2/2) := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,plane_product]
  rw [Finset.sum_div,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem fan_sq (t v : Plane J) : ‖fan t v‖^2=‖t‖^2*‖v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,fan,WithLp.ofLp_toLp]
  simp_rw [skew_sum]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
    ←Finset.sum_mul,←Finset.sum_mul,←EuclideanSpace.real_norm_sq_eq,←plane_product,
    ←EuclideanSpace.real_norm_sq_eq]
  ring

theorem fan_norm (t v : Plane J) : ‖fan t v‖=‖t‖*‖v‖ := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (by positivity),fan_sq,mul_pow]

theorem plane_bound (v : Plane J) (i : J) : |v i|≤‖v‖ := by
  rw [←Real.norm_eq_abs]
  exact PiLp.norm_apply_le v i

theorem cmd_bounds (b : PanelCmd J) : |b.c|≤1 ∧ ‖b.v‖≤1 := by
  constructor
  · rw [←sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith only [b.unit,sq_nonneg ‖b.v‖]
  rw [←sq_le_sq₀ (norm_nonneg _) zero_le_one]
  linarith only [b.unit,sq_nonneg b.c]

end Wedge

section DualBlade

variable {J : Type} [Fintype J]

def fanEval (v : Plane J) (w : Blade J) : Plane J →ₗ[ℝ] ℝ where
  toFun t := ⟪w,fan t v⟫_ℝ
  map_add' t u := by
    have h : fan (t+u) v=fan t v+fan u v := by
      apply PiLp.ext
      rintro (_|⟨i,j,b⟩)
      · exact inner_add_left _ _ _
      simp only [fan,WithLp.ofLp_toLp,PiLp.add_apply]
      ring
    rw [h,inner_add_right]
  map_smul' c t := by
    have h : fan (c • t) v=c • fan t v := by
      apply PiLp.ext
      rintro (_|⟨i,j,b⟩)
      · exact real_inner_smul_left _ _ _
      simp only [fan,WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [h,real_inner_smul_right]
    rfl

def adjFan (v : Plane J) (w : Blade J) : Plane J :=
  WithLp.toLp 2 fun i => fanEval v w (EuclideanSpace.basisFun J ℝ i)

theorem adj_eval (v t : Plane J) (w : Blade J) :
    ⟪t,adjFan v w⟫_ℝ=⟪w,fan t v⟫_ℝ := by
  have he := congrArg (fanEval v w) ((EuclideanSpace.basisFun J ℝ).sum_repr t)
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,smul_eq_mul] at he
  rw [plane_product]
  exact he

theorem adj_norm (v : Plane J) (w : Blade J) : ‖adjFan v w‖≤‖v‖*‖w‖ := by
  rcases (norm_nonneg (adjFan v w)).eq_or_lt with h|h
  · rw [←h];positivity
  apply le_of_mul_le_mul_left _ h
  rw [←sq,←real_inner_self_eq_norm_sq,adj_eval]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [fan_norm]
  exact le_of_eq (by ring)

theorem fan_axis (t : Facing J) (s : ℝ) : fan t.v (s • t.v)=ray J s := by
  apply PiLp.ext
  rintro (_|⟨i,j,b⟩)
  · change ⟪t.v,s • t.v⟫_ℝ=s
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,t.norm]
    ring
  simp only [fan,ray,WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul]
  ring

end DualBlade

section KernelBlade

structure VectorReply (J : Type) [Fintype J] where
  u : ℝ
  w : Blade J

structure VectorTest (J : Type) [Fintype J] where
  first : Direction
  second : Bool → PanelCmd J
  out : Bool → Bool → VectorReply J

structure VectorTables (J : Type) [Fintype J] (M K L : Type) where
  first : M → Direction
  hand : M → Bool → K
  second : K → PanelCmd J
  save : K → Bool → L
  decode : L → VectorReply J
variable {J : Type} [Fintype J]

def vectorFirst (a : Direction) (U H z : Bool) :=
  (1+sg z*a.x*(8*sg U+32*sg H)/64)/2

def vectorLast (t : Facing J) (b : PanelCmd J) (i : Channel J) (S H y : Bool) :=
  (1+sg y*sg S*(ray J (4*b.c) i+6*sg H*fan t.v b.v i)/64)/2

def response (t : Facing J) (d : ℝ) (b : PanelCmd J) :=
  ray J (4*b.c)+(3*d) • fan t.v b.v

theorem response_zero (t : Facing J) (d : ℝ) (b : PanelCmd J) :
    response t d b none=4*b.c+3*d*⟪t.v,b.v⟫_ℝ := rfl

theorem response_sq (t : Facing J) (d : ℝ) (b : PanelCmd J) :
    ‖response t d b‖^2=16*b.c^2+9*d^2*‖b.v‖^2+24*d*b.c*⟪t.v,b.v⟫_ℝ := by
  rw [response,norm_add_sq_real,ray_sq,real_inner_smul_right,ray_inner,
    norm_smul,Real.norm_eq_abs,mul_pow (|3*d|),sq_abs,fan_sq,t.norm]
  change _+2*(3*d*(4*b.c*⟪t.v,b.v⟫_ℝ))+_=_
  ring

theorem vectorFirst_bounds (a : Direction) (U H z : Bool) :
    3/16≤vectorFirst a U H z ∧ vectorFirst a U H z≤13/16 := by
  cases U <;> cases H <;> cases z <;> norm_num [vectorFirst,sg] <;>
    constructor <;> linarith only [(direction_bound a).1.1,(direction_bound a).1.2]

theorem fan_cap (t : Facing J) (b : PanelCmd J) : ‖fan t.v b.v‖≤1 := by
  rw [fan_norm,t.norm,one_mul]
  exact (cmd_bounds b).2

theorem ray_cap (b : PanelCmd J) : ‖ray J (4*b.c)‖≤4 := by
  rw [ray_norm,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [(cmd_bounds b).1]

theorem vectorLast_bounds (t : Facing J) (b : PanelCmd J) (i : Channel J) (S H y : Bool) :
    27/64≤vectorLast t b i S H y ∧ vectorLast t b i S H y≤37/64 := by
  have he : |sg y*sg S*(ray J (4*b.c) i+6*sg H*fan t.v b.v i)|≤10 := by
    rw [abs_mul,abs_mul,sg_abs,sg_abs,one_mul,one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,sg_abs,abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith only [(plane_bound _ i).trans (ray_cap b),(plane_bound _ i).trans (fan_cap t b)]
  unfold vectorLast
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

theorem vector_normed (t : Facing J) (a : Direction) (b : PanelCmd J) (i : Channel J)
    (U S H : Bool) :
    vectorFirst a U H false+vectorFirst a U H true=1 ∧
    vectorLast t b i S H false+vectorLast t b i S H true=1 := by
  simp only [vectorFirst,vectorLast,show sg false= -1 from rfl,show sg true=1 from rfl]
  constructor <;> ring

end KernelBlade

section BladeMoments

variable {J : Type} [Fintype J]

/-- Moment weighted by the probability of the two receipts, at fixed I. -/
def bladeMoment (t : Facing J) (a : Direction) (b : PanelCmd J) (i : Channel J)
    (z y : Bool) (f : Bool → Bool → ℝ) :=
  fair fun U => fair fun S => fair fun H =>
    vectorFirst a U H z*vectorLast t b i S H y*f U S

theorem blade_affine (t : Facing J) (a : Direction) (b : PanelCmd J) (i : Channel J)
    (z y : Bool) (A B C : ℝ) :
    bladeMoment t a b i z y (fun U S => A+B*sg U+C*sg S)=
      (A+B*(8*sg z*a.x)/64+C*sg y*response t (sg z*a.x) b i/64)/4 := by
  have ha (d e r h : ℝ) :
      fair (fun U => fair fun S => fair fun H =>
        ((1+d*(8*sg U+32*sg H)/64)/2)*((1+e*sg S*(r+6*sg H*h)/64)/2)*
          (A+B*sg U+C*sg S))=(A+B*(8*d)/64+C*e*(r+3*d*h)/64)/4 := by
    norm_num [fair,show sg false= -1 from rfl,show sg true=1 from rfl]
    ring
  rw [mul_assoc (8:ℝ),response,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact ha _ _ _ _

theorem blade_probability (t : Facing J) (a : Direction) (b : PanelCmd J) (i : Channel J)
    (z y : Bool) : bladeMoment t a b i z y (fun _ _ => 1)=1/4 := by
  simpa using blade_affine t a b i z y 1 0 0

theorem posterior_first (t : Facing J) (a : Direction) (b : PanelCmd J) (i : Channel J)
    (z y : Bool) : 256*bladeMoment t a b i z y (fun U _ => sg U)=8*sg z*a.x := by
  have he := blade_affine t a b i z y 0 1 0
  simp at he
  rw [he]
  ring

theorem posterior_second (t : Facing J) (a : Direction) (b : PanelCmd J) (i : Channel J)
    (z y : Bool) :
    256*bladeMoment t a b i z y (fun _ S => sg S)=sg y*response t (sg z*a.x) b i := by
  have he := blade_affine t a b i z y 0 0 1
  simp at he
  rw [he]
  ring

theorem vectorFirst_single (a : Direction) (U z : Bool) :
    fair (fun H => vectorFirst a U H z)=(1+sg z*a.x*(8*sg U)/64)/2 := by
  simp only [vectorFirst,fair,show sg false= -1 from rfl,show sg true=1 from rfl]
  ring

theorem vectorLast_single (t : Facing J) (b : PanelCmd J) (i : Channel J) (S y : Bool) :
    fair (fun H => vectorLast t b i S H y)=(1+sg y*sg S*ray J (4*b.c) i/64)/2 := by
  simp only [vectorLast,fair,show sg false= -1 from rfl,show sg true=1 from rfl]
  ring

theorem vector_mixed (t : Facing J) (a : Direction) (b : PanelCmd J) (i : Channel J) :
    (∑ z : Bool, ∑ y : Bool,
      sg z*sg y*(64*bladeMoment t a b i z y (fun _ S => sg S))) =
    3*a.x*fan t.v b.v i := by
  have he (z y : Bool) :
      64*bladeMoment t a b i z y (fun _ S => sg S)=sg y*response t (sg z*a.x) b i/4 := by
    linarith only [posterior_second t a b i z y]
  simp only [he,Fintype.sum_bool,response,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  simp only [show sg false= -1 from rfl,show sg true=1 from rfl]
  ring

end BladeMoments

section BladeLoss

variable {J : Type} [Fintype J]

def channels (J : Type) [Fintype J] : ℝ := Fintype.card (Channel J)

theorem channels_pos (J : Type) [Fintype J] : 0<channels J := by
  unfold channels
  exact_mod_cast Fintype.card_pos

def bladeLoss (i : Channel J) (p : VectorReply J) (U S q : Bool) : ℝ :=
  if q then
    ‖(64*channels J*sg S) • EuclideanSpace.basisFun (Channel J) ℝ i-p.w‖^2/4096
  else (64*sg U-p.u)^2/4096

def bladeCharge (t : Facing J) (a : Direction) (b : PanelCmd J)
    (z y : Bool) (p : VectorReply J) (q : Bool) : ℝ :=
  (∑ i,bladeMoment t a b i z y (fun U S => bladeLoss i p U S q))/channels J

theorem blade_U (i : Channel J) (p : VectorReply J) (U S : Bool) :
    bladeLoss i p U S false =
    (1+p.u^2/4096)+(-p.u/32)*sg U+0*sg S := by
  change (64*sg U-p.u)^2/4096=_
  linarith only [sg_sq U]

theorem blade_W (i : Channel J) (p : VectorReply J) (U S : Bool) :
    bladeLoss i p U S true =
    (channels J^2+‖p.w‖^2/4096)+0*sg U+(-channels J*p.w i/32)*sg S := by
  simp only [bladeLoss,↓reduceIte]
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
    OrthonormalBasis.norm_eq_one,real_inner_smul_left,EuclideanSpace.basisFun_inner,mul_one,
    sq_abs,mul_pow,sg_sq]
  ring

theorem channels_mean (J : Type) [Fintype J] (c : ℝ) :
    (∑ _ : Channel J,c)/channels J=c := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_eq_iff (channels_pos J).ne']
  exact mul_comm _ _

theorem charge_U (t : Facing J) (a : Direction) (b : PanelCmd J)
    (z y : Bool) (p : VectorReply J) :
    bladeCharge t a b z y p false=
      (1+(p.u^2-2*p.u*(8*sg z*a.x))/4096)/4 := by
  simp only [bladeCharge,blade_U,blade_affine]
  simp only [zero_mul,zero_div,add_zero]
  rw [channels_mean]
  ring

theorem dot_mean (v w : Blade J) (A c : ℝ) :
    (∑ i : Channel J,(A+channels J*(c*(v i*w i))))/channels J=A+c*⟪v,w⟫_ℝ := by
  rw [Finset.sum_add_distrib,add_div,channels_mean,←Finset.mul_sum,←Finset.mul_sum,
    ←plane_product,mul_div_cancel_left₀ _ (channels_pos J).ne']

theorem charge_W (t : Facing J) (a : Direction) (b : PanelCmd J)
    (z y : Bool) (p : VectorReply J) :
    bladeCharge t a b z y p true=
      (channels J^2+(‖p.w‖^2-2*sg y*⟪p.w,response t (sg z*a.x) b⟫_ℝ)/4096)/4 := by
  simp only [bladeCharge,blade_W,blade_affine]
  simp only [zero_mul,zero_div,add_zero]
  refine Eq.trans ?_ ((dot_mean p.w (response t (sg z*a.x) b)
    ((channels J^2+‖p.w‖^2/4096)/4) (-sg y/8192)).trans (by ring))
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end BladeLoss

section BladeRisk

variable {J : Type} [Fintype J]

def bladeRiskQ (t : Facing J) (T : VectorTest J) (q : Bool) :=
  ∑ z,∑ y,bladeCharge t T.first (T.second z) z y (T.out z y) q

def bladeRisk (t : Facing J) (T : VectorTest J) := fair (bladeRiskQ t T)

def bladeRef (J : Type) [Fintype J] := (1+channels J^2)/2-89/8192

def bladeCost (t : Facing J) (T : VectorTest J) := 8192*(bladeRisk t T-bladeRef J)

def bladeMiss (t : Facing J) (d : ℝ) (b : PanelCmd J) (y : Bool) (p : VectorReply J) :=
  (p.u-8*d)^2+‖p.w-sg y • response t d b‖^2

def bladeLane (t : Facing J) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) :=
  89-64*d^2-‖response t d b‖^2+fair (fun y => bladeMiss t d b y (f y))

def bladeSlice (t : Facing J) (T : VectorTest J) (z : Bool) :=
  bladeLane t (sg z*T.first.x) (T.second z) (T.out z)

theorem blade_miss_expanded (t : Facing J) (d : ℝ) (b : PanelCmd J)
    (y : Bool) (p : VectorReply J) :
    bladeMiss t d b y p=
      (p.u-8*d)^2+‖p.w‖^2-2*sg y*⟪p.w,response t d b⟫_ℝ+‖response t d b‖^2 := by
  rw [bladeMiss,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,sg_abs,one_mul]
  ring

theorem blade_lane_charge (t : Facing J) (a : Direction) (b : PanelCmd J)
    (z : Bool) (f : Bool → VectorReply J) :
    8192*(fair (fun q => 2*∑ y,bladeCharge t a b z y (f y) q)-bladeRef J)=
      bladeLane t (sg z*a.x) b f := by
  simp only [fair,Fintype.sum_bool,charge_U,charge_W,bladeRef,bladeLane,blade_miss_expanded]
  ring

theorem blade_decomposition (t : Facing J) (T : VectorTest J) :
    bladeCost t T=fair (bladeSlice t T) := by
  unfold bladeCost bladeRisk bladeRiskQ bladeSlice
  simp only [←blade_lane_charge,fair,Fintype.sum_bool]
  ring

def bladeGap (t : Facing J) (d : ℝ) (b : PanelCmd J) :=
  (4:ℝ) • b.v-(3*d*b.c) • t.v

theorem blade_gap_sq (t : Facing J) (d : ℝ) (b : PanelCmd J) :
    ‖bladeGap t d b‖^2=16*‖b.v‖^2-24*d*b.c*⟪t.v,b.v⟫_ℝ+9*d^2*b.c^2 := by
  rw [bladeGap,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm,
    norm_smul,norm_smul,t.norm,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs]
  norm_num
  ring

theorem blade_gap_form (t : Facing J) (d : ℝ) (b : PanelCmd J) (f : Bool → VectorReply J) :
    bladeLane t d b f=73*(1-d^2)+‖bladeGap t d b‖^2+fair (fun y => bladeMiss t d b y (f y)) := by
  rw [bladeLane,response_sq,blade_gap_sq]
  linarith only [b.unit,congrArg (fun u => d^2*u) b.unit]

theorem field_bound (a : Direction) (z : Bool) : |sg z*a.x|≤1 := by
  rw [abs_mul,sg_abs,one_mul]
  exact abs_le.mpr (direction_bound a).1

theorem blade_miss_pos (t : Facing J) (d : ℝ) (b : PanelCmd J) (y : Bool)
    (p : VectorReply J) : 0≤bladeMiss t d b y p := by
  unfold bladeMiss
  positivity

theorem blade_lane_pos (t : Facing J) {d : ℝ} (hd : |d|≤1)
    (b : PanelCmd J) (f : Bool → VectorReply J) : 0≤bladeLane t d b f := by
  rw [blade_gap_form]
  apply add_nonneg _ (le_fair fun y => blade_miss_pos _ _ _ _ _)
  apply add_nonneg _ (sq_nonneg _)
  nlinarith only [sq_le_sq.mpr (hd.trans (le_abs_self 1))]

theorem blade_slice_pos (t : Facing J) (T : VectorTest J) (z : Bool) :
    0≤bladeSlice t T z := blade_lane_pos t (field_bound _ _) _ _

theorem blade_cost_pos (t : Facing J) (T : VectorTest J) :
    0≤bladeCost t T := by
  rw [blade_decomposition]
  exact le_fair (blade_slice_pos t T)

end BladeRisk

section BladeFixed

variable {J : Type} [Fintype J]

def fixedVector (a : Direction) (b : PanelCmd J)
    (f : Bool → Bool → VectorReply J) : VectorTest J := ⟨a,fun _ => b,f⟩

def fixedAnswer (t : Facing J) (a : Direction) (b : PanelCmd J)
    (z y : Bool) : VectorReply J := ⟨8*(sg z*a.x),sg y • response t (sg z*a.x) b⟩

def fixedVectorScore (a : Direction) (b : PanelCmd J) (q : Bool) :=
  if q then channels J^2-(16*b.c^2+9*a.x^2*‖b.v‖^2)/4096 else 1-64*a.x^2/4096

theorem best_U_charge (t : Facing J) (a : Direction) (b : PanelCmd J)
    (z y : Bool) (p : VectorReply J) :
    bladeCharge t a b z y p false =
    ((1-64*a.x^2/4096)+(p.u-8*(sg z*a.x))^2/4096)/4 := by
  rw [charge_U]
  linarith only [congrArg (fun x => x*a.x^2) (sg_sq z)]

theorem best_W_charge (t : Facing J) (a : Direction) (b : PanelCmd J)
    (z y : Bool) (p : VectorReply J) :
    bladeCharge t a b z y p true =
    ((channels J^2-‖response t (sg z*a.x) b‖^2/4096)+
      ‖p.w-sg y • response t (sg z*a.x) b‖^2/4096)/4 := by
  rw [charge_W,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,sg_abs,one_mul]
  ring

theorem vector_scores (t : Facing J) (a : Direction) (b : PanelCmd J) (q : Bool) :
    bladeRiskQ t (fixedVector a b (fixedAnswer t a b)) q=fixedVectorScore a b q := by
  cases q
  · simp only [bladeRiskQ,Fintype.sum_bool,fixedVector,fixedAnswer,best_U_charge,sub_self]
    simp [fixedVectorScore]
    ring
  simp only [bladeRiskQ,Fintype.sum_bool,fixedVector,fixedAnswer,best_W_charge,sub_self,
    norm_zero,response_sq]
  norm_num [sg,fixedVectorScore]
  ring

theorem vector_scores_le (t : Facing J) (a : Direction) (b : PanelCmd J) (q : Bool)
    (f : Bool → Bool → VectorReply J) :
    fixedVectorScore a b q≤bladeRiskQ t (fixedVector a b f) q := by
  rw [←vector_scores t]
  apply Finset.sum_le_sum
  intro z _
  apply Finset.sum_le_sum
  intro y _
  cases q
  · simp only [fixedVector,fixedAnswer,best_U_charge,sub_self]
    linarith only [sq_nonneg ((f z y).u-8*(sg z*a.x))]
  simp only [fixedVector,fixedAnswer,best_W_charge,sub_self,norm_zero]
  linarith only [sq_nonneg ‖(f z y).w-sg y • response t (sg z*a.x) b‖]

theorem best_static_gap (a : Direction) (b : PanelCmd J) :
    9≤8192*(fair (fixedVectorScore a b)-bladeRef J) := by
  norm_num [fair,fixedVectorScore,bladeRef]
  have ha := (show a.x^2≤1 by linarith only [a.norm,sq_nonneg a.y])
  linarith only [ha,b.unit,mul_le_mul_of_nonneg_right ha (sq_nonneg ‖b.v‖),sq_nonneg ‖b.v‖]

theorem static_lost (t : Facing J) (a : Direction) (b : PanelCmd J)
    (f : Bool → Bool → VectorReply J) : 9≤bladeCost t (fixedVector a b f) := by
  have he := fair_mono (fun q => vector_scores_le t a b q f)
  unfold bladeCost bladeRisk
  linarith only [he,best_static_gap a b]

def staticPanel (J : Type) [Fintype J] : PanelCmd J := ⟨1,0,by simp⟩

theorem static_reached (t : Facing J) :
    bladeCost t (fixedVector axis (staticPanel J) (fixedAnswer t axis (staticPanel J)))=9 := by
  simp only [bladeCost,bladeRisk,fair,vector_scores]
  norm_num [fixedVectorScore,staticPanel,axis,bladeRef]
  ring

end BladeFixed

end Feedback

#print axioms Feedback.ray_inner
#print axioms Feedback.inner_ray
#print axioms Feedback.ray_sq
#print axioms Feedback.ray_norm
#print axioms Feedback.plane_product
#print axioms Feedback.skew_sum
#print axioms Feedback.fan_sq
#print axioms Feedback.fan_norm
#print axioms Feedback.plane_bound
#print axioms Feedback.cmd_bounds
#print axioms Feedback.adj_eval
#print axioms Feedback.adj_norm
#print axioms Feedback.fan_axis
#print axioms Feedback.response_zero
#print axioms Feedback.response_sq
#print axioms Feedback.vectorFirst_bounds
#print axioms Feedback.fan_cap
#print axioms Feedback.ray_cap
#print axioms Feedback.vectorLast_bounds
#print axioms Feedback.vector_normed
#print axioms Feedback.blade_affine
#print axioms Feedback.blade_probability
#print axioms Feedback.posterior_first
#print axioms Feedback.posterior_second
#print axioms Feedback.vectorFirst_single
#print axioms Feedback.vectorLast_single
#print axioms Feedback.vector_mixed
#print axioms Feedback.channels_pos
#print axioms Feedback.blade_U
#print axioms Feedback.blade_W
#print axioms Feedback.channels_mean
#print axioms Feedback.charge_U
#print axioms Feedback.dot_mean
#print axioms Feedback.charge_W
#print axioms Feedback.blade_miss_expanded
#print axioms Feedback.blade_lane_charge
#print axioms Feedback.blade_decomposition
#print axioms Feedback.blade_gap_sq
#print axioms Feedback.blade_gap_form
#print axioms Feedback.field_bound
#print axioms Feedback.blade_miss_pos
#print axioms Feedback.blade_lane_pos
#print axioms Feedback.blade_slice_pos
#print axioms Feedback.blade_cost_pos
#print axioms Feedback.best_U_charge
#print axioms Feedback.best_W_charge
#print axioms Feedback.vector_scores
#print axioms Feedback.vector_scores_le
#print axioms Feedback.best_static_gap
#print axioms Feedback.static_lost
#print axioms Feedback.static_reached

import TwoSpectral

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Frame

/-- The coordinates correspond to the first task and the two components
of an effective second command. -/
abbrev V3 := EuclideanSpace ℝ (Fin 3)
abbrev V2 := EuclideanSpace ℝ (Fin 2)
abbrev V9 := PiLp 2 (fun _ : Fin 3 => V3)

def asAnswer (p : Report) : V2 := !₂[p.1,p.2]
def lastPair (x : V3) : V2 := !₂[x 1,x 2]

/-- The offset has zero first component. The two rows of the mixed
experiment are expressed in a singular frame (v, v-perpendicular). -/
structure Frame where
  v : Direction
  g : V3
  d : V3
  h : V3
  muted : g 0=0
  perp : ⟪d,h⟫_ℝ=0

def dominates (W : Frame) (κ : ℝ) := ‖W.h‖≤κ*‖W.d‖

def mild (W : Frame) :=
  |W.d 0|≤8 ∧ |W.h 0|≤2 ∧
  |W.g 1|+|W.g 2|+2*(|W.d 1|+|W.d 2|+|W.h 1|+|W.h 2|)≤24

def cosAt (v a : Direction) := a.x*v.x+a.y*v.y
def sinAt (v a : Direction) := a.y*v.x-a.x*v.y

def column (W : Frame) (a : Direction) : V3 :=
  cosAt W.v a • W.d + sinAt W.v a • W.h

def focus (W : Frame) (z : Bool) : V3 := W.g + sg z • W.d
def projectionAt (c : V3) (y : Bool) : V2 := !₂[c 0,sg y*‖lastPair c‖]

def tensor (g : V3) (a : Direction) (d : V3) : V9 := !₂[g,a.x • d,a.y • d]
def front (W : Frame) : V9 := tensor W.g W.v W.d

theorem frame_unit (v a : Direction) : cosAt v a^2+sinAt v a^2=1 := by
  unfold cosAt sinAt
  calc
    _ = (a.x^2+a.y^2)*(v.x^2+v.y^2) := by ring
    _ = 1 := by rw [a.norm,v.norm,one_mul]

theorem frame_cos (v : Direction) : cosAt v v=1 := by
  unfold cosAt
  linarith only [v.norm]

theorem frame_sin (v : Direction) : sinAt v v=0 := by unfold sinAt;ring

theorem column_self (W : Frame) : column W W.v=W.d := by
  rw [column,frame_cos,frame_sin,one_smul,zero_smul,add_zero]

theorem norm_two (x : V2) : ‖x‖^2=x 0^2+x 1^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

theorem norm_three (x : V3) : ‖x‖^2=x 0^2+x 1^2+x 2^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]

theorem inner_three (x y : V3) : ⟪x,y⟫_ℝ=x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [Real.inner_apply]

theorem norm_nine (x : V9) : ‖x‖^2=‖x 0‖^2+‖x 1‖^2+‖x 2‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]

theorem plane_energy (x : V3) : ‖lastPair x‖^2=x 1^2+x 2^2 := norm_two _

theorem projected_size (x : V3) (y : Bool) : ‖projectionAt x y‖=‖x‖ := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_two,norm_three]
  change x 0^2+(sg y*‖lastPair x‖)^2=_
  rw [mul_pow,sg_sq,plane_energy]
  ring

end Frame

section Beam

def beam (x : V3) (b : Direction) := x 1*b.x+x 2*b.y

theorem beam_add (x y : V3) (b : Direction) : beam (x+y) b=beam x b+beam y b := by
  simp only [beam,PiLp.add_apply]
  ring

theorem beam_scale (x : V3) (b : Direction) (r : ℝ) : beam (r • x) b=r*beam x b := by
  simp only [beam,PiLp.smul_apply,smul_eq_mul]
  ring

theorem beam_bound (x : V3) (b : Direction) : |beam x b|≤|x 1|+|x 2| := by
  have he := direction_bound b
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr he.1)
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr he.2)

def opening (W : Frame) (a : Direction) (U H R z : Bool) :=
  (1+sg z*(cosAt W.v a*(sg U*W.d 0+16*sg H)+
    sinAt W.v a*(sg U*W.h 0+16*sg R))/32)/2

def closing (W : Frame) (b : Direction) (V H R y : Bool) :=
  (1+sg y*sg V*(beam W.g b+2*sg H*beam W.d b+2*sg R*beam W.h b)/32)/2

theorem first_cap {W : Frame} (h : mild W) (U H R : Bool) :
    (sg U*W.d 0+16*sg H)^2+(sg U*W.h 0+16*sg R)^2≤900 := by
  obtain ⟨hd,hh,_⟩ := h
  have he : |sg U*W.d 0+16*sg H|≤24 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,sg_abs,sg_abs]
    norm_num
    linarith only [hd]
  have hf : |sg U*W.h 0+16*sg R|≤18 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,sg_abs,sg_abs]
    norm_num
    linarith only [hh]
  have hc := pow_le_pow_left₀ (abs_nonneg _) he 2
  have hj := pow_le_pow_left₀ (abs_nonneg _) hf 2
  rw [sq_abs] at hc hj
  linarith only [hc,hj]

theorem opening_noise {W : Frame} (h : mild W) (a : Direction) (U H R z : Bool) :
    1/32≤opening W a U H R z ∧ opening W a U H R z≤31/32 := by
  let p := sg U*W.d 0+16*sg H
  let q := sg U*W.h 0+16*sg R
  have hc : p^2+q^2≤900 := first_cap h U H R
  have hh : |sg z*(cosAt W.v a*p+sinAt W.v a*q)|≤30 := by
    rw [abs_mul,sg_abs,one_mul,←sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    have he : (cosAt W.v a*p+sinAt W.v a*q)^2+(cosAt W.v a*q-sinAt W.v a*p)^2=
        p^2+q^2 := by
      calc
        _ = (cosAt W.v a^2+sinAt W.v a^2)*(p^2+q^2) := by ring
        _ = _ := by rw [frame_unit,one_mul]
    linarith only [hc,he,sq_nonneg (cosAt W.v a*q-sinAt W.v a*p)]
  unfold p q at hh
  unfold opening
  constructor <;> linarith only [abs_le.mp hh]

theorem closing_noise {W : Frame} (h : mild W) (b : Direction) (V H R y : Bool) :
    1/8≤closing W b V H R y ∧ closing W b V H R y≤7/8 := by
  have he : |sg y*sg V*(beam W.g b+2*sg H*beam W.d b+2*sg R*beam W.h b)|≤24 := by
    rw [abs_mul,abs_mul,sg_abs,sg_abs,one_mul,one_mul]
    refine (abs_add_le _ _).trans ?_
    have hh := abs_add_le (beam W.g b) (2*sg H*beam W.d b)
    rw [abs_mul,abs_mul,sg_abs] at hh ⊢
    norm_num at hh ⊢
    linarith only [hh,beam_bound W.g b,beam_bound W.d b,beam_bound W.h b,h.2.2]
  unfold closing
  constructor <;> linarith only [abs_le.mp he]

theorem opening_law (W : Frame) (a : Direction) (U H R : Bool) :
    opening W a U H R false + opening W a U H R true=1 := by
  simp only [opening,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem closing_law (W : Frame) (b : Direction) (V H R : Bool) :
    closing W b V H R false + closing W b V H R true=1 := by
  simp only [closing,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

end Beam

section FrameMoment

def framePair (W : Frame) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) (F : Bool → Bool → ℝ) := fair fun H => fair fun R =>
  fair fun U => fair fun V => opening W a U H R z*closing W b V H R y*F U V

def openingBase (W : Frame) (a : Direction) (z H R : Bool) :=
  (1+sg z*(cosAt W.v a*sg H+sinAt W.v a*sg R)/2)/2

def closingBias (W : Frame) (b : Direction) (y H R : Bool) :=
  sg y*(beam W.g b+2*sg H*beam W.d b+2*sg R*beam W.h b)/64

def returnAt (W : Frame) (a : Direction) (z : Bool) :=
  W.g + sg z • column W a

theorem opening_split (W : Frame) (a : Direction) (z U H R : Bool) :
    opening W a U H R z=openingBase W a z H R+sg U*(sg z*column W a 0/64) := by
  simp only [opening,openingBase,column,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem closing_split (W : Frame) (b : Direction) (y V H R : Bool) :
    closing W b V H R y=1/2+sg V*closingBias W b y H R := by
  unfold closing closingBias
  ring

theorem opening_marginal (W : Frame) (a : Direction) (U z : Bool) :
    (fair fun H => fair fun R => opening W a U H R z)=
      (1+sg z*sg U*column W a 0/32)/2 := by
  simp only [fair,opening_split,openingBase,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem closing_marginal (W : Frame) (b : Direction) (V y : Bool) :
    (fair fun H => fair fun R => closing W b V H R y)=(1+sg y*sg V*beam W.g b/32)/2 := by
  simp only [fair,closing,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem frame_joint (W : Frame) (a : Direction) (z : Bool) (b : Direction) (y : Bool) :
    (fair fun H => fair fun R => openingBase W a z H R*closingBias W b y H R)=
      sg y*beam (returnAt W a z) b/128 := by
  simp only [fair,openingBase,closingBias,returnAt,column,beam_add,beam_scale,
    show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem frame_moment (W : Frame) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) (A B C : ℝ) :
    framePair W a z b y (fun U V => A+sg U*B+sg V*C)=
      A/4+sg z*column W a 0*B/128+sg y*beam (returnAt W a z) b*C/128 := by
  unfold framePair
  simp_rw [opening_split,closing_split,sum_signs]
  have he := frame_joint W a z b y
  simp only [fair,openingBase,show sg false= -1 by rfl,show sg true=1 by rfl] at he ⊢
  linarith only [congrArg (fun c : ℝ => c*C) he]

theorem frame_uniform (W : Frame) (a : Direction) (z : Bool) (b : Direction) (y : Bool) :
    framePair W a z b y (fun _ _ => 1)=1/4 := by
  simpa only [mul_zero,zero_div,add_zero] using frame_moment W a z b y 1 0 0

theorem frame_u (W : Frame) (a : Direction) (z : Bool) (b : Direction) (y : Bool) :
    framePair W a z b y (fun U _ => sg U)=sg z*column W a 0/128 := by
  simpa only [mul_zero,mul_one,zero_div,zero_add,add_zero] using frame_moment W a z b y 0 1 0

theorem frame_v (W : Frame) (a : Direction) (z : Bool) (b : Direction) (y : Bool) :
    framePair W a z b y (fun _ V => sg V)=sg y*beam (returnAt W a z) b/128 := by
  simpa only [mul_zero,mul_one,zero_div,zero_add,add_zero] using frame_moment W a z b y 0 0 1

theorem frame_mixed (W : Frame) (a b : Direction) :
    (∑ z : Bool, ∑ y : Bool,sg z*sg y*framePair W a z b y (fun _ V => sg V))=
      beam (column W a) b/32 := by
  simp only [Fintype.sum_bool,frame_v,returnAt,beam_add,beam_scale,
    show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

end FrameMoment

section FramePrice

def frameRisk (W : Frame) (T : Test) :=
  ∑ z : Bool, ∑ y : Bool, framePair W T.a z (T.b z) y
    (fun U V => squareLate U V (T.output z y))

def frameValue (W : Frame) := 1-(‖W.g‖^2+‖W.d‖^2)/2048

def expectationFee (W : Frame) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) (p : Report) :=
  ‖W.g‖^2+‖W.d‖^2+p.1^2+p.2^2-2*p.1*sg z*column W a 0-
    2*p.2*sg y*beam (returnAt W a z) b

def tap (b : Direction) (f : Bool → Report) : V3 := !₂[level f,biasX b f,biasY b f]

def fired (T : Test) (z : Bool) := tap (T.b z) (T.output z)

def branchCost (W : Frame) (T : Test) (z : Bool) :=
  ‖fired T z-W.g‖^2+‖W.d‖^2-2*sg z*⟪fired T z-W.g,column W T.a⟫_ℝ+
    surplus (T.output z)

def frameGap (W : Frame) (T : Test) := fair (branchCost W T)

theorem frame_loss (W : Frame) (a : Direction) (z : Bool)
    (b : Direction) (y : Bool) (p : Report) :
    framePair W a z b y (fun U V => squareLate U V p)=
      frameValue W/4+expectationFee W a z b y p/8192 := by
  simp_rw [square_linear]
  rw [frame_moment]
  unfold frameValue expectationFee
  ring

theorem tap_norm (b : Direction) (f : Bool → Report) :
    ‖tap b f‖^2=level f^2+amplitude f^2 := by
  rw [norm_three]
  change level f^2+biasX b f^2+biasY b f^2=_
  rw [add_assoc,vector_norm]

theorem tap_dot (b : Direction) (f : Bool → Report) (x : V3) :
    ⟪tap b f,x⟫_ℝ=level f*x 0+amplitude f*beam x b := by
  rw [inner_three]
  change level f*x 0+biasX b f*x 1+biasY b f*x 2=_
  unfold biasX biasY beam
  ring

theorem expected_charge (W : Frame) (T : Test) (z : Bool) :
    (fair fun y => expectationFee W T.a z (T.b z) y (T.output z y))=
      branchCost W T z-2*sg z*⟪W.g,column W T.a⟫_ℝ := by
  simp only [fair,expectationFee,branchCost,norm_sub_sq_real,inner_sub_left,
    fired,tap_norm,tap_dot,returnAt,beam_add,beam_scale,level,amplitude,surplus,
    W.muted,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem frame_normalize (W : Frame) (T : Test) :
    frameRisk W T=frameValue W+frameGap W T/2048 := by
  have h₀ := expected_charge W T false
  have h₁ := expected_charge W T true
  simp only [frameRisk,Fintype.sum_bool,frame_loss,frameGap,fair,
    show sg false= -1 by rfl,show sg true=1 by rfl] at h₀ h₁ ⊢
  linarith only [h₀,h₁]

end FramePrice

section Deviation

/-- Fixed z. Signed effective second plan after subtracting the common offset. -/
def signedTap (W : Frame) (T : Test) (z : Bool) := sg z • (fired T z-W.g)

def residueAt (W : Frame) (T : Test) (z : Bool) :=
  signedTap W T z-cosAt W.v T.a • W.d

def miss (W : Frame) (T : Test) (z : Bool) :=
  ‖residueAt W T z‖^2+(sinAt W.v T.a*‖W.d‖)^2

def load (W : Frame) (T : Test) (z : Bool) := miss W T z+surplus (T.output z)

theorem miss_nonneg (W : Frame) (T : Test) (z : Bool) : 0≤miss W T z := by
  unfold miss
  positivity

theorem load_nonneg (W : Frame) (T : Test) (z : Bool) : 0≤load W T z :=
  add_nonneg (miss_nonneg _ _ _) (surplus_nonneg _)

theorem scaled_sq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : ℝ) (x : X) : ‖s • x‖^2=s^2*‖x‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem miss_expand (W : Frame) (T : Test) (z : Bool) :
    miss W T z=‖fired T z-W.g‖^2+‖W.d‖^2-
      2*sg z*cosAt W.v T.a*⟪fired T z-W.g,W.d⟫_ℝ := by
  rw [miss,residueAt,signedTap,norm_sub_sq_real,scaled_sq,scaled_sq,sg_sq,
    real_inner_smul_left,real_inner_smul_right]
  linarith only [congrArg (fun c : ℝ => c*‖W.d‖^2) (frame_unit W.v T.a)]

theorem branch_expand (W : Frame) (T : Test) (z : Bool) :
    branchCost W T z=load W T z-2*⟪residueAt W T z,sinAt W.v T.a • W.h⟫_ℝ := by
  simp only [branchCost,load,miss_expand,residueAt,signedTap,column,inner_add_right,
    inner_sub_left,real_inner_smul_right,real_inner_smul_left,W.perp]
  ring

theorem cross_bound {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {κ t : ℝ}
    {y : X} (x : X) (hκ : 0≤κ) (h : ‖y‖≤κ*|t|) :
    |2*⟪x,y⟫_ℝ|≤κ*(‖x‖^2+t^2) := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := (abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have hs := mul_nonneg hκ (sq_nonneg (‖x‖-|t|))
  rw [sub_sq,sq_abs] at hs
  linarith only [he,hs]

theorem branch_cross {W : Frame} {κ : ℝ} (hκ : 0≤κ) (hw : dominates W κ)
    (T : Test) (z : Bool) :
    |2*⟪residueAt W T z,sinAt W.v T.a • W.h⟫_ℝ|≤κ*load W T z := by
  refine le_trans (b:=κ*miss W T z) ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (surplus_nonneg _)) hκ)
  apply cross_bound _ hκ
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _),mul_left_comm κ]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)

theorem branch_control {W : Frame} {κ : ℝ} (hκ : 0≤κ) (hw : dominates W κ)
    (T : Test) (z : Bool) :
    (1-κ)*load W T z≤branchCost W T z ∧ branchCost W T z≤(1+κ)*load W T z := by
  rw [branch_expand]
  constructor <;> linarith only [abs_le.mp (branch_cross hκ hw T z)]

end Deviation

section TensorFee

def commonTap (T : Test) := (1/2:ℝ) • (fired T true+fired T false)

def signedRow (T : Test) := (1/2:ℝ) • (fired T true-fired T false)

def devicePoint (T : Test) := tensor (commonTap T) T.a (signedRow T)

def spill (T : Test) := fair fun z => surplus (T.output z)

def mismatchFee (W : Frame) (T : Test) := dist (devicePoint T) (front W)^2+spill T

theorem spill_nonneg (T : Test) : 0≤spill T := le_fair fun _ => surplus_nonneg _

theorem tensor_sq (g u : V3) (a v : Direction) (p d : V3) :
    dist (tensor g a p) (tensor u v d)^2=
      ‖g-u‖^2+‖p‖^2+‖d‖^2-2*cosAt v a*⟪p,d⟫_ℝ := by
  rw [dist_eq_norm_sub,norm_nine]
  change ‖g-u‖^2+‖a.x • p-v.x • d‖^2+‖a.y • p-v.y • d‖^2=_
  simp only [norm_sub_sq_real,scaled_sq,real_inner_smul_left,real_inner_smul_right,cosAt]
  linarith only [congrArg (fun c : ℝ => c*‖p‖^2) a.norm,
    congrArg (fun c : ℝ => c*‖d‖^2) v.norm]

theorem front_sq (W : Frame) (T : Test) :
    dist (devicePoint T) (front W)^2=fair (miss W T) := by
  rw [devicePoint,front,tensor_sq]
  simp only [commonTap,signedRow,fair,miss_expand,norm_sub_sq_real,norm_add_sq_real,
    real_inner_smul_left,inner_add_left,inner_sub_left,scaled_sq,
    show sg true=1 by rfl,show sg false= -1 by rfl]
  ring

theorem fee_average (W : Frame) (T : Test) : mismatchFee W T=fair (load W T) := by
  rw [mismatchFee,front_sq]
  unfold spill load fair
  ring

theorem two_sided {W : Frame} {κ : ℝ} (hκ : 0≤κ) (hw : dominates W κ) (T : Test) :
    (1-κ)*mismatchFee W T≤frameGap W T ∧ frameGap W T≤(1+κ)*mismatchFee W T := by
  rw [fee_average,←fair_factor,←fair_factor]
  exact ⟨fair_mono fun z => (branch_control hκ hw T z).1,
    fair_mono fun z => (branch_control hκ hw T z).2⟩

theorem frame_lower {W : Frame} {κ : ℝ} (hκ : 0≤κ) (hl : κ≤1) (hw : dominates W κ)
    (T : Test) : 0≤frameGap W T :=
  (mul_nonneg (sub_nonneg.mpr hl) (add_nonneg (sq_nonneg _) (spill_nonneg T))).trans
    (two_sided hκ hw T).1

theorem frame_zero {W : Frame} {κ : ℝ} (hκ : 0≤κ) (hl : κ<1) (hw : dominates W κ)
    (T : Test) : frameGap W T=0 ↔ devicePoint T=front W ∧ spill T=0 := by
  obtain ⟨ha,hb⟩ := two_sided hκ hw T
  constructor
  · intro he
    have hh : mismatchFee W T≤0 :=
      nonpos_of_mul_nonpos_right (ha.trans he.le) (sub_pos.mpr hl)
    unfold mismatchFee at hh
    have hsq := sq_nonneg (dist (devicePoint T) (front W))
    refine ⟨dist_eq_zero.mp ?_,by linarith only [hh,hsq,spill_nonneg T]⟩
    exact sq_eq_zero_iff.mp (by linarith only [hh,spill_nonneg T,hsq])
  rintro ⟨ht,hs⟩
  unfold mismatchFee at ha hb
  rw [ht,dist_self,hs] at ha hb
  linarith only [ha,hb]

end TensorFee

section FrameOracle

open Classical in
def face (c : V3) : Direction :=
  if h : 0<‖lastPair c‖ then
    ⟨c 1/‖lastPair c‖,c 2/‖lastPair c‖,by
      rw [div_pow,div_pow,←add_div,←plane_energy,div_self (by positivity)]⟩
  else axis

def emit (c : V3) (y : Bool) : Report := (c 0,sg y*‖lastPair c‖)

theorem face_left (c : V3) : ‖lastPair c‖*(face c).x=c 1 := by
  unfold face
  split
  · next h =>
      dsimp
      field_simp
  · next h =>
      have he := le_antisymm (not_lt.mp h) (norm_nonneg _)
      have hu := plane_energy c
      rw [he] at hu ⊢
      rw [zero_mul]
      nlinarith only [hu,sq_nonneg (c 2)]

theorem face_right (c : V3) : ‖lastPair c‖*(face c).y=c 2 := by
  unfold face
  split
  · next h =>
      dsimp
      field_simp
  · next h =>
      have he := le_antisymm (not_lt.mp h) (norm_nonneg _)
      have hu := plane_energy c
      rw [he] at hu ⊢
      rw [zero_mul]
      nlinarith only [hu,sq_nonneg (c 1)]

theorem dist_three (p q : V3) :
    dist p q^2=(p 0-q 0)^2+(p 1-q 1)^2+(p 2-q 2)^2 := by
  rw [dist_eq_norm_sub,norm_three]
  rfl

theorem dist_two (p q : V2) : dist p q^2=(p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [dist_eq_norm_sub,norm_two]
  rfl

theorem tap_isometry (c : V3) (f : Bool → Report) :
    dist (tap (face c) f) c^2+surplus f=
      fair (fun y => dist (asAnswer (f y)) (projectionAt c y)^2) := by
  rw [dist_three]
  simp only [fair,dist_two]
  change (level f-c 0)^2+(amplitude f*(face c).x-c 1)^2+
    (amplitude f*(face c).y-c 2)^2+surplus f=
      (((f false).1-c 0)^2+((f false).2-sg false*‖lastPair c‖)^2+
        (((f true).1-c 0)^2+((f true).2-sg true*‖lastPair c‖)^2))/2
  rw [←face_left c,←face_right c]
  have hh := congrArg (fun t : ℝ => (amplitude f-‖lastPair c‖)^2*t) (face c).norm
  simp only [level,amplitude,surplus,show sg false= -1 by rfl,show sg true=1 by rfl] at hh ⊢
  linarith only [hh]

theorem miss_at {T : Test} {W : Frame} (h : T.a=W.v) (z : Bool) :
    miss W T z=dist (fired T z) (focus W z)^2 := by
  rw [miss_expand,h,frame_cos,focus,dist_eq_norm_sub,←sub_sub,norm_sub_sq_real (fired T z-W.g),
    real_inner_smul_right,scaled_sq,sg_sq]
  ring

def fullTest (W : Frame) : Test :=
  ⟨W.v,fun z => face (focus W z),fun z => emit (focus W z)⟩

theorem full_gap (W : Frame) : frameGap W (fullTest W)=0 := by
  have hh (z : Bool) : branchCost W (fullTest W) z=0 := by
    rw [branch_expand,load,miss_at (show (fullTest W).a=W.v from rfl)]
    have he := tap_isometry (focus W z) (emit (focus W z))
    have ht (c : V3) (y) : asAnswer (emit c y)=projectionAt c y := rfl
    simp only [ht,dist_self,zero_pow (by norm_num : 2≠0),fair_const] at he
    change dist (tap (face (focus W z)) (emit (focus W z))) (focus W z)^2+
      surplus (emit (focus W z))-2*⟪_,sinAt W.v W.v • W.h⟫_ℝ=0
    rw [he,frame_sin,zero_smul,inner_zero_right]
    ring
  simp [frameGap,fair,hh]

theorem frame_reference {W : Frame} {κ : ℝ} (hκ : 0≤κ) (hl : κ≤1) (hw : dominates W κ)
    (T : Test) :
    frameRisk W (fullTest W)=frameValue W ∧ frameValue W≤frameRisk W T := by
  rw [frame_normalize,frame_normalize,full_gap]
  constructor <;> linarith only [frame_lower hκ hl hw T]

theorem common_optimum {W U : Frame} {κ : ℝ} (hκ : 0≤κ) (hl : κ<1) (hw : dominates W κ)
    (hu : dominates U κ) :
    (∃ T,frameGap W T=0 ∧ frameGap U T=0) ↔ front W=front U := by
  constructor
  · rintro ⟨T,ha,hb⟩
    exact ((frame_zero hκ hl hw T).mp ha).1.symm.trans ((frame_zero hκ hl hu T).mp hb).1
  intro h
  obtain ⟨ha,hb⟩ := (frame_zero hκ hl hw _).mp (full_gap W)
  exact ⟨fullTest W,full_gap W,(frame_zero hκ hl hu _).mpr ⟨ha.trans h,hb⟩⟩

end FrameOracle

section Angular

def positiveTag (t : ℝ) : Bool := decide (0≤t)

theorem orient_left (t : ℝ) : sg (positiveTag t)*t=|t| := by
  by_cases ht : 0≤t
  · simp [positiveTag,sg,ht,abs_of_nonneg ht]
  simp [positiveTag,sg,ht,abs_of_neg (not_le.mp ht)]

theorem orient_width (v a : Direction) :
    (cosAt v a-sg (positiveTag (cosAt v a)))^2≤sinAt v a^2 := by
  have hu := frame_unit v a
  have he : |cosAt v a|≤1 := by
    rw [←sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith only [hu,sq_nonneg (sinAt v a)]
  have ht := mul_le_of_le_one_right (abs_nonneg (cosAt v a)) he
  rw [←pow_two,sq_abs] at ht
  linarith only [hu,ht,orient_left (cosAt v a),sg_sq (positiveTag (cosAt v a))]

theorem quad_triangle {X : Type} [PseudoMetricSpace X] (x y z : X) :
    dist x z^2≤2*(dist x y^2+dist y z^2) := by
  have hh := pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
  linarith only [hh,sq_nonneg (dist x y-dist y z)]

theorem angle_near (W : Frame) (T : Test) (z : Bool) :
    dist (signedTap W T z) (sg (positiveTag (cosAt W.v T.a)) • W.d)^2≤2*miss W T z := by
  refine (quad_triangle _ (cosAt W.v T.a • W.d) _).trans ?_
  rw [dist_eq_norm_sub,dist_eq_norm_sub,←sub_smul,scaled_sq,miss,residueAt,mul_pow]
  have hh := mul_le_mul_of_nonneg_right (orient_width W.v T.a) (sq_nonneg ‖W.d‖)
  linarith only [hh]

def chooseZ (W : Frame) (T : Test) (r : Bool) :=
  polarity (positiveTag (cosAt W.v T.a)) r

theorem focus_near (W : Frame) (T : Test) (r : Bool) :
    dist (fired T (chooseZ W T r)) (focus W r)^2≤2*miss W T (chooseZ W T r) := by
  let z := chooseZ W T r
  have he : sg z*sg r=sg (positiveTag (cosAt W.v T.a)) := by
    unfold z chooseZ
    rw [sg_polarity,mul_assoc,←pow_two,sg_sq,mul_one]
  have hs := angle_near W T z
  rw [dist_eq_norm_sub,←he,signedTap,mul_smul,←smul_sub,scaled_sq,sg_sq,one_mul] at hs
  rw [focus,dist_eq_norm_sub,←sub_sub]
  exact hs

theorem projected_lip (x u : V3) (y : Bool) :
    dist (projectionAt x y) (projectionAt u y)≤dist x u := by
  rw [←sq_le_sq₀ dist_nonneg dist_nonneg,dist_two,dist_three,add_assoc ((x 0-u 0)^2)]
  change (x 0-u 0)^2+(sg y*‖lastPair x‖-sg y*‖lastPair u‖)^2≤_
  rw [←mul_sub,mul_pow,sg_sq,one_mul]
  have hd := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (lastPair x) (lastPair u)) 2
  rw [sq_abs,norm_two] at hd
  exact add_le_add_right hd _

def chooseY (f : Bool → Report) (y : Bool) := polarity (positiveTag (amplitude f)) y

theorem tap_radius (b : Direction) (f : Bool → Report) :
    ‖lastPair (tap b f)‖=|amplitude f| := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),plane_energy,sq_abs]
  exact vector_norm b f

theorem saved_dist (b : Direction) (f : Bool → Report) (y : Bool) :
    dist (asAnswer (f (chooseY f y))) (projectionAt (tap b f) y)^2=surplus f := by
  rw [dist_two]
  change ((f (chooseY f y)).1-level f)^2+
    ((f (chooseY f y)).2-sg y*‖lastPair (tap b f)‖)^2=_
  rw [tap_radius,←orient_left]
  unfold chooseY
  cases positiveTag (amplitude f) <;> cases y <;>
    norm_num [sg,polarity,level,amplitude,surplus] <;> ring

end Angular

section Radii

theorem load_limited (W : Frame) (T : Test) (z : Bool) :
    load W T z≤2*mismatchFee W T := by
  rw [fee_average,fair_reindex _ z]
  linarith only [load_nonneg W T (!z)]

theorem early_radius {W : Frame} {T : Test} {δ : ℝ} (hδ : 0≤δ)
    (h : mismatchFee W T≤δ^2) : dist (front W) (devicePoint T)≤δ := by
  rw [dist_comm,←sq_le_sq₀ dist_nonneg hδ]
  unfold mismatchFee at h
  linarith only [h,spill_nonneg T]

theorem middle_radius {W : Frame} {T : Test} {δ : ℝ} (hδ : 0≤δ)
    (h : mismatchFee W T≤δ^2) (r : Bool) :
    dist (focus W r) (fired T (chooseZ W T r))≤2*δ := by
  rw [dist_comm,←sq_le_sq₀ dist_nonneg (by positivity)]
  have hh := load_limited W T (chooseZ W T r)
  unfold load at hh
  linarith only [focus_near W T r,hh,h,surplus_nonneg (T.output (chooseZ W T r))]

theorem final_radius {W : Frame} {T : Test} {δ : ℝ} (hδ : 0≤δ)
    (h : mismatchFee W T≤δ^2) (r y : Bool) :
    dist (projectionAt (focus W r) y)
      (asAnswer (T.output (chooseZ W T r) (chooseY (T.output (chooseZ W T r)) y)))≤3*δ := by
  let z := chooseZ W T r
  rw [dist_comm,←sq_le_sq₀ dist_nonneg (by positivity)]
  refine (quad_triangle _ (projectionAt (fired T z) y) _).trans ?_
  have he := (pow_le_pow_left₀ dist_nonneg (projected_lip (fired T z) (focus W r) y) 2).trans
    (focus_near W T r)
  have hh := load_limited W T z
  unfold load at hh
  have hs := saved_dist (T.b z) (T.output z) y
  unfold fired at he ⊢
  unfold z at hh he hs ⊢
  linarith only [hs,he,hh,h,sq_nonneg δ,surplus_nonneg (T.output (chooseZ W T r))]

theorem budget_fee {W : Frame} {T : Test} {κ δ : ℝ} (hκ : 0≤κ)
    (hl : κ<1) (hw : dominates W κ) (h : frameGap W T≤(1-κ)*δ^2) :
    mismatchFee W T≤δ^2 :=
  (mul_le_mul_iff_right₀ (sub_pos.mpr hl)).mp ((two_sided hκ hw T).1.trans h)

end Radii

end Feedback

#print axioms Feedback.frame_unit
#print axioms Feedback.frame_cos
#print axioms Feedback.frame_sin
#print axioms Feedback.column_self
#print axioms Feedback.norm_two
#print axioms Feedback.norm_three
#print axioms Feedback.inner_three
#print axioms Feedback.norm_nine
#print axioms Feedback.plane_energy
#print axioms Feedback.projected_size
#print axioms Feedback.beam_add
#print axioms Feedback.beam_scale
#print axioms Feedback.beam_bound
#print axioms Feedback.first_cap
#print axioms Feedback.opening_noise
#print axioms Feedback.closing_noise
#print axioms Feedback.opening_law
#print axioms Feedback.closing_law
#print axioms Feedback.opening_split
#print axioms Feedback.closing_split
#print axioms Feedback.opening_marginal
#print axioms Feedback.closing_marginal
#print axioms Feedback.frame_joint
#print axioms Feedback.frame_moment
#print axioms Feedback.frame_uniform
#print axioms Feedback.frame_u
#print axioms Feedback.frame_v
#print axioms Feedback.frame_mixed
#print axioms Feedback.frame_loss
#print axioms Feedback.tap_norm
#print axioms Feedback.tap_dot
#print axioms Feedback.expected_charge
#print axioms Feedback.frame_normalize
#print axioms Feedback.miss_nonneg
#print axioms Feedback.load_nonneg
#print axioms Feedback.scaled_sq
#print axioms Feedback.miss_expand
#print axioms Feedback.branch_expand
#print axioms Feedback.cross_bound
#print axioms Feedback.branch_cross
#print axioms Feedback.branch_control
#print axioms Feedback.spill_nonneg
#print axioms Feedback.tensor_sq
#print axioms Feedback.front_sq
#print axioms Feedback.fee_average
#print axioms Feedback.two_sided
#print axioms Feedback.frame_lower
#print axioms Feedback.frame_zero
#print axioms Feedback.face_left
#print axioms Feedback.face_right
#print axioms Feedback.dist_three
#print axioms Feedback.dist_two
#print axioms Feedback.tap_isometry
#print axioms Feedback.miss_at
#print axioms Feedback.full_gap
#print axioms Feedback.frame_reference
#print axioms Feedback.common_optimum
#print axioms Feedback.orient_left
#print axioms Feedback.orient_width
#print axioms Feedback.quad_triangle
#print axioms Feedback.angle_near
#print axioms Feedback.focus_near
#print axioms Feedback.projected_lip
#print axioms Feedback.tap_radius
#print axioms Feedback.saved_dist
#print axioms Feedback.load_limited
#print axioms Feedback.early_radius
#print axioms Feedback.middle_radius
#print axioms Feedback.final_radius
#print axioms Feedback.budget_fee

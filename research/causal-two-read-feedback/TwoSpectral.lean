import TwoResolution

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Spectral

/-- A second experiment keeps unit vector commands and squared late reports.
Both gains and reports are expressed in units of 1/32. -/
structure Direction where
  x : ℝ
  y : ℝ
  norm : x^2+y^2=1

abbrev Report := ℝ × ℝ

structure Test where
  a : Direction
  b : Bool → Direction
  output : Bool → Bool → Report

structure SDevice (M K L : Type) where
  first : M → Direction
  write : M → Bool → K
  next : K → Direction
  save : K → Bool → L
  answer : L → Report

variable {M K L : Type}

def reported (D : SDevice M K L) (j : K) (y : Bool) :=
  D.answer (D.save j y)

def testRow (D : SDevice M K L) (m : M) : Test :=
  ⟨D.first m,fun z => D.next (D.write m z),fun z => reported D (D.write m z)⟩

def ripple (x : ℝ) := 2*x-1

def scaleAt (x : ℝ) := 3+ripple x

def command (a : Direction) (U H z : Bool) :=
  (1+sg z*a.x*(8*sg U+16*sg H)/32)/2

def receive (x : ℝ) (e : Bool) (b : Direction) (V H y : Bool) :=
  (1+sg y*sg V*(4*b.x+2*sg e*sg H*scaleAt x*b.y)/32)/2

def replyGain (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction) :=
  4*b.x+sg e*sg z*a.x*scaleAt x*b.y

def axis : Direction := ⟨1,0,by norm_num⟩

theorem direction_bound (a : Direction) : bounded a.x ∧ bounded a.y := by
  constructor
  · constructor <;> nlinarith only [a.norm,sq_nonneg a.y,sq_nonneg (a.x-1),sq_nonneg (a.x+1)]
  constructor <;> nlinarith only [a.norm,sq_nonneg a.x,sq_nonneg (a.y-1),sq_nonneg (a.y+1)]

theorem ripple_range {x : ℝ} (h : unitPt x) : bounded (ripple x) := by
  unfold ripple
  constructor <;> linarith only [h.1,h.2]

theorem scale_range {x : ℝ} (h : unitPt x) : 2≤scaleAt x ∧ scaleAt x≤4 := by
  unfold scaleAt
  constructor <;> linarith only [(ripple_range h).1,(ripple_range h).2]

theorem ripple_onto {t : ℝ} (h : bounded t) : ∃ x,unitPt x ∧ ripple x=t :=
  ⟨(t+1)/2,⟨by linarith only [h.1],by linarith only [h.2]⟩,by unfold ripple;ring⟩

theorem sg_abs (z : Bool) : |sg z|=1 := by cases z <;> norm_num [sg]

theorem command_noise (a : Direction) (U H z : Bool) :
    1/8≤command a U H z ∧ command a U H z≤7/8 := by
  have h : |sg z*a.x*(8*sg U+16*sg H)|≤24 := by
    rw [abs_mul,abs_mul,sg_abs,one_mul]
    refine (mul_le_mul (abs_le.mpr (direction_bound a).1)
      (abs_add_le (8*sg U) (16*sg H)) (abs_nonneg _) zero_le_one).trans ?_
    rw [abs_mul,abs_mul,sg_abs,sg_abs]
    norm_num
  unfold command
  constructor <;> linarith only [abs_le.mp h]

theorem receive_noise {x : ℝ} (h : unitPt x) (e : Bool) (b : Direction) (V H y : Bool) :
    1/4≤receive x e b V H y ∧ receive x e b V H y≤3/4 := by
  have he := scale_range h
  have hu : |scaleAt x*b.y|≤4 := by
    rw [abs_mul,abs_of_pos (show 0<scaleAt x by linarith only [he])]
    exact (mul_le_of_le_one_right (by linarith only [he])
      (abs_le.mpr (direction_bound b).2)).trans he.2
  have hh : |sg y*sg V*(4*b.x+2*sg e*sg H*scaleAt x*b.y)|≤12 := by
    rw [abs_mul,abs_mul,sg_abs,sg_abs,one_mul,one_mul,
      mul_assoc (2*sg e*sg H)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (2*sg e*sg H),abs_mul (2*sg e),abs_mul 2,sg_abs,sg_abs]
    norm_num
    rw [abs_mul] at hu
    linarith only [hu,abs_le.mpr (direction_bound b).1]
  unfold receive
  constructor <;> linarith only [abs_le.mp hh]

theorem command_norm (a : Direction) (U H : Bool) :
    command a U H false+command a U H true=1 := by
  norm_num [command,sg]
  ring

theorem receive_norm (x : ℝ) (e : Bool) (b : Direction) (V H : Bool) :
    receive x e b V H false+receive x e b V H true=1 := by
  simp only [receive,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

end Spectral

section Moments

def rawBias (x : ℝ) (e : Bool) (b : Direction) (y H : Bool) :=
  sg y*(4*b.x+2*sg e*sg H*scaleAt x*b.y)/64

def baseChance (a : Direction) (z H : Bool) :=
  (1+sg z*a.x*sg H/2)/2

def paired (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) (F : Bool → Bool → ℝ) := fair fun H => fair fun U => fair fun V =>
  command a U H z*receive x e b V H y*F U V

theorem marginal_first (a : Direction) (U z : Bool) :
    (fair fun H => command a U H z)=(1+sg z*a.x*8*sg U/32)/2 := by
  simp only [fair,command,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem marginal_second (x : ℝ) (e : Bool) (b : Direction) (V y : Bool) :
    (fair fun H => receive x e b V H y)=(1+sg y*sg V*4*b.x/32)/2 := by
  simp only [fair,receive,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem chance_base (a : Direction) (z H U : Bool) :
    command a U H z=baseChance a z H+sg U*(sg z*a.x*8/64) := by
  unfold command baseChance
  ring

theorem chance_change (x : ℝ) (e : Bool) (b : Direction) (y H V : Bool) :
    receive x e b V H y=1/2+sg V*rawBias x e b y H := by
  unfold receive rawBias
  ring

theorem joint_gain (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) :
    (fair fun H => baseChance a z H*rawBias x e b y H)=sg y*replyGain x e a z b/128 := by
  simp only [fair,baseChance,rawBias,replyGain,
    show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem paired_moment (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) (A B C : ℝ) :
    paired x e a z b y (fun U V => A+sg U*B+sg V*C)=
      A/4+sg z*a.x*8*B/128+sg y*replyGain x e a z b*C/128 := by
  unfold paired
  simp_rw [chance_base,chance_change,sum_signs]
  have he := joint_gain x e a z b y
  simp only [fair,baseChance,show sg false= -1 by rfl,show sg true=1 by rfl] at he ⊢
  linarith only [congrArg (fun c : ℝ => c*C) he]

theorem pair_probability (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) :
    paired x e a z b y (fun _ _ => 1)=1/4 := by
  simpa only [mul_zero,zero_div,add_zero] using paired_moment x e a z b y 1 0 0

end Moments

section Squares

def squareLate (U V : Bool) (r : Report) : ℝ :=
  fair fun q => if q then (r.2/32-sg V)^2 else (r.1/32-sg U)^2

def pairLoss (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) (r : Report) :=
  paired x e a z b y fun U V => squareLate U V r

def squareRisk (x : ℝ) (e : Bool) (T : Test) : ℝ :=
  ∑ z : Bool, ∑ y : Bool, pairLoss x e T.a z (T.b z) y (T.output z y)

def fullValue (x : ℝ) := 1-(80+scaleAt x^2)/2048

def squareFee (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) (r : Report) :=
  80+scaleAt x^2+r.1^2+r.2^2-2*r.1*sg z*a.x*8-2*r.2*sg y*replyGain x e a z b

def chargeZ (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (f : Bool → Report) :=
  fair (fun y => squareFee x e a z b y (f y))

def gap (x : ℝ) (e : Bool) (T : Test) :=
  fair (fun z => chargeZ x e T.a z (T.b z) (T.output z))

theorem square_linear (U V : Bool) (r : Report) :
    squareLate U V r=1+(r.1^2+r.2^2)/2048+sg U*(-r.1/32)+sg V*(-r.2/32) := by
  simp only [squareLate,fair,Bool.false_eq_true,ite_true,ite_false]
  linarith only [sg_sq U,sg_sq V]

theorem loss_formula (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) (r : Report) :
    pairLoss x e a z b y r=fullValue x/4+squareFee x e a z b y r/8192 := by
  unfold pairLoss
  simp_rw [square_linear]
  rw [paired_moment]
  unfold fullValue squareFee
  ring

theorem square_normalize (x : ℝ) (e : Bool) (T : Test) :
    squareRisk x e T=fullValue x+gap x e T/2048 := by
  simp only [squareRisk,Fintype.sum_bool,loss_formula,gap,fair,chargeZ]
  ring

theorem square_bayes (x : ℝ) (e : Bool) (a : Direction) (z : Bool)
    (b : Direction) (y : Bool) (r : Report) :
    squareFee x e a z b y r=
      80+scaleAt x^2-(8*a.x)^2-replyGain x e a z b^2+
      (r.1-sg z*a.x*8)^2+(r.2-sg y*replyGain x e a z b)^2 := by
  unfold squareFee
  rw [sub_sq r.1,sub_sq r.2,mul_pow (sg y),mul_pow (sg z*a.x),mul_pow (sg z),sg_sq,sg_sq]
  ring

end Squares

section Projection

def level (f : Bool → Report) := ((f true).1+(f false).1)/2

def amplitude (f : Bool → Report) := ((f true).2-(f false).2)/2

def surplus (f : Bool → Report) :=
  (((f true).1-(f false).1)/2)^2+(((f true).2+(f false).2)/2)^2

def biasX (b : Direction) (f : Bool → Report) := amplitude f*b.x
def biasY (b : Direction) (f : Bool → Report) := amplitude f*b.y

def term (q t w : ℝ) := q^2+t^2-2*q*t*w

theorem vector_norm (b : Direction) (f : Bool → Report) :
    biasX b f^2+biasY b f^2=amplitude f^2 := by
  unfold biasX biasY
  rw [mul_pow,mul_pow,←mul_add,b.norm,mul_one]

theorem receipt_cost (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (f : Bool → Report) :
    chargeZ x e a z b f=
      term (level f) 8 (sg z*a.x)+(biasX b f-4)^2+
      term (biasY b f) (scaleAt x) (sg e*sg z*a.x)+surplus f := by
  have he := vector_norm b f
  unfold biasX biasY amplitude at he
  simp only [chargeZ,fair,squareFee,level,term,biasX,biasY,amplitude,replyGain,surplus,
    show sg false= -1 by rfl,show sg true=1 by rfl]
  linarith only [he]

theorem term_base {t w : ℝ} (q : ℝ) (ht : 0≤t) (hw : bounded w) :
    (|q|-t)^2≤term q t w := by
  have h : q*w≤|q| :=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hw))
  unfold term
  rw [sub_sq,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right h ht]

theorem term_bad {t q w : ℝ} (ht : 0≤t) (hw : q*w≤0) : t^2≤term q t w := by
  unfold term
  linarith only [sq_nonneg q,mul_nonpos_of_nonpos_of_nonneg hw ht]

theorem level_bound (a : Direction) (z : Bool) : bounded (sg z*a.x) := by
  apply abs_le.mp
  rw [abs_mul,sg_abs,one_mul]
  exact abs_le.mpr (direction_bound a).1

theorem side_bound (a : Direction) (e z : Bool) : bounded (sg e*sg z*a.x) := by
  rw [←sg_polarity]
  exact level_bound _ _

theorem surplus_nonneg (f : Bool → Report) : 0≤surplus f := by
  unfold surplus
  positivity

theorem receipt_bound {x : ℝ} (hx : unitPt x) (e : Bool)
    (a : Direction) (z : Bool) (b : Direction) (f : Bool → Report) :
    (|level f|-8)^2+(|biasY b f|-scaleAt x)^2≤chargeZ x e a z b f := by
  have hs : 0≤scaleAt x := by linarith only [(scale_range hx).1]
  rw [receipt_cost]
  linarith only [term_base (level f) (by norm_num : (0:ℝ)≤8) (level_bound a z),
    term_base (biasY b f) hs (side_bound a e z),sq_nonneg (biasX b f-4),surplus_nonneg f]

end Projection

section QuadraticOracle

def normAt (t : ℝ) := √(16+(3+t)^2)

theorem norm_pos (t : ℝ) : 0<normAt t := by unfold normAt;positivity

theorem norm_squared (t : ℝ) : normAt t^2=16+(3+t)^2 :=
  Real.sq_sqrt (by positivity)

def aimAt (e z : Bool) (t : ℝ) : Direction where
  x := 4/normAt t
  y := sg e*sg z*(3+t)/normAt t
  norm := by
    have hp := norm_pos t
    rw [div_pow,div_pow,mul_pow (sg e*sg z),mul_pow (sg e),sg_sq,sg_sq,←add_div]
    rw [div_eq_iff (by positivity),norm_squared]
    ring

def readAt (z : Bool) (t : ℝ) (y : Bool) : Report := (8*sg z,sg y*normAt t)

def polar (e : Bool) (t : Bool → ℝ) : Test :=
  ⟨axis,fun z => aimAt e z (t z),fun z => readAt z (t z)⟩

theorem line_level (z : Bool) (t : ℝ) : level (readAt z t)=8*sg z := by
  simp only [level,readAt]
  ring

theorem line_amplitude (z : Bool) (t : ℝ) : amplitude (readAt z t)=normAt t := by
  simp only [amplitude,readAt,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem line_surplus (z : Bool) (t : ℝ) : surplus (readAt z t)=0 := by
  simp only [surplus,readAt,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem line_x (e z : Bool) (t : ℝ) : biasX (aimAt e z t) (readAt z t)=4 := by
  rw [biasX,line_amplitude]
  exact mul_div_cancel₀ _ (norm_pos t).ne'

theorem line_y (e z : Bool) (t : ℝ) :
    biasY (aimAt e z t) (readAt z t)=sg e*sg z*(3+t) := by
  rw [biasY,line_amplitude]
  exact mul_div_cancel₀ _ (norm_pos t).ne'

theorem term_polar (r q : ℝ) (z : Bool) :
    term (sg z*r) q (sg z)=(r-q)^2 := by
  unfold term
  rw [mul_pow,sg_sq]
  linarith only [congrArg (fun c : ℝ => c*r*q) (sg_sq z)]

theorem line_cost (x : ℝ) (e z : Bool) (t : ℝ) :
    chargeZ x e axis z (aimAt e z t) (readAt z t)=(ripple x-t)^2 := by
  rw [receipt_cost,line_x,line_y,line_surplus,line_level]
  simp only [axis,mul_one,mul_comm 8 (sg z),←sg_polarity,term_polar,scaleAt]
  ring

theorem polar_price (x : ℝ) (e : Bool) (t : Bool → ℝ) :
    gap x e (polar e t)=lens (t false) (t true) (ripple x) := by
  simp only [gap,polar,fair,line_cost,lens]

theorem square_reference {x : ℝ} (hx : unitPt x) (e : Bool) (T : Test) :
    squareRisk x e (polar e (fun _ => ripple x))=fullValue x ∧ fullValue x≤squareRisk x e T := by
  have hh (z : Bool) : 0≤chargeZ x e T.a z (T.b z) (T.output z) :=
    (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (receipt_bound hx e _ _ _ _)
  have hu : 0≤gap x e T := le_fair hh
  rw [square_normalize,square_normalize,polar_price,lens]
  constructor <;> linarith only [hu]

end QuadraticOracle

section QuadraticFixed

def fixedTest (a b : Direction) (r : Bool → Bool → Report) : Test :=
  ⟨a,fun _ => b,r⟩

def bestReply (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction) (y : Bool) :
    Report := (sg z*a.x*8,sg y*replyGain x e a z b)

def fixedGap (x : ℝ) (a b : Direction) :=
  80+scaleAt x^2-64*a.x^2-16*b.x^2-a.x^2*scaleAt x^2*b.y^2

theorem fixed_display (x : ℝ) (e : Bool) (a b : Direction) :
    (fair fun z => 80+scaleAt x^2-(8*a.x)^2-replyGain x e a z b^2)=fixedGap x a b := by
  simp only [fair,replyGain,fixedGap,show sg false= -1 by rfl,show sg true=1 by rfl]
  linarith only [congrArg (fun q : ℝ => q*a.x^2*scaleAt x^2*b.y^2) (sg_sq e)]

theorem fixed_min (x : ℝ) (e : Bool) (a b : Direction) (r : Bool → Bool → Report) :
    gap x e (fixedTest a b (fun z => bestReply x e a z b))=fixedGap x a b ∧
    fixedGap x a b≤gap x e (fixedTest a b r) := by
  rw [←fixed_display x e]
  constructor
  · simp only [gap,fixedTest,chargeZ,square_bayes,bestReply,sub_self]
    simp [fair]
  apply fair_mono
  intro z
  apply le_fair
  intro y
  change _≤squareFee x e a z b y (r z y)
  rw [square_bayes]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem fixed_penalty {x : ℝ} (h : unitPt x) (a b : Direction) :
    scaleAt x^2≤fixedGap x a b := by
  have he := scale_range h
  have hs : scaleAt x^2≤16 := by nlinarith only [he.1,he.2]
  have ha : a.x^2≤1 := by linarith only [a.norm,sq_nonneg a.y]
  have hu : a.x^2*scaleAt x^2≤16 :=
    (mul_le_of_le_one_left (sq_nonneg _) ha).trans hs
  unfold fixedGap
  linarith only [ha,b.norm,mul_le_mul_of_nonneg_right hu (sq_nonneg b.y)]

theorem no_feedback {x : ℝ} (hx : unitPt x) (e : Bool) (a b : Direction)
    (r : Bool → Bool → Report) :
    4≤scaleAt x^2 ∧ fixedGap x axis axis=scaleAt x^2 ∧
    scaleAt x^2≤gap x e (fixedTest a b r) := by
  exact ⟨by nlinarith only [(scale_range hx).1],by unfold fixedGap axis;ring,
    (fixed_penalty hx _ _).trans (fixed_min x e _ _ r).2⟩

end QuadraticFixed

section MixedReceipt

def verticalAxis : Direction := ⟨0,1,by norm_num⟩

def triple (x : ℝ) (e : Bool) (a b : Direction) :=
  ∑ z : Bool, ∑ y : Bool, sg z*sg y*paired x e a z b y (fun _ V => sg V)

theorem signal_V (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) : paired x e a z b y (fun _ V => sg V)=sg y*replyGain x e a z b/128 := by
  simpa only [mul_zero,mul_one,add_zero,zero_add,zero_div] using
    paired_moment x e a z b y 0 0 1

theorem signal_U (x : ℝ) (e : Bool) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) : paired x e a z b y (fun U _ => sg U)=sg z*a.x*8/128 := by
  simpa only [mul_zero,mul_one,add_zero,zero_add,zero_div] using
    paired_moment x e a z b y 0 1 0

theorem mixed_moment (x : ℝ) (e : Bool) (a b : Direction) :
    triple x e a b=sg e*a.x*scaleAt x*b.y/32 := by
  simp only [triple,Fintype.sum_bool,signal_V,replyGain,
    show sg true=1 by rfl,show sg false= -1 by rfl]
  ring

theorem direction_free (x : ℝ) (e : Bool) :
    triple x e axis verticalAxis=sg e*scaleAt x/32 := by
  simp [mixed_moment,axis,verticalAxis]

theorem moment_complete {x y : ℝ} (hx : unitPt x) (hy : unitPt y) (e f : Bool) :
    triple x e axis verticalAxis=triple y f axis verticalAxis ↔ x=y ∧ e=f := by
  constructor
  · rw [direction_free,direction_free]
    intro h
    have hl := (scale_range hx).1
    have hr := (scale_range hy).1
    have he : e=f := by
      cases e <;> cases f <;> first | rfl | (norm_num [sg] at h;linarith only [hl,hr,h])
    subst f
    refine ⟨?_,rfl⟩
    cases e <;> norm_num [sg,scaleAt,ripple] at h <;> linarith only [h]
  rintro ⟨rfl,rfl⟩
  rfl

variable {M K L : Type}

def conjugate (D : SDevice M K L) : SDevice M K L where
  first := D.first
  write m z := D.write m (!z)
  next := D.next
  save := D.save
  answer l := (-(D.answer l).1,(D.answer l).2)

theorem conjugate_twice (D : SDevice M K L) : conjugate (conjugate D)=D := by
  simp [conjugate]

theorem conjugate_row (x : ℝ) (e : Bool) (D : SDevice M K L) (m : M) :
    gap x (!e) (testRow (conjugate D) m)=gap x e (testRow D m) := by
  simp only [gap,fair,chargeZ,squareFee,testRow,reported,conjugate,replyGain,
    Bool.not_false,Bool.not_true,sg_neg,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

end MixedReceipt

end Feedback

#print axioms Feedback.direction_bound
#print axioms Feedback.ripple_range
#print axioms Feedback.scale_range
#print axioms Feedback.ripple_onto
#print axioms Feedback.sg_abs
#print axioms Feedback.command_noise
#print axioms Feedback.receive_noise
#print axioms Feedback.command_norm
#print axioms Feedback.receive_norm
#print axioms Feedback.marginal_first
#print axioms Feedback.marginal_second
#print axioms Feedback.chance_base
#print axioms Feedback.chance_change
#print axioms Feedback.joint_gain
#print axioms Feedback.paired_moment
#print axioms Feedback.pair_probability
#print axioms Feedback.square_linear
#print axioms Feedback.loss_formula
#print axioms Feedback.square_normalize
#print axioms Feedback.square_bayes
#print axioms Feedback.vector_norm
#print axioms Feedback.receipt_cost
#print axioms Feedback.term_base
#print axioms Feedback.term_bad
#print axioms Feedback.level_bound
#print axioms Feedback.side_bound
#print axioms Feedback.surplus_nonneg
#print axioms Feedback.receipt_bound
#print axioms Feedback.norm_pos
#print axioms Feedback.norm_squared
#print axioms Feedback.line_level
#print axioms Feedback.line_amplitude
#print axioms Feedback.line_surplus
#print axioms Feedback.line_x
#print axioms Feedback.line_y
#print axioms Feedback.term_polar
#print axioms Feedback.line_cost
#print axioms Feedback.polar_price
#print axioms Feedback.square_reference
#print axioms Feedback.fixed_display
#print axioms Feedback.fixed_min
#print axioms Feedback.fixed_penalty
#print axioms Feedback.no_feedback
#print axioms Feedback.signal_V
#print axioms Feedback.signal_U
#print axioms Feedback.mixed_moment
#print axioms Feedback.direction_free
#print axioms Feedback.moment_complete
#print axioms Feedback.conjugate_twice
#print axioms Feedback.conjugate_row

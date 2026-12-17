import TwoDyadics

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Experiment

/-- The fixed shape of the controlled experiment. Readouts and acts are bounded. -/
structure Model where
  c : ℝ
  β : ℝ
  left : 1/2≤c
  right : c<1
  weight : 0<β
  small : 16*β≤c^2

def unitPt (x : ℝ) := 0≤x ∧ x≤1

def bounded (t : ℝ) := -1≤t ∧ t≤1

abbrev Action := {x : ℝ // unitPt x}

structure Probe where
  focus : ℝ
  route : ℝ
  hfocus : bounded focus
  hroute : bounded route

abbrev Answer := Bool × Bool

/-- Two answer components are evaluated on separate late tasks. This
tree is used for conditional risk accounting and the unrestricted oracle. -/
structure Tree where
  first : Action
  branch : Bool → Probe
  leaf : Bool → Bool → Answer

/-- The only channel from one decision to its successor is the address
returned by the corresponding write. -/
structure Device (M K L : Type) where
  first : M → Action
  hand : M → Bool → K
  second : K → Probe
  save : K → Bool → L
  reply : L → Answer

variable {M K L : Type}

def via (D : Device M K L) (j : K) (y : Bool) : Answer :=
  D.reply (D.save j y)

def row (D : Device M K L) (m : M) : Tree :=
  ⟨D.first m,fun z => D.second (D.hand m z),fun z => via D (D.hand m z)⟩

def polarity (e z : Bool) := decide (e=z)

def Model.shape (P : Model) (x : ℝ) := 1-2*(x-P.c)^2/P.c^2

def alpha (x : ℝ) (a : Action) := 64-(a.val-x)^2

def Model.toll (P : Model) (x : ℝ) (e z : Bool) (b : Probe) :=
  P.β*(b.focus-P.shape x)^2+(b.route-sg e*sg z)^2

def Model.gain (P : Model) (x : ℝ) (e z : Bool) (b : Probe) := 32-P.toll x e z b

def Model.rawGain (P : Model) (x : ℝ) (e H : Bool) (b : Probe) :=
  32-(P.β*(b.focus-P.shape x)^2+b.route^2+1-8*sg e*b.route*sg H)

/-- Conditional on the three latent fair signs U,V,H, these are two
independent kernels. Only the second act can change after the first reply. -/
def firstK (x : ℝ) (a : Action) (U H z : Bool) :=
  (1+sg z*(sg U*alpha x a/128+sg H/4))/2

def Model.secondK (P : Model) (x : ℝ) (e : Bool) (b : Probe) (V H y : Bool) :=
  (1+sg y*sg V*P.rawGain x e H b/128)/2

theorem sg_sq (z : Bool) : sg z^2=1 := by cases z <;> norm_num [sg]

theorem sg_bounds (z : Bool) : bounded (sg z) := by cases z <;> norm_num [bounded,sg]

theorem sg_polarity (e z : Bool) : sg (polarity e z)=sg e*sg z := by
  cases e <;> cases z <;> norm_num [sg,polarity]

theorem polarity_pair (e f z : Bool) (h : sg e*sg z=sg f*sg z) : e=f := by
  cases e <;> cases f <;> cases z <;> norm_num [sg] at *

theorem pivot_pos (P : Model) : 0<P.c := by linarith only [P.left]

theorem weight_cap (P : Model) : P.β≤1/16 := by
  nlinarith only [P.small,P.right,pivot_pos P]

theorem shape_range (P : Model) {x : ℝ} (hx : unitPt x) : bounded (P.shape x) := by
  have hc := pivot_pos P
  have hh : |x-P.c|≤P.c := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2,P.left]⟩
  have hu := sq_le_sq.mpr (hh.trans (le_abs_self P.c))
  unfold bounded Model.shape
  constructor
  · rw [le_sub_iff_add_le',←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith only [hu]
  exact sub_le_self _ (by positivity)

theorem shape_center (P : Model) : P.shape P.c=1 := by simp [Model.shape]

theorem shape_edge (P : Model) : P.shape 0= -1 := by
  have hc := pivot_pos P
  unfold Model.shape
  field_simp
  ring

end Experiment

section Noise

variable {x y : ℝ} {P : Model}

theorem alpha_control (hx : unitPt x) (a : Action) : 63≤alpha x a ∧ alpha x a≤64 := by
  obtain ⟨h₁,h₂⟩ := a.property
  have he : |a.val-x|≤1 := abs_le.mpr ⟨by linarith only [h₁,hx.2],by linarith only [h₂,hx.1]⟩
  unfold alpha
  exact ⟨by linarith only [sq_le_sq.mpr (he.trans (le_abs_self 1))],sub_le_self _ (sq_nonneg _)⟩

theorem bounded_distance (hx : bounded x) (hy : bounded y) : (x-y)^2≤4 := by
  have he : |x-y|≤2 :=
    abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
  linarith only [sq_le_sq.mpr (he.trans (le_abs_self 2))]

theorem phase_fee (P : Model) (hx : unitPt x) (b : Probe) :
    0≤P.β*(b.focus-P.shape x)^2 ∧ P.β*(b.focus-P.shape x)^2≤1/4 := by
  have hp := P.weight
  refine ⟨by positivity,?_⟩
  have h := bounded_distance b.hfocus (shape_range P hx)
  nlinarith only [mul_le_mul (weight_cap P) h (sq_nonneg _) (by norm_num)]

theorem gain_range (P : Model) (hx : unitPt x) (e z : Bool) (b : Probe) :
    27≤P.gain x e z b ∧ P.gain x e z b≤32 := by
  have he := bounded_distance b.hroute (sg_bounds (polarity e z))
  rw [sg_polarity] at he
  unfold Model.gain Model.toll
  constructor <;> linarith only [he,phase_fee P hx b,sq_nonneg (b.route-sg e*sg z)]

theorem raw_range (P : Model) (hx : unitPt x) (e H : Bool) (b : Probe) :
    21≤P.rawGain x e H b ∧ P.rawGain x e H b≤40 := by
  have hb := b.hroute
  have h₁ : b.route^2≤1 :=
    by nlinarith only [sq_le_sq.mpr ((abs_le.mpr hb).trans (le_abs_self 1))]
  have h₂ : -8≤8*sg e*b.route*sg H ∧ 8*sg e*b.route*sg H≤8 := by
    cases e <;> cases H <;> norm_num [sg] <;> constructor <;> linarith only [hb.1,hb.2]
  unfold Model.rawGain
  constructor <;> linarith only [h₁,h₂,phase_fee P hx b,sq_nonneg b.route]

theorem first_positive (hx : unitPt x) (a : Action) (U H z : Bool) :
    1/8≤firstK x a U H z ∧ firstK x a U H z≤7/8 := by
  cases U <;> cases H <;> cases z <;> norm_num [firstK,sg] <;>
    constructor <;> linarith only [alpha_control hx a]

theorem second_positive (P : Model) (hx : unitPt x) (e : Bool) (b : Probe)
    (V H y : Bool) :
    1/4≤P.secondK x e b V H y ∧ P.secondK x e b V H y≤3/4 := by
  cases V <;> cases y <;> norm_num [Model.secondK,sg] <;>
    constructor <;> linarith only [raw_range P hx e H b]

theorem first_normalized (x : ℝ) (a : Action) (U H : Bool) :
    firstK x a U H false+firstK x a U H true=1 := by
  norm_num [firstK,sg]
  ring

theorem second_normalized (P : Model) (x : ℝ) (e : Bool) (b : Probe) (V H : Bool) :
    P.secondK x e b V H false+P.secondK x e b V H true=1 := by
  cases V <;> norm_num [Model.secondK,sg] <;> ring

end Noise

section TwoSigns

def fair (f : Bool → ℝ) := (f false+f true)/2

def branchPair (f : Bool → Bool → ℝ) : ℝ := fair fun z => fair (f z)

def lossBit (u a : Bool) : ℝ := if u=a then 0 else 1

def late (u v : Bool) (w : Answer) := fair fun q =>
  if q then lossBit v w.2 else lossBit u w.1

theorem fair_const (x : ℝ) : fair (fun _ => x)=x := by unfold fair;ring

theorem fair_mono {f g : Bool → ℝ} (h : ∀ u,f u≤g u) : fair f≤fair g := by
  unfold fair
  linarith only [h false,h true]

theorem fair_le {f : Bool → ℝ} {c : ℝ} (h : ∀ u, f u≤c) : fair f≤c :=
  (fair_mono (g:=fun _ => c) h).trans_eq (fair_const c)

theorem le_fair {f : Bool → ℝ} {c : ℝ} (h : ∀ u, c≤f u) : c≤fair f :=
  (fair_const c).symm.le.trans (fair_mono h)

theorem fair_factor (f : Bool → ℝ) (c : ℝ) : fair (fun u => c*f u)=c*fair f := by
  unfold fair
  ring

theorem loss_sign (u a : Bool) : lossBit u a=(1-sg u*sg a)/2 := by
  cases u <;> cases a <;> norm_num [lossBit,sg]

theorem late_expansion (u v : Bool) (w : Answer) :
    late u v w=(2-sg u*sg w.1-sg v*sg w.2)/4 := by
  simp only [late,fair,Bool.false_eq_true,ite_false,ite_true,loss_sign]
  ring

theorem sign_cross (u a : Bool) : sg u*sg a=1-2*lossBit u a := by
  linarith only [loss_sign u a]

end TwoSigns

section JointDraw

def firstBase (z H : Bool) : ℝ := (1+sg z*sg H/4)/2

def firstCorr (x : ℝ) (a : Action) (z : Bool) := sg z*alpha x a/256

def rawCorr (P : Model) (x : ℝ) (e : Bool) (b : Probe) (y H : Bool) :=
  sg y*P.rawGain x e H b/256

def joint (P : Model) (x : ℝ) (e : Bool) (a : Action) (z : Bool) (b : Probe)
    (y : Bool) (F : Bool → Bool → ℝ) := fair fun H => fair fun U => fair fun V =>
  firstK x a U H z * P.secondK x e b V H y * F U V

theorem first_split (x : ℝ) (a : Action) (z H U : Bool) :
    firstK x a U H z=firstBase z H+sg U*firstCorr x a z := by
  unfold firstK firstBase firstCorr
  ring

theorem second_split (P : Model) (x : ℝ) (e : Bool) (b : Probe) (y H V : Bool) :
    P.secondK x e b V H y=1/2+sg V*rawCorr P x e b y H := by
  unfold Model.secondK rawCorr
  ring

theorem sum_signs (p q r A B C : ℝ) :
    (fair fun U => fair fun V =>
      (p+sg U*q)*(1/2+sg V*r)*(A+sg U*B+sg V*C))=p*A/2+q*B/2+p*r*C := by
  norm_num [fair,sg]
  ring

theorem raw_transfer (P : Model) (x : ℝ) (e z : Bool) (b : Probe) (y : Bool) :
    (fair fun H => firstBase z H*rawCorr P x e b y H)=sg y*P.gain x e z b/512 := by
  simp only [fair,firstBase,rawCorr,Model.rawGain,Model.gain,Model.toll,
    show sg false= -1 by rfl,show sg true=1 by rfl,sub_sq b.route (sg e*sg z),mul_pow,
    sg_sq]
  ring

theorem joint_linear (P : Model) (x : ℝ) (e : Bool) (a : Action) (z : Bool)
    (b : Probe) (y : Bool) (A B C : ℝ) :
    joint P x e a z b y (fun U V => A+sg U*B+sg V*C)=
      A/4+sg z*alpha x a*B/512+sg y*P.gain x e z b*C/512 := by
  unfold joint
  simp_rw [first_split,second_split,sum_signs]
  have he := raw_transfer P x e z b y
  simp only [fair,firstBase,show sg false= -1 by rfl,show sg true=1 by rfl] at he
  simp only [fair,firstBase,firstCorr,show sg false= -1 by rfl,show sg true=1 by rfl]
  linarith only [congrArg (fun c : ℝ => c*C) he]

end JointDraw

section LeafDebit

variable {P : Model} {x : ℝ} {e : Bool}

theorem joint_weight (P : Model) (x : ℝ) (e : Bool) (a : Action) (z : Bool)
    (b : Probe) (y : Bool) :
    joint P x e a z b y (fun _ _ => 1)=1/4 := by
  simpa only [mul_zero,zero_div,add_zero] using joint_linear P x e a z b y 1 0 0

theorem joint_u (P : Model) (x : ℝ) (e : Bool) (a : Action) (z : Bool)
    (b : Probe) (y : Bool) :
    joint P x e a z b y (fun U _ => sg U)=sg z*alpha x a/512 := by
  simpa only [mul_zero,zero_div,add_zero,zero_add,mul_one] using joint_linear P x e a z b y 0 1 0

theorem joint_v (P : Model) (x : ℝ) (e : Bool) (a : Action) (z : Bool)
    (b : Probe) (y : Bool) :
    joint P x e a z b y (fun _ V => sg V)=sg y*P.gain x e z b/512 := by
  simpa only [mul_zero,zero_div,add_zero,zero_add,mul_one] using joint_linear P x e a z b y 0 0 1

def debit (P : Model) (x : ℝ) (e : Bool) (a : Action) (z : Bool)
    (b : Probe) (y : Bool) (w : Answer) :=
  96-sg z*sg w.1*alpha x a-sg y*sg w.2*P.gain x e z b

def leafRisk (P : Model) (x : ℝ) (e : Bool) (a : Action) (z : Bool)
    (b : Probe) (y : Bool) (w : Answer) :=
  joint P x e a z b y (fun U V => late U V w)

theorem leaf_debit (P : Model) (x : ℝ) (e : Bool) (a : Action) (z : Bool)
    (b : Probe) (y : Bool) (w : Answer) :
    leafRisk P x e a z b y w = 5/64+debit P x e a z b y w/2048 := by
  have hl : (fun U V => late U V w)=(fun U V =>
      1/2+sg U*(-sg w.1/4)+sg V*(-sg w.2/4)) := by
    funext U V
    rw [late_expansion]
    ring
  rw [leafRisk,hl,joint_linear,debit]
  ring

end LeafDebit

section Risk

def price (P : Model) (x : ℝ) (e : Bool) (T : Tree) (z y : Bool) :=
  debit P x e T.first z (T.branch z) y (T.leaf z y)

def regret (P : Model) (x : ℝ) (e : Bool) (T : Tree) : ℝ :=
  branchPair (price P x e T)

def risk (P : Model) (x : ℝ) (e : Bool) (T : Tree) : ℝ :=
  ∑ z : Bool, ∑ y : Bool, leafRisk P x e T.first z (T.branch z) y (T.leaf z y)

def tax (P : Model) (x : ℝ) (e : Bool) (T : Tree) :=
  (T.first.val-x)^2+fair (fun z => P.toll x e z (T.branch z))

def surcharge (P : Model) (x : ℝ) (e : Bool) (T : Tree) (z y : Bool) :=
  2*alpha x T.first*lossBit z (T.leaf z y).1+
    2*P.gain x e z (T.branch z)*lossBit y (T.leaf z y).2

theorem normalize (P : Model) (x : ℝ) (e : Bool) (T : Tree) :
    risk P x e T=5/16+regret P x e T/512 := by
  simp only [risk,Fintype.sum_bool,leaf_debit,regret,price,branchPair,fair]
  ring

theorem price_eq (P : Model) (x : ℝ) (e : Bool) (T : Tree) (z y : Bool) :
    price P x e T z y=(T.first.val-x)^2+P.toll x e z (T.branch z)+surcharge P x e T z y := by
  unfold price debit surcharge
  rw [sign_cross,sign_cross]
  unfold alpha Model.gain
  ring

theorem regret_eq (P : Model) (x : ℝ) (e : Bool) (T : Tree) :
    regret P x e T=tax P x e T+branchPair (surcharge P x e T) := by
  simp only [regret,tax,branchPair,fair,price_eq]
  ring

theorem toll_nonneg (P : Model) (x : ℝ) (e z : Bool) (b : Probe) :
    0≤P.toll x e z b := by
  have hb := P.weight
  unfold Model.toll
  positivity

theorem tax_nonneg (P : Model) (x : ℝ) (e : Bool) (T : Tree) : 0≤tax P x e T :=
  add_nonneg (sq_nonneg _) (le_fair fun z => toll_nonneg P x e z (T.branch z))

theorem loss_nonneg (u v : Bool) : 0≤lossBit u v := by
  unfold lossBit
  split <;> norm_num

theorem surcharge_nonneg (P : Model) {x : ℝ} (hx : unitPt x) (e : Bool)
    (T : Tree) (z y : Bool) : 0≤surcharge P x e T z y := by
  have hu := (alpha_control hx T.first).1
  have hv := (gain_range P hx e z (T.branch z)).1
  unfold surcharge
  exact add_nonneg (mul_nonneg (by linarith only [hu]) (loss_nonneg _ _))
    (mul_nonneg (by linarith only [hv]) (loss_nonneg _ _))

theorem regret_lower (P : Model) {x : ℝ} (hx : unitPt x) (e : Bool)
    (T : Tree) : tax P x e T≤regret P x e T := by
  rw [regret_eq]
  exact le_add_of_nonneg_right (le_fair fun z => le_fair (surcharge_nonneg P hx e T z))

end Risk

section Oracle

def faithful (T : Tree) := ∀ z y, T.leaf z y=(z,y)

def truth (a : Action) (b : Bool → Probe) : Tree :=
  ⟨a,b,fun z y => (z,y)⟩

def idealProbe (P : Model) {x : ℝ} (hx : unitPt x) (e z : Bool) : Probe :=
  ⟨P.shape x,sg (polarity e z),shape_range P hx,sg_bounds _⟩

def oracle (P : Model) {x : ℝ} (hx : unitPt x) (e : Bool) : Tree :=
  truth ⟨x,hx⟩ (idealProbe P hx e)

theorem trusted (P : Model) (x : ℝ) (e : Bool) {T : Tree}
    (hf : faithful T) : regret P x e T=tax P x e T := by
  rw [regret_eq]
  unfold faithful at hf
  simp [branchPair,fair,surcharge,hf,lossBit]

theorem truth_regret (P : Model) (x : ℝ) (e : Bool) (a : Action) (b : Bool → Probe) :
    regret P x e (truth a b)=(a.val-x)^2+fair (fun z => P.toll x e z (b z)) :=
  trusted P x e fun _ _ => rfl

theorem oracle_zero (P : Model) {x : ℝ} (hx : unitPt x) (e : Bool) :
    regret P x e (oracle P hx e)=0 := by
  simp [oracle,truth_regret,fair,Model.toll,idealProbe,sg_polarity]

theorem full_reference (P : Model) {x : ℝ} (hx : unitPt x) (e : Bool) (T : Tree) :
    risk P x e (oracle P hx e)=5/16 ∧ 5/16≤risk P x e T := by
  rw [normalize,normalize,oracle_zero]
  constructor <;> linarith only [regret_lower P hx e T,tax_nonneg P x e T]

def fixedValue (P : Model) (x : ℝ) (a : Action) (b : Probe) :=
  (a.val-x)^2+P.β*(b.focus-P.shape x)^2+1+b.route^2

theorem fixed_tax (P : Model) (x : ℝ) (e : Bool) {T : Tree} {b : Probe}
    (hb : ∀ z,T.branch z=b) : tax P x e T=fixedValue P x T.first b := by
  simp only [tax,fair,hb,Model.toll,fixedValue,
    show sg false= -1 by rfl,show sg true=1 by rfl]
  linear_combination sg_sq e

theorem fixed_score (P : Model) {x : ℝ} (hx : unitPt x) (e : Bool) (a : Action)
    (b : Probe) (l : Bool → Bool → Answer) :
    regret P x e (truth a (fun _ => b))=fixedValue P x a b ∧
    fixedValue P x a b≤regret P x e ⟨a,fun _ => b,l⟩ := by
  constructor
  · rw [trusted P x e (T:=truth a (fun _ => b)) (fun _ _ => rfl)]
    exact fixed_tax P x e fun _ => rfl
  · exact (fixed_tax P x e (T:=⟨a,fun _ => b,l⟩) (fun _ => rfl)).symm.le.trans
      (regret_lower P hx e _)

theorem fixed_gap (P : Model) {x : ℝ} (hx : unitPt x) (e : Bool) {T : Tree}
    {b : Probe} (hb : ∀ z,T.branch z=b) : 1≤regret P x e T := by
  have h := regret_lower P hx e T
  rw [fixed_tax P x e hb,fixedValue] at h
  have hw := P.weight
  linarith only [h,sq_nonneg (T.first.val-x),sq_nonneg b.route,
    mul_nonneg hw.le (sq_nonneg (b.focus-P.shape x))]

end Oracle

end Feedback

#print axioms Feedback.sg_sq
#print axioms Feedback.sg_bounds
#print axioms Feedback.sg_polarity
#print axioms Feedback.polarity_pair
#print axioms Feedback.pivot_pos
#print axioms Feedback.weight_cap
#print axioms Feedback.shape_range
#print axioms Feedback.shape_center
#print axioms Feedback.shape_edge
#print axioms Feedback.alpha_control
#print axioms Feedback.bounded_distance
#print axioms Feedback.phase_fee
#print axioms Feedback.gain_range
#print axioms Feedback.raw_range
#print axioms Feedback.first_positive
#print axioms Feedback.second_positive
#print axioms Feedback.first_normalized
#print axioms Feedback.second_normalized
#print axioms Feedback.fair_const
#print axioms Feedback.fair_mono
#print axioms Feedback.fair_le
#print axioms Feedback.le_fair
#print axioms Feedback.fair_factor
#print axioms Feedback.loss_sign
#print axioms Feedback.late_expansion
#print axioms Feedback.sign_cross
#print axioms Feedback.first_split
#print axioms Feedback.second_split
#print axioms Feedback.sum_signs
#print axioms Feedback.raw_transfer
#print axioms Feedback.joint_linear
#print axioms Feedback.joint_weight
#print axioms Feedback.joint_u
#print axioms Feedback.joint_v
#print axioms Feedback.leaf_debit
#print axioms Feedback.normalize
#print axioms Feedback.price_eq
#print axioms Feedback.regret_eq
#print axioms Feedback.toll_nonneg
#print axioms Feedback.tax_nonneg
#print axioms Feedback.loss_nonneg
#print axioms Feedback.surcharge_nonneg
#print axioms Feedback.regret_lower
#print axioms Feedback.trusted
#print axioms Feedback.truth_regret
#print axioms Feedback.oracle_zero
#print axioms Feedback.full_reference
#print axioms Feedback.fixed_tax
#print axioms Feedback.fixed_score
#print axioms Feedback.fixed_gap

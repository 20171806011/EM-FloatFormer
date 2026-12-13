import TwoJointThresholds

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section DialSignal

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}

def light (f : ℝ → ℝ) (x : ℝ) := 1/2+f x/4

def colorLaw (f : ℝ → ℝ) (x : Action) (e : Bool) :=
  (1+sg e*light f x.val)/2

theorem light_noise (h : dial f) (x : Action) (e : Bool) :
    1/8≤colorLaw f x e ∧ colorLaw f x e≤7/8 := by
  have hv := dial_unit h x.property
  cases e <;> norm_num [colorLaw,light,sg] <;> constructor <;> linarith only [hv.1,hv.2]

def litFog (h : dial f) (a : Facing J) (x : Action) : Fog J Bool where
  law := colorLaw f x
  pmf := by
    refine ⟨fun e => le_trans (by norm_num) (light_noise h x e).1,?_⟩
    rw [Fintype.sum_bool]
    norm_num [colorLaw,sg]
    ring
  pole e := if e then a else antipode a

theorem lit_mean (h : dial f) (a : Facing J) (x : Action) :
    fogMean (litFog h a x)=light f x.val • a.v := by
  apply PiLp.ext
  intro i
  simp only [fogMean,Fintype.sum_bool,litFog,antipode,colorLaw,
    Bool.false_eq_true,ite_false,ite_true,PiLp.add_apply,PiLp.smul_apply,
    PiLp.neg_apply,smul_eq_mul]
  norm_num [sg]
  ring

theorem light_linear (h : dial f) (a : Facing J) :
    linearAxis (litFog h a) (light f) := by
  refine ⟨fun x hx y hy he => ?_,continuousOn_const.add (h.2.1.div_const 4),
    0,a,fun x => by rw [lit_mean,zero_add]⟩
  unfold light
  linarith only [h.1 hx hy he]

theorem light_span (h : dial f) : spanSize (light f)=1/4 := by
  norm_num [spanSize,light,h.2.2.1,h.2.2.2]

theorem light_decode (h : dial f) : unitLine (light f)=f := by
  funext x
  rw [unitLine,normValue,light_span h,light,light,h.2.2.1]
  ring

end DialSignal

section SkewCurve

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}

def skewA (same : Bool) (t : ℝ) := if same then (9/10:ℝ) else 9/10+27*t/4
def skewB (same : Bool) (t : ℝ) := if same then 9*t/4 else 0

def skewDial (same : Bool) (t x : ℝ) :=
  x+skewA same t*x*(1-x)*(1-2*x)+skewB same t*x*(1-x)

def fineSkew (t : ℝ) := 0<t ∧ t≤1/1000000

theorem skew_coeff (ht : fineSkew t) (same : Bool) :
    0≤skewA same t ∧ 0≤skewB same t ∧ skewA same t/2+skewB same t≤3/5 := by
  cases same <;> norm_num [skewA,skewB] <;> constructor <;> linarith only [ht.1,ht.2]

theorem skew_secant (ht : fineSkew t) (same : Bool)
    (hx : unitPt x) (hy : unitPt y) (h : x≤y) :
    2/5*(y-x)≤skewDial same t y-skewDial same t x := by
  have hv : -1/2≤1-3*(x+y)+2*(x^2+x*y+y^2) := by
    linarith only [sq_nonneg (x-1/2),sq_nonneg (y-1/2),sq_nonneg (x+y-1)]
  have hw : -1≤1-x-y := by linarith only [hx.2,hy.2]
  obtain ⟨ha,hb,he⟩ := skew_coeff ht same
  have hu : 2/5≤1+skewA same t*(1-3*(x+y)+2*(x^2+x*y+y^2))+skewB same t*(1-x-y) := by
    linarith only [he,mul_le_mul_of_nonneg_left hv ha,mul_le_mul_of_nonneg_left hw hb]
  unfold skewDial
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)]

theorem skew_dial (ht : fineSkew t) (same : Bool) : dial (skewDial same t) := by
  refine ⟨fun x hx y hy he => ?_,?_,?_,?_⟩
  · linarith only [skew_secant ht same hx hy he.le,he]
  · unfold skewDial;fun_prop
  · norm_num [skewDial]
  norm_num [skewDial]

theorem skew_apart (ht : fineSkew t) (same : Bool) (hx : unitPt x) (hy : unitPt y) :
    4/5*|x-y|≤ |ripple (skewDial same t x)-ripple (skewDial same t y)| := by
  unfold ripple
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_trans (by linarith only [skew_secant ht same hx hy h]) (neg_le_abs _)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact le_trans (by linarith only [skew_secant ht same hy hx h]) (le_abs_self _)

theorem skew_left (same : Bool) (t : ℝ) :
    ripple (skewDial same t (1/3))= -1/5+t := by
  cases same <;> norm_num [ripple,skewDial,skewA,skewB] <;> ring

theorem skew_right (same : Bool) (t : ℝ) :
    ripple (skewDial same t (2/3))=1/5+(if same then t else -t) := by
  cases same <;> norm_num [ripple,skewDial,skewA,skewB] <;> ring

end SkewCurve

section ThirdLock

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}

def thirds : Finset ℝ := {1/3,2/3}

theorem thirds_valid : CutsIn thirds ∧ routeDomain true thirds 3 := by
  refine ⟨?_,?_,fun _ => ?_⟩
  · intro x hx
    rcases (show x=1/3 ∨ x=2/3 by simpa [thirds] using hx) with rfl|rfl <;> norm_num
  · norm_num [thirds]
  intro x hx
  rcases (show x=1/3 ∨ x=2/3 by simpa [thirds] using hx) with rfl|rfl <;>
    norm_num [twice,thirds]

theorem two_cycle (hd : routeDomain true G 3) (hx : x∈G)
    (h₁ : twice x≠0) (h₂ : twice x≠x)
    (h₃ : twice (twice x)≠0) (h₄ : twice (twice x)≠twice x) :
    twice (twice x)=x := by
  have hn := hd.1
  have hy := (hd.2 rfl _ hx).resolve_left h₁
  have hz := (hd.2 rfl _ hy).resolve_left h₃
  by_contra h
  have he : ({twice (twice x),twice x,x} : Finset ℝ)⊆G := by
    intro y hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact hz
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact hy
    rwa [Finset.mem_singleton.mp hu]
  have hh := Finset.card_le_card he
  simp [h,h₂,h₄] at hh
  omega

theorem third_left (hd : routeDomain true G 3) (hx : Listed G x)
    (he : |x-1/3|≤1/60) : x=1/3 := by
  have ht := abs_le.mp he
  have hm := (hx.resolve_left (by linarith only [ht])).resolve_left (by linarith only [ht])
  have hu : twice x=2*x := by rw [twice,ite_eq_left (by linarith only [ht])]
  have hv : twice (twice x)=4*x-1 := by
    rw [hu,twice,ite_eq_right (by linarith only [ht])]
    ring
  have hh := two_cycle hd hm (by linarith only [hu,ht]) (by linarith only [hu,ht])
    (by linarith only [hv,ht]) (by linarith only [hu,hv,ht])
  linarith only [hh,hv]

theorem third_right (hd : routeDomain true G 3) (hx : Listed G x)
    (he : |x-2/3|≤1/60) : x=2/3 := by
  have ht := abs_le.mp he
  have hm := (hx.resolve_left (by linarith only [ht])).resolve_left (by linarith only [ht])
  have hu : twice x=2*x-1 := by rw [twice,ite_eq_right (by linarith only [ht])]
  have hv : twice (twice x)=4*x-2 := by
    rw [hu,twice,ite_eq_left (by linarith only [ht])]
    ring
  have hh := two_cycle hd hm (by linarith only [hu,ht]) (by linarith only [hu,ht])
    (by linarith only [hv,ht]) (by linarith only [hu,hv,ht])
  linarith only [hh,hv]

end ThirdLock

section MarkDistances

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}

theorem skew_lock_left (ht : fineSkew t) (hg : CutsIn G) (hd : routeDomain true G 3)
    (hx : Listed G x) (he : |ripple (skewDial same t x)+1/5|≤1/100) :
    x=1/3 := by
  have hh := skew_apart ht same (listed_unit hg hx) (show unitPt (1/3) by norm_num [unitPt])
  rw [skew_left] at hh
  apply third_left hd hx
  have hu : |ripple (skewDial same t x)-(-1/5+t)|≤11/1000 :=
    abs_le.mpr ⟨by linarith only [abs_le.mp he,ht.2],by linarith only [abs_le.mp he,ht.1]⟩
  linarith only [hh,hu]

theorem skew_lock_right (ht : fineSkew t) (hg : CutsIn G) (hd : routeDomain true G 3)
    (hx : Listed G x) (he : |ripple (skewDial same t x)-1/5|≤1/100) :
    x=2/3 := by
  have hh := skew_apart ht same (listed_unit hg hx) (show unitPt (2/3) by norm_num [unitPt])
  rw [skew_right] at hh
  apply third_right hd hx
  have hu : |ripple (skewDial same t x)-(1/5+(if same then t else -t))|≤11/1000 := by
    split <;> apply abs_le.mpr <;> constructor <;>
      linarith only [abs_le.mp he,ht.1,ht.2]
  linarith only [hh,hu]

def hasSeparateAccuracy (f : ℝ → ℝ) (G : Finset ℝ) (δ : ℝ) :=
  (∃ x,Listed G x ∧ |ripple (f x)+1/5|≤δ) ∧ (∃ y,Listed G y ∧ |ripple (f y)-1/5|≤δ)

theorem separate_attained (ht : fineSkew t) (same : Bool) :
    hasSeparateAccuracy (skewDial same t) thirds t := by
  refine ⟨⟨1/3,Or.inr (Or.inr (by simp [thirds])),?_⟩,
    ⟨2/3,Or.inr (Or.inr (by simp [thirds])),?_⟩⟩
  · rw [skew_left,show -1/5+t+1/5=t by ring,abs_of_pos ht.1]
  rw [skew_right,add_sub_cancel_left]
  split <;> simp [abs_of_pos ht.1]

theorem separate_least (ht : fineSkew t) (same : Bool)
    (hg : CutsIn G) (hd : routeDomain true G 3) (hx : Listed G x) :
    t≤ |ripple (skewDial same t x)+1/5| ∧ t≤ |ripple (skewDial same t x)-1/5| := by
  constructor
  · by_contra! hh
    rw [skew_lock_left ht hg hd hx (hh.le.trans (by linarith only [ht.2])),skew_left,
      show -1/5+t+1/5=t by ring,abs_of_pos ht.1] at hh
    exact (lt_irrefl _) hh
  by_contra! hh
  rw [skew_lock_right ht hg hd hx (hh.le.trans (by linarith only [ht.2])),skew_right,
    add_sub_cancel_left] at hh
  split at hh <;> simp [abs_of_pos ht.1] at hh

end MarkDistances

section ThirdSchedule

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}

def thirdsWalk (i : ℕ) := (i:ℝ)/3

theorem third_walls : orderWalls thirds thirdsWalk 3 := by
  refine ⟨by norm_num [thirdsWalk],by norm_num [thirdsWalk],?_,?_⟩
  · intro i hi
    interval_cases i <;> norm_num [thirdsWalk,Listed,thirds]
  intro i _
  unfold thirdsWalk
  rw [Nat.cast_succ]
  linarith

theorem third_form {z : ℕ → ℝ} (h : orderWalls G z 3) :
    jointTest 3 (wallShift (skewDial same t) z 3) δ ↔
      |ripple (skewDial same t (z 1))+1/5|≤2/3*δ+δ^2 ∧
      |ripple (skewDial same t (z 2))-1/5|≤2/3*δ+δ^2 ∧
      |ripple (skewDial same t (z 1))+ripple (skewDial same t (z 2))|≤2*δ^2 := by
  have h₀ : wallShift (skewDial same t) z 3 0=0 := by
    norm_num [wallShift,h.1,skewDial,ripple,start_bottom]
  have h₃ : wallShift (skewDial same t) z 3 3=0 := by
    norm_num [wallShift,h.2.1,skewDial,ripple,end_bottom (by decide : 0<3)]
  have h₁ : bottom true 3 1= -(1/5:ℝ) := by
    norm_num [bottom,midpointAt,halfWidth,vertical,horizontal,swing,denom,stride]
  have h₂ : bottom true 3 2=1/5 := by
    norm_num [bottom,midpointAt,halfWidth,vertical,horizontal,swing,denom,stride]
  rw [joint_three h₀ h₃,wallShift,wallShift,h₁,h₂,sub_neg_eq_add]
  ring_nf

theorem third_valid (ht : fineSkew t) (hd : δ∈Set.Icc (0:ℝ) (1/100)) :
    jointSchedule (light (skewDial same t)) 3 3 δ ↔
      t≤2/3*δ+δ^2 ∧ (same=true → t≤δ^2) := by
  rw [←joint_schedule hd.1,seamCorridor,light_decode (skew_dial ht same)]
  have hh : 2/3*δ+δ^2≤1/100 := by nlinarith only [hd.1,hd.2]
  constructor
  · rintro ⟨G,hg,hr,z,hz,hs⟩
    rw [joint_test hd.1,third_form hz] at hs
    have hl := skew_lock_left ht hg hr (hz.2.2.1 1 (by decide)) (hs.1.trans hh)
    have hu := skew_lock_right ht hg hr (hz.2.2.1 2 (by decide)) (hs.2.1.trans hh)
    rw [hl,hu,skew_left,skew_right] at hs
    refine ⟨by linarith only [(abs_le.mp hs.1).2],fun he => ?_⟩
    rw [he,ite_eq_left rfl] at hs
    linarith only [(abs_le.mp hs.2.2).2]
  rintro ⟨ha,hb⟩
  refine ⟨thirds,thirds_valid.1,thirds_valid.2,thirdsWalk,third_walls,?_⟩
  rw [joint_test hd.1,third_form third_walls,
    show thirdsWalk 1=1/3 by norm_num [thirdsWalk],show thirdsWalk 2=2/3 by norm_num [thirdsWalk],
    skew_left,skew_right]
  split
  · rename_i he
    exact ⟨abs_le.mpr ⟨by linarith only [ha,ht.1],by linarith only [ha]⟩,
      abs_le.mpr ⟨by linarith only [ha,ht.1],by linarith only [ha]⟩,
      abs_le.mpr ⟨by linarith only [ht.1,sq_nonneg δ],by linarith only [hb he]⟩⟩
  exact ⟨abs_le.mpr ⟨by linarith only [ha,ht.1],by linarith only [ha]⟩,
    abs_le.mpr ⟨by linarith only [ha],by linarith only [ha,ht.1]⟩,
    abs_le.mpr ⟨by linarith only [sq_nonneg δ],by linarith only [sq_nonneg δ]⟩⟩

end ThirdSchedule

end Feedback

#print axioms Feedback.light_noise
#print axioms Feedback.lit_mean
#print axioms Feedback.light_linear
#print axioms Feedback.light_span
#print axioms Feedback.light_decode
#print axioms Feedback.skew_coeff
#print axioms Feedback.skew_secant
#print axioms Feedback.skew_dial
#print axioms Feedback.skew_apart
#print axioms Feedback.skew_left
#print axioms Feedback.skew_right
#print axioms Feedback.thirds_valid
#print axioms Feedback.two_cycle
#print axioms Feedback.third_left
#print axioms Feedback.third_right
#print axioms Feedback.skew_lock_left
#print axioms Feedback.skew_lock_right
#print axioms Feedback.separate_attained
#print axioms Feedback.separate_least
#print axioms Feedback.third_walls
#print axioms Feedback.third_form
#print axioms Feedback.third_valid

import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace ActiveTV

/- The two active-row inequalities are the inputs of this module. -/
theorem rigid {r l m R L D : ℝ}
    (hr : r ≤ 1) (hl : -1 ≤ l)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (h1 : 9/7 ≤ 1+(r-m)/2-5*(R+D)/2)
    (h2 : 9/7 ≤ 3/4*(1+(m-l)/2)-3*(L+D)/2) :
    r=1 ∧ l= -1 ∧ m=3/7 ∧ R=0 ∧ L=0 ∧ D=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem central_event {p q : ℝ}
    (hp : p ≤ 1) (hq : q ≤ 1) (hm : p+q-1=3/7)
    (hole : p=0 ∨ p=1 ∨ q=0 ∨ q=1) :
    (p=1 ∧ q=3/7) ∨ (q=1 ∧ p=3/7) := by
  rcases hole with h|h|h|h
  · linarith
  · left; exact ⟨h,by linarith⟩
  · linarith
  · right; exact ⟨h,by linarith⟩

theorem reference_fix {p q : ℝ} (hp : p ≤ 1) (hm : p+q-1=3/7) :
    0 ≤ 5488*(q-3/7) ∧ 5488*(1-p)=5488*(q-3/7) := by
  constructor <;> linarith

theorem match_base {p b : ℝ}
    (h : 3/7+(3/4)*b = p*(1+3/4)) (k : 3/7-(3/4)*b = p*(1-3/4)) :
    p=3/7 ∧ b=3/7 := by constructor <;> linarith

theorem risk_value : (6-(9:ℝ)/7)/20=33/140 := by norm_num

def A (t : ℝ) := (1+3*t^2)/2
def B (t : ℝ) := 2*t
def a (y : ℝ) := (391+3*y^2)/392
def root (i s y : ℝ) := (7+2*i+s*y)/14

theorem density (t s : ℝ) :
    (1+3*t^2+4*s*t)/4=(A t+s*B t)/2 := by
  unfold A B; ring

theorem coefficient_root (i s y : ℝ) (hs : s^2=1) :
    392*A (root i s y) = 391+3*y^2+84*i+(42*s+12*i*s)*y+12*(i^2-4) ∧
    294*B (root i s y) = 294+84*i+42*s*y := by
  unfold root A B
  constructor
  · linear_combination 3*y^2*hs
  · ring

def fourteen (f : ℝ → ℝ) :=
   (f (-3)+f (-2)+f (-1)+f 0+f 1+f 2+f 3)
theorem full_totals (y : ℝ) :
    fourteen (fun i => A (root i (-1) y)+A (root i 1 y)) = 14*a y ∧
    fourteen (fun i => B (root i (-1) y)+B (root i 1 y)) = 14 := by
  unfold fourteen A B root a
  constructor <;> ring

def F (u v t z e : ℝ) := u + e*v - (t+3*e/4)*z

theorem normalization (x y p u e : ℝ) :
    ((x - 14*a y*p) + (3*e/4)*(u - 14*p))/28 =
      F (392*(x-6*a y)) (294*(u-6)) (a y) (5488*(p-3/7)) e/10976 := by
  unfold F
  ring

theorem a_range {y : ℝ} (hy : 0≤y) (he : y≤1) :
    391/392 ≤ a y ∧ a y ≤ 394/392 := by
  unfold a; constructor <;> nlinarith [sq_nonneg y]


theorem shoulder (u v : ℝ) : 2*max |u| |v| ≤ |u+v|+|u-v| := by
  suffices max |u| |v| ≤ (|u+v| + |u-v|)/2 by linarith
  refine max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩) <;>
    linarith only [le_abs_self (u+v), le_abs_self (u-v), neg_le_abs (u+v), neg_le_abs (u-v)]

theorem shift (v d : ℝ) : |v| ≤ |v-d| + |d| := by
  simpa only [sub_add_cancel] using abs_add_le (v-d) d

theorem matched_cost {t z : ℝ} (u v : ℝ) (ht : 3/4≤t) (hz : 0≤z) :
    2*max |u| |v| ≤
    (|F u v t z 1|+(t-3/4)*z) + (|F u v t z (-1)|+(t+3/4)*z) := by
  have hp := shift (u+v) ((t+3/4)*z)
  have hm := shift (u-v) ((t-3/4)*z)
  rw [abs_of_nonneg (mul_nonneg (by linarith : 0≤t+3/4) hz)] at hp
  rw [abs_of_nonneg (mul_nonneg (by linarith : 0≤t-3/4) hz)] at hm
  have h := shoulder u v
  unfold F
  simp only [one_mul,neg_mul,mul_one, ← sub_eq_add_neg, mul_neg, neg_div]
  linarith

theorem symmetric_lower (p : ℝ) :
    2/7 ≤ (|1-5/7|+|3/7+p-5/7|+|1-5/7|+|3/7-p-5/7|)/4 := by
  linarith only [neg_le_abs ((3:ℝ)/7+p-5/7),neg_le_abs ((3:ℝ)/7-p-5/7),
    le_abs_self ((1:ℝ)-5/7)]

theorem symmetric_attain {t u : ℝ} (e : ℝ) (ht : 391/392 ≤ t)
    (hu : u ≤ 7) (he : -1 ≤ e) :
    |F u 0 t 1568 e| + 1568*(t-3*e/4) = 3136*t - u := by
  unfold F
  rw [abs_of_nonpos (by linarith)]
  ring

def score (θ ν u v t z : ℝ) :=
  θ * |F u v t z 1| + (1-θ) * |F u v t z (-1)| + ν*u

theorem term_bound {k c : ℝ} (v z : ℝ) (hk : 0 ≤ k) (hc : |c| ≤ 2) :
    k*|v|-k*(2*|z|) ≤ k*|v-c*z| := by
  have h := shift v (c*z)
  rw [abs_mul] at h
  exact mul_sub k |v| (2*|z|) ▸ (mul_le_mul_of_nonneg_left
    (show |v|-2*|z| ≤ |v-c*z| by linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg z)]) hk)

theorem prune {θ t : ℝ} (ν u v z : ℝ) (ht : 3/4≤t) (ht' : t≤5/4)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (2*min θ (1-θ)-|ν|)*max |u| |v| - 2*|z| ≤ score θ ν u v t z := by
  have hp := term_bound (u+v) z hθ
    (abs_le.mpr ⟨by linarith,by linarith⟩ : |t+3/4|≤2)
  have hm := term_bound (u-v) z (sub_nonneg.mpr hθ')
    (abs_le.mpr ⟨by linarith,by linarith⟩ : |t-3/4|≤2)
  have hl := mul_le_mul_of_nonneg_right (min_le_left θ (1-θ)) (abs_nonneg (u+v))
  have hr := mul_le_mul_of_nonneg_right (min_le_right θ (1-θ)) (abs_nonneg (u-v))
  have hn := mul_le_mul_of_nonneg_left (shoulder u v)
    (le_min hθ (sub_nonneg.mpr hθ'))
  have hu := mul_le_mul_of_nonneg_left (le_max_left |u| |v|) (abs_nonneg ν)
  have hh := neg_le_abs (ν*u)
  rw [abs_mul] at hh
  unfold score F
  simp only [one_mul,neg_mul,mul_one, ← sub_eq_add_neg, mul_neg, neg_div]
  linarith

theorem discard_large {x z g r : ℝ} (hz : |z|≤3) (hg : 1/4≤g) (hr : 64≤r)
    (hx : g*r - 2*|z| ≤ x) : 9 ≤ x := by
  nlinarith


def blend (x l h : ℝ) := (1-x)*l+x*h
def bern (x a b c : ℝ) := (1-x)^2*a+2*x*(1-x)*b+x^2*c

theorem quad_repr (a b c l h x : ℝ) :
    let y := blend x l h
    a + b*y + c*y^2 = bern x (a+b*l+c*l^2) (a+b*(l+h)/2+c*l*h) (a+b*h+c*h^2) := by
  dsimp only [blend,bern]; ring

theorem bern_area (a b c l h : ℝ) :
    (a*h+b*h^2/2+c*h^3/3) - (a*l+b*l^2/2+c*l^3/3) =
      (h-l)*(a+b*l+c*l^2 + (a+b*(l+h)/2+c*l*h) + (a+b*h+c*h^2))/3 := by ring

theorem bern_mono {x a b c d f g : ℝ} (hx : 0 ≤ x) (he : x ≤ 1)
    (ha : a≤d) (hb : b≤f) (hc : c≤g) : bern x a b c ≤ bern x d f g := by
  unfold bern
  have h := sub_nonneg.mpr he
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hb (by positivity)))
    (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

theorem bern_range {x a b c l h : ℝ} (hx : 0 ≤ x) (he : x ≤ 1)
    (ha : l ≤ a ∧ a ≤ h) (hb : l ≤ b ∧ b ≤ h) (hc : l ≤ c ∧ c ≤ h) :
    l ≤ bern x a b c ∧ bern x a b c ≤ h := by
  have h1 := bern_mono hx he ha.1 hb.1 hc.1
  have h2 := bern_mono hx he ha.2 hb.2 hc.2
  rw [show bern x l l l = l by unfold bern; ring] at h1
  rw [show bern x h h h = h by unfold bern; ring] at h2
  exact ⟨h1,h2⟩

theorem bern_major {x : ℝ} (hx : 0 ≤ x) (he : x ≤ 1) (a b c : ℝ) :
    |bern x a b c| ≤ bern x |a| |b| |c| := by
  refine abs_le.mpr ⟨?_,bern_mono hx he (le_abs_self _) (le_abs_self _) (le_abs_self _)⟩
  have hl := bern_mono hx he (neg_le_abs a) (neg_le_abs b) (neg_le_abs c)
  rw [show bern x (-a) (-b) (-c) = -bern x a b c by unfold bern;ring] at hl
  linarith

theorem blend_mono {x a b l h : ℝ} (hx : 0≤x) (he : x≤1)
    (ha : a≤l) (hb : b≤h) : blend x a b ≤ blend x l h :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr he))
    (mul_le_mul_of_nonneg_left hb hx)

theorem blend_major {x : ℝ} (hx : 0≤x) (he : x≤1) (a b : ℝ) :
    |blend x a b| ≤ blend x |a| |b| := by
  refine abs_le.mpr ⟨?_,blend_mono hx he (le_abs_self _) (le_abs_self _)⟩
  have hl := blend_mono hx he (neg_le_abs a) (neg_le_abs b)
  rw [show blend x (-a) (-b) = -blend x a b by unfold blend;ring] at hl
  linarith

theorem interval_distance {l h f : ℝ} (hf : l ≤ f ∧ f ≤ h) :
    max 0 (max l (-h)) ≤ |f| := by
  exact max_le (abs_nonneg _) (max_le (hf.1.trans (le_abs_self _))
    ((neg_le_neg hf.2).trans (neg_le_abs _)))

theorem signed_minor {θ ν u v t z s k : ℝ}
    (hθ : 0≤θ) (h1 : θ≤1) (hs : s=1 ∨ s= -1) (hk : k=1 ∨ k= -1) :
    θ*s*F u v t z 1 + (1-θ)*k*F u v t z (-1) + ν*u ≤ score θ ν u v t z := by
  have h : ∀ (a x : ℝ), a=1 ∨ a= -1 → a*x ≤ |x| := by
    intro a x ha
    rcases ha with rfl|rfl
    · simpa only [one_mul] using (le_abs_self x)
    · simpa only [neg_one_mul] using (neg_le_abs x)
  rw [mul_assoc θ,mul_assoc (1-θ)]
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (h _ _ hs) hθ)
    (mul_le_mul_of_nonneg_left (h _ _ hk) (sub_nonneg.mpr h1))) (ν*u)

theorem signed_affine (θ ν u v t z w s k x : ℝ) :
    let f := fun h => θ*s*F u v t h 1 + (1-θ)*k*F u v t h (-1) + ν*u
    f (blend x z w) = blend x (f z) (f w) := by
  dsimp only [F,blend]; ring

theorem band_floor {x a b t : ℝ} (hx : 0≤x) (he : x≤1)
    (ha : t≤a) (hb : t≤b) : t ≤ blend x a b := by
  have h := blend_mono hx he ha hb
  rw [show blend x t t=t by unfold blend;ring] at h
  exact h

theorem clip_quadratic {l h x a b c : ℝ}
    (hx : l≤x) (he : x≤h) (hl : 0≤a+b*l+c*l^2) (hr : 0≤a+b*h+c*h^2)
    (hv : 0<c → 2*c*l < -b → -b < 2*c*h → b^2 ≤ 4*a*c) :
    0 ≤ a+b*x+c*x^2 := by
  by_cases hp : 0<c
  · by_cases hu : 2*c*l < -b
    · by_cases hw : -b < 2*c*h
      · have hv' := hv hp hu hw
        apply nonneg_of_mul_nonneg_right _ (show 0<4*c by positivity)
        nlinarith only [sq_nonneg (b+2*c*x),hv']
      · have hh : b+c*(h+x)≤0 := by nlinarith
        nlinarith only [hr,mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr he)]
    · have hh : 0≤b+c*(l+x) := by nlinarith
      nlinarith only [hl,mul_nonneg hh (sub_nonneg.mpr hx)]
  · by_cases hw : h≤l
    · have hh : l=x := by linarith
      rwa [← hh]
    · apply nonneg_of_mul_nonneg_right _ (show 0<h-l by linarith)
      have hn := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hx)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx) hr,
        mul_nonneg (sub_nonneg.mpr he) hl, mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hw)) hn)]


open MeasureTheory
section Integrated
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem dual_integrated (u p n g : Ω → ℝ) (θ ν : ℝ)
    (hθ : 0≤θ) (h1 : θ≤1)
    (hu : Integrable u μ) (hp : Integrable p μ) (hn : Integrable n μ)
    (hg : Integrable g μ)
    (hz : (∫ y, u y ∂μ) = 0)
    (hf : ∀ y, g y ≤ θ*p y+(1-θ)*n y+ν*u y) :
    (∫ y, g y ∂μ) ≤ max (∫ y, p y ∂μ) (∫ y, n y ∂μ) := by
  have h : (∫ y, g y ∂μ) ≤ ∫ y, θ*p y+(1-θ)*n y+ν*u y ∂μ :=
    integral_mono hg (((hp.const_mul θ).add (hn.const_mul (1-θ))).add (hu.const_mul ν)) hf
  have hplus : Integrable (fun y => θ*p y+(1-θ)*n y) μ := (hp.const_mul θ).add (hn.const_mul (1-θ))
  rw [integral_add hplus (hu.const_mul ν),
      integral_add (hp.const_mul θ) (hn.const_mul (1-θ)), integral_const_mul,
      integral_const_mul,integral_const_mul,hz] at h
  let v := max (∫ y, p y ∂μ) (∫ y, n y ∂μ)
  have hp' : (∫ y, p y ∂μ) ≤ v := le_max_left _ _
  have hn' : (∫ y, n y ∂μ) ≤ v := le_max_right _ _
  change _ ≤ v
  linarith [mul_le_mul_of_nonneg_left hp' hθ, mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr h1)]

theorem mean_price (u v t : Ω → ℝ) (z : ℝ)
    (hu : Integrable u μ) (ht : Integrable t μ)
    (hp : Integrable (fun y => |F (u y) (v y) (t y) z 1|) μ)
    (hn : Integrable (fun y => |F (u y) (v y) (t y) z (-1)|) μ)
    (hz : (∫ y, u y ∂μ)=0) (h1 : (∫ y, t y ∂μ)=1) :
    |z| ≤ max (∫ y, |F (u y) (v y) (t y) z 1| ∂μ)
      (∫ y, |F (u y) (v y) (t y) z (-1)| ∂μ) := by
  have aux : ∀ b : ℝ, b=1 ∨ b= -1 →
      b*z ≤ max (∫ y, |F (u y) (v y) (t y) z 1| ∂μ)
        (∫ y, |F (u y) (v y) (t y) z (-1)| ∂μ) := by
    intro b hb
    have h := dual_integrated u _ _ (fun y => (b*z)*t y) (1/2) b
      (by norm_num) (by norm_num) hu hp hn (ht.const_mul (b*z)) hz
    rw [integral_const_mul,h1,mul_one] at h
    apply h
    intro y
    have h' (x : ℝ) : -b*x ≤ |x| := by
      rcases hb with h|h
      · rw [h,neg_one_mul]; exact neg_le_abs _
      · rw [h,neg_neg,one_mul]; exact le_abs_self _
    have h₂ := h' (F (u y) (v y) (t y) z 1)
    have h₃ := h' (F (u y) (v y) (t y) z (-1))
    unfold F at *
    linarith only [h₂,h₃]
  apply abs_le.mpr
  constructor <;> linarith only [aux 1 (Or.inl rfl),aux (-1) (Or.inr rfl)]

theorem matched_integral (u v t : Ω → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (ht : ∀ y, 3/4 ≤ t y)
    (hp : Integrable (fun y => |F (u y) (v y) (t y) z 1|+(t y-3/4)*z) μ)
    (hn : Integrable (fun y => |F (u y) (v y) (t y) z (-1)|+(t y+3/4)*z) μ)
    (hg : Integrable (fun y => max |u y| |v y|) μ) :
    (∫ y, max |u y| |v y| ∂μ) ≤
       max (∫ y, |F (u y) (v y) (t y) z 1|+(t y-3/4)*z ∂μ)
           (∫ y, |F (u y) (v y) (t y) z (-1)|+(t y+3/4)*z ∂μ) := by
  refine dual_integrated (fun _ => 0) _ _ _ (1/2) 0 (by norm_num)
      (by norm_num) (integrable_zero _ _ _) hp hn hg (by simp) ?_
  intro y
  linarith only [matched_cost (u y) (v y) (ht y) hz]

theorem integrated_band {g f : Ω → ℝ} {x b : ℝ} (hx : 0≤x) (he : x≤1)
    (hg : Integrable g μ) (hf : Integrable f μ)
    (hl : b ≤ ∫ y, g y ∂μ) (hr : b ≤ ∫ y, f y ∂μ) :
    b ≤ ∫ y, blend x (g y) (f y) ∂μ := by
  unfold blend
  rw [integral_add (hg.const_mul (1-x)) (hf.const_mul x), integral_const_mul, integral_const_mul]
  exact band_floor hx he hl hr
end Integrated


/- A rectangle inventory supplies the two lower functions g and f below.
    It is essential that their tilt weight and multiplier are the same. -/
section Threshold
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def target : ℝ := 28713487/10000000
def upper : ℝ := 287134871/100000000
def priceProof (μ : Measure Ω) (u v t : Ω → ℝ) (z : ℝ) : Prop :=
  ∃ θ ν x : ℝ, ∃ g f : Ω → ℝ, 0≤θ ∧ θ≤1 ∧ 0≤x ∧ x≤1 ∧
    Integrable g μ ∧ Integrable f μ ∧
    target ≤ (∫ y, g y ∂μ) ∧ target ≤ (∫ y, f y ∂μ) ∧
    ∀ y, blend x (g y) (f y) ≤ score θ ν (u y) (v y) (t y) z

theorem certificate_lower (u v t : Ω → ℝ) (z : ℝ)
    (hu : Integrable u μ) (ht : Integrable t μ)
    (hp : Integrable (fun y => |F (u y) (v y) (t y) z 1|) μ)
    (hn : Integrable (fun y => |F (u y) (v y) (t y) z (-1)|) μ)
    (hz : (∫ y, u y ∂μ)=0) (h1 : (∫ y, t y ∂μ)=1)
    (hproof : |z|≤3 → priceProof μ u v t z) :
    28713487/109760000000 ≤
      max (∫ y, |F (u y) (v y) (t y) z 1| ∂μ)
          (∫ y, |F (u y) (v y) (t y) z (-1)| ∂μ) / 10976 := by
  by_cases h : |z|≤3
  · obtain ⟨θ,ν,x,g,f,hθ,he,hx,hx',hg,hf,hl,hr,hp'⟩ := hproof h
    have hi : Integrable (fun y => blend x (g y) (f y)) μ :=
       (hg.const_mul (1-x)).add (hf.const_mul x)
    have hh := (integrated_band hx hx' hg hf hl hr).trans
      (dual_integrated u _ _ _ θ ν hθ he hu hp hn hi hz hp')
    unfold target at hh
    linarith
  · linarith only [h,mean_price u v t z hu ht hp hn hz h1]

theorem certificate_matched (u v t : Ω → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (ht : ∀ y, 3/4 ≤ t y)
    (hp : Integrable (fun y => |F (u y) (v y) (t y) z 1|+(t y-3/4)*z) μ)
    (hn : Integrable (fun y => |F (u y) (v y) (t y) z (-1)|+(t y+3/4)*z) μ)
    (hg : Integrable (fun y => max |u y| |v y|) μ)
    (hfloor : 103/35 ≤ ∫ y, max |u y| |v y| ∂μ) :
    103/384160 ≤
       max (∫ y, |F (u y) (v y) (t y) z 1|+(t y-3/4)*z ∂μ)
           (∫ y, |F (u y) (v y) (t y) z (-1)|+(t y+3/4)*z ∂μ) / 10976 := by
  linarith only [hfloor,matched_integral u v t z hz ht hp hn hg]
end Threshold

theorem anchor_areas :
    (1:ℝ)/3+1/15-3/20-1/4+16/49+12/49-12/49+16/49-1/4+3/4=113/98 ∧
    (1:ℝ)/3+1/15+3/20+1/4+16/49+12/49+12/49+16/49+1/4+3/4=103/35 ∧
    (103:ℝ)/35/10976=103/384160 ∧
    (3136:ℝ)/10976=2/7 := by norm_num

theorem anchor_correction {d : ℝ} (hd : 0≤d) (hs : d^2=113/2352) :
    0 < d ∧ d < 1/4 ∧
    113/98 - 2*((24*1 - 12*1^2) - (24*(1-d) - 12*(1-d)^2)) = 0 := by
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem upper_correction {x : ℝ} (hx : -1/10^8 < x) (hm : x < 0) :
    0 < -x/24 ∧ -x/24 < 1/10^8 ∧ x+24*(-x/24) = 0 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem sandwich :
    0 < target ∧
    target/10976 = 28713487/109760000000 ∧
    upper/10976 = 287134871/1097600000000 ∧
    (upper-target)/10976 = 1/1097600000000 ∧
    upper/10976 < 103/384160 ∧ (103:ℝ)/384160 < 2/7 := by
  norm_num [target,upper]

end ActiveTV
end
#print axioms ActiveTV.rigid
#print axioms ActiveTV.central_event
#print axioms ActiveTV.reference_fix
#print axioms ActiveTV.match_base
#print axioms ActiveTV.risk_value
#print axioms ActiveTV.density
#print axioms ActiveTV.coefficient_root
#print axioms ActiveTV.full_totals
#print axioms ActiveTV.normalization
#print axioms ActiveTV.a_range
#print axioms ActiveTV.shoulder
#print axioms ActiveTV.shift
#print axioms ActiveTV.matched_cost
#print axioms ActiveTV.symmetric_lower
#print axioms ActiveTV.symmetric_attain
#print axioms ActiveTV.term_bound
#print axioms ActiveTV.prune
#print axioms ActiveTV.discard_large
#print axioms ActiveTV.quad_repr
#print axioms ActiveTV.bern_area
#print axioms ActiveTV.bern_mono
#print axioms ActiveTV.bern_range
#print axioms ActiveTV.bern_major
#print axioms ActiveTV.blend_mono
#print axioms ActiveTV.blend_major
#print axioms ActiveTV.interval_distance
#print axioms ActiveTV.signed_minor
#print axioms ActiveTV.signed_affine
#print axioms ActiveTV.band_floor
#print axioms ActiveTV.clip_quadratic
#print axioms ActiveTV.dual_integrated
#print axioms ActiveTV.mean_price
#print axioms ActiveTV.matched_integral
#print axioms ActiveTV.integrated_band
#print axioms ActiveTV.certificate_lower
#print axioms ActiveTV.certificate_matched
#print axioms ActiveTV.anchor_areas
#print axioms ActiveTV.anchor_correction
#print axioms ActiveTV.upper_correction
#print axioms ActiveTV.sandwich

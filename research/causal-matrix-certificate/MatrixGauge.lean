import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace MatrixGauge
open Real MeasureTheory Set

/- Common-law regression geometry after projection on constants and the
   components of the whitened receipt. Conditional Gaussian facts are written. -/
open scoped RealInnerProductSpace
section Core
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def regret (m p : ℝ) (k : V) (d : ℝ) (u : V) :=
  (m-p)^2 + sin d^2 + ‖k-cos d • u‖^2

theorem expand {u : V} (hu : ‖u‖=1) (m p : ℝ) (k : V) (d : ℝ) :
    regret m p k d u = (m-p)^2 + 1 + ‖k‖^2 - 2*cos d*⟪k,u⟫ := by
  unfold regret
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hu,Real.norm_eq_abs,mul_one,
    sq_abs,sin_sq]
  ring

theorem mean_identity {u v : V} (hu : ‖u‖=1) (hv : ‖v‖=1) (m n p : ℝ)
    (k : V) (d b : ℝ) :
    let f := (1/2:ℝ) • (cos (d+b) • u + cos (d-b) • v)
    (regret m p k (d+b) u + regret n p k (d-b) v)/2 =
      ((m-n)/2)^2+1-‖f‖^2+(p-(m+n)/2)^2+‖k-f‖^2 := by
  intro f
  rw [expand hu, expand hv,norm_sub_sq_real]
  unfold f
  rw [real_inner_smul_right, inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem effective_gain {u v : V} (hu : ‖u‖=1) (hv : ‖v‖=1) (d b : ℝ) :
    let t := ‖u-v‖^2/4
    ‖(1/2:ℝ) • (cos (d+b) • u + cos (d-b) • v)‖^2 =
      cos d^2 * (cos b^2*(1-t)) + sin d^2*(sin b^2*t) := by
  intro t
  unfold t
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,norm_sub_sq_real,
    real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,hu,hv,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,cos_add,cos_sub]
  ring

omit [InnerProductSpace ℝ V] in
theorem separation {u v : V} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    0≤‖u-v‖^2/4 ∧ ‖u-v‖^2/4≤1 := by
  have h := norm_sub_le u v
  constructor
  · positivity
  · nlinarith [norm_nonneg (u-v)]

theorem pair_bound {u v : V} {m n p d b E : ℝ} {k : V}
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h₁ : regret m p k (d+b) u ≤ E)
    (h₂ : regret n p k (d-b) v ≤ E) :
    let t := ‖u-v‖^2/4
    ((m-n)/2)^2+1-max (cos b^2*(1-t)) (sin b^2*t) ≤ E := by
  intro t
  have h := mean_identity hu hv m n p k d b
  dsimp only at h
  rw [effective_gain hu hv] at h
  let x := cos b^2*(1-t)
  let y := sin b^2*t
  have hh : cos d^2*x+sin d^2*y ≤ max x y := by
    have hx := mul_le_mul_of_nonneg_left (le_max_left x y) (sq_nonneg (cos d))
    have hy := mul_le_mul_of_nonneg_left (le_max_right x y) (sq_nonneg (sin d))
    linarith only [hx,hy,congrArg (fun z => z*max x y) (sin_sq_add_cos_sq d)]
  unfold x y t at hh
  unfold t
  linarith only [h₁,h₂,h,hh,sq_nonneg (p-(m+n)/2),
    sq_nonneg ‖k-(1/2:ℝ) • (cos (d+b) • u + cos (d-b) • v)‖]

theorem narrow {u v : V} {m n p d b E : ℝ} {k : V}
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h₁ : regret m p k (d+b) u ≤ E)
    (h₂ : regret n p k (d-b) v ≤ E)
    (hb : sin b^2≤1/4) (he : E≤1/4) :
    ((m-n)/2)^2+sin b^2 + cos b^2*(‖u-v‖^2/4) ≤ E := by
  have h := pair_bound hu hv h₁ h₂
  dsimp only at h
  rcases le_total (sin b^2*(‖u-v‖^2/4)) (cos b^2*(1-‖u-v‖^2/4)) with hx | hx
  · rw [max_eq_left hx] at h
    linarith only [h,sin_sq_add_cos_sq b]
  · rw [max_eq_right hx] at h
    linarith only [h,he,hb,mul_le_mul_of_nonneg_left (separation hu hv).2 (sq_nonneg (sin b)),
      sq_nonneg ((m-n)/2)]

theorem no_reflection {u v : V} {m n p d b E : ℝ} {k : V}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hop : v= -u)
    (h₁ : regret m p k (d+b) u ≤ E)
    (h₂ : regret n p k (d-b) v ≤ E) (hb : sin b^2≤1/4) :
    3/4 ≤ E := by
  have ht : ‖u-v‖^2/4=1 := by
    rw [hop,sub_neg_eq_add,← two_smul ℝ u,norm_smul,hu,Real.norm_eq_abs]
    norm_num
  have h := pair_bound hu hv h₁ h₂
  dsimp only at h
  rw [ht,sub_self,mul_zero,mul_one,max_eq_right (sq_nonneg _)] at h
  linarith only [h,hb,sq_nonneg ((m-n)/2)]

theorem half_angle {u v : V} (hu : ‖u‖=1) (hv : ‖v‖=1)
    {x : ℝ} (hx : ⟪u,v⟫=cos (2*x)) :
    ‖u-v‖^2/4=sin x^2 := by
  rw [norm_sub_sq_real,hu,hv,hx,cos_two_mul,sin_sq]
  ring

theorem reached {u w : V} (hu : ‖u‖=1) (hw : ‖w‖=1)
    {m p d b c r : ℝ} (hd : cos d=cos b) (hp : (m-p)^2≤r)
    (hc : cos c≤⟪w,u⟫) (hb : 0≤cos c) :
    regret m p ((cos b*cos c) • w) d u ≤ r + sin b^2 + cos b^2 * sin c^2 := by
  rw [expand hu,hd,norm_smul,hw,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_left,
    sin_sq,sin_sq]
  linarith only [hp,mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg (cos b)) hb)]

theorem gain_step {u w : V} (hu : ‖u‖=1) (hw : ‖w‖=1) (m p d : ℝ) :
    regret m p w d u =
      (m-p)^2+sin d^2+(1-cos d)^2+cos d*‖u-w‖^2 := by
  unfold regret
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,hu,hw,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,real_inner_comm u w]
  ring
end Core


section Projection
variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem marginal_sq {f : Ω → ℝ} {L : V → Ω → ℝ} (w : V) (m : ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hL : Integrable (L w) μ) (hL2 : Integrable (fun x => (L w x)^2) μ)
    (hfl : Integrable (fun x => f x * L w x) μ)
    (h₀ : (∫ x, L w x ∂μ)=0) (h₂ : (∫ x, (L w x)^2 ∂μ)=‖w‖^2) :
    (∫ x, (f x-m-L w x)^2 ∂μ) =
    (∫ x, f x^2 ∂μ)+m^2+‖w‖^2-2*m*(∫ x, f x ∂μ)-2*(∫ x, f x*L w x ∂μ) := by
  have he : (fun x => (f x-m-L w x)^2) =
      fun x => f x ^ 2 + m^2 + (L w x)^2 - (2*m)*f x - 2*(f x*L w x) + (2*m)*L w x := by
    funext x;ring
  have ha : Integrable (fun x => f x^2+m^2) μ := hf2.add (integrable_const _)
  have hb : Integrable (fun x => f x^2+m^2+(L w x)^2) μ := ha.add hL2
  have hc : Integrable (fun x => f x^2+m^2+(L w x)^2-(2*m)*f x) μ :=
    hb.sub (hf.const_mul _)
  have hd : Integrable (fun x => f x^2+m^2+(L w x)^2-(2*m)*f x-2*(f x*L w x)) μ :=
    hc.sub (hfl.const_mul _)
  rw [he,integral_add hd (hL.const_mul _),integral_sub hc (hfl.const_mul _),
      integral_sub hb (hf.const_mul _),integral_add ha hL2,
      integral_add hf2 (integrable_const _),integral_const,probReal_univ,one_smul,
      integral_const_mul,integral_const_mul,integral_const_mul,h₀,h₂]
  ring

theorem projected {f : Ω → ℝ} {L : V → Ω → ℝ} {k : V}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hL : ∀ w, Integrable (L w) μ) (hL2 : ∀ w, Integrable (fun x => (L w x)^2) μ)
    (hfl : ∀ w, Integrable (fun x => f x * L w x) μ)
    (h₀ : ∀ w, (∫ x, L w x ∂μ)=0) (h₂ : ∀ w, (∫ x, (L w x)^2 ∂μ)=‖w‖^2)
    (hk : ∀ w, (∫ x, f x * L w x ∂μ)=⟪k,w⟫) (m d : ℝ) (u : V) :
    let p := ∫ x, f x ∂μ
    sin d^2 + (∫ x, (f x-m-L (cos d • u) x)^2 ∂μ) =
      regret m p k d u + (∫ x, (f x-p-L k x)^2 ∂μ) ∧
    regret m p k d u ≤ sin d^2 + (∫ x, (f x-m-L (cos d • u) x)^2 ∂μ) := by
  intro p
  have h : sin d^2 + (∫ x, (f x-m-L (cos d • u) x)^2 ∂μ) =
      regret m p k d u + (∫ x, (f x-p-L k x)^2 ∂μ) := by
    have hr := fun w a => marginal_sq w a hf hf2 (hL w) (hL2 w) (hfl w) (h₀ w) (h₂ w)
    unfold regret p
    rw [hr,hr,hk,hk,real_inner_self_eq_norm_sq,norm_sub_sq_real]
    ring
  exact ⟨h,by rw [h]; exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)⟩
end Projection

theorem angular_inverse {x z : ℝ} (hx : |x|≤π/2) (hz : 0≤z)
    (h : sin x^2≤sin z^2) :
    |x|≤z := by
  by_contra! hh
  have hu := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hx hh
  have hv := sin_nonneg_of_nonneg_of_le_pi hz (by linarith [pi_pos])
  have he : sin |x|^2=sin x^2 := by rw [sin_sq,sin_sq,cos_abs]
  nlinarith

theorem classify_angle {c y z s E : ℝ} (hz : 0≤z) (hy : |y|≤π/2)
    (hc : 0<cos c^2) (he : E=s+sin c^2+cos c^2*sin z^2)
    (h : s+sin c^2 +cos c^2*sin y^2 ≤ E) : |y|≤z := by
  apply angular_inverse hy hz
  exact le_of_mul_le_mul_left (by linarith) hc

theorem scalar_pair (a q : ℝ) :
    ((cos (q-a)-cos q*cos a)^2≤sin a^2) ∧ ((cos (q+a)-cos q*cos a)^2≤sin a^2) := by
  have h := sq_nonneg (cos q*sin a)
  rw [cos_sub,cos_add]
  rw [mul_pow,cos_sq'] at h
  constructor <;> linarith


/- All physical phase angles are modulo their indicated periods.
   This covering lemma uses a normalized circle with period one. -/
def near (d x y : ℝ) := ∃ k : ℤ, |x-y-k| ≤ d

theorem small_integer {k : ℤ} (hk : |(k:ℝ)| < 1) : k = 0 := by
  have h : (|k|:ℤ)<1 := by exact_mod_cast hk
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  omega

theorem unwrap {x y a d : ℝ} (hx : |x-a| ≤ d) (hy : |y-a| ≤ d)
    (hn : near d x y) (hd : 3*d<1) : x-y ≤ d := by
  obtain ⟨k,hk⟩ := hn
  have hz : |(k:ℝ)| < 1 := by
    rw [abs_lt]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy
    obtain ⟨h₅,h₆⟩ := abs_le.mp hk
    constructor <;> linarith
  rw [small_integer hz, Int.cast_zero, sub_zero] at hk
  exact (le_abs_self _).trans hk

theorem shift_near {d x y : ℝ} (h : near d x y) (p q : ℤ) :
    near d (x-p) (y-q) := by
  obtain ⟨k,hk⟩ := h
  use k-p+q
  push_cast
  rw [show x - (p : ℝ) - (y - (q : ℝ)) - (k - p + q : ℝ) = x-y-k by ring]
  exact hk

theorem short_arc (S : Set ℝ) {d : ℝ} (hd : 3*d<1)
    (h : ∀ x ∈ S, ∀ y ∈ S, near d x y) :
    ∃ c : ℝ, ∀ x ∈ S, ∃ k : ℤ, c ≤ x-k ∧ x-k ≤ c+d := by
  by_cases hn : S.Nonempty
  · obtain ⟨a,ha⟩ := hn
    let T := {y : ℝ | |y-a| ≤ d ∧ ∃ x ∈ S, ∃ k : ℤ, y = x-k}
    have him : ∀ x ∈ S, ∃ k : ℤ, x-(k:ℝ) ∈ T := by
      intro x hx
      obtain ⟨k,hk⟩ := h x hx a ha
      refine ⟨k,?_,x,hx,k,rfl⟩
      rwa [show x-(k:ℝ)-a=x-a-k by ring]
    obtain ⟨z,hz⟩ := him a ha
    have hT : T.Nonempty := ⟨_,hz⟩
    have hB : BddBelow T := by
      refine ⟨a-d,?_⟩
      intro t ht
      linarith only [(abs_le.mp ht.1).1]
    refine ⟨sInf T,?_⟩
    intro x hx
    obtain ⟨k,hk⟩ := him x hx
    refine ⟨k,csInf_le hB hk,?_⟩
    have hu : x-(k:ℝ)-d ≤ sInf T := by
      apply le_csInf hT
      intro y hy
      obtain ⟨h₁,t,ht,p,rfl⟩ := hy
      linarith only [unwrap hk.1 h₁ (shift_near (h x hx t ht) k p) hd]
    linarith
  · exact ⟨0,fun x hx => (hn ⟨x,hx⟩).elim⟩

theorem arc_area (S : Set ℝ) {d : ℝ} (h0 : 0≤d) (hd : 3*d<1)
    (hs : S ⊆ Ico 0 1) (h : ∀ x ∈ S, ∀ y ∈ S, near d x y) :
    volume.real S ≤ d := by
  obtain ⟨c,hc⟩ := short_arc S hd h
  let r := Int.fract c
  have hv : r + ⌊c⌋ = c := Int.fract_add_floor c
  have hr : 0 ≤ r := Int.fract_nonneg c
  have hr' : r < 1 := Int.fract_lt_one c
  have sub : S ⊆ Icc r (min 1 (r+d)) ∪ Icc 0 (r+d-1) := by
    intro x hx
    obtain ⟨h₀,h₁⟩ := hs hx
    obtain ⟨k,hk,hk'⟩ := hc x hx
    let i : ℤ := k+⌊c⌋
    have hi : (i:ℝ) = k + (⌊c⌋:ℝ) := by unfold i; push_cast; rfl
    have hi₁ : -(2:ℝ) < i := by linarith
    have hi₂ : (i:ℝ) < 1 := by linarith
    have hi₃ : -2 < i := by exact_mod_cast hi₁
    have hi₄ : i < 1 := by exact_mod_cast hi₂
    rcases (show i=0 ∨ i= -1 by omega) with hz|hz
    · rw [hz, Int.cast_zero] at hi
      exact Or.inl ⟨by linarith, le_min h₁.le (by linarith)⟩
    · rw [hz,Int.cast_neg,Int.cast_one] at hi
      exact Or.inr ⟨h₀,by linarith⟩
  refine (measureReal_mono (μ:=volume) sub ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨measure_Icc_lt_top,measure_Icc_lt_top⟩)).ne).trans ((measureReal_union_le _ _).trans ?_)
  rw [Real.volume_real_Icc,Real.volume_real_Icc]
  by_cases hr₁ : r+d≤1
  · rw [min_eq_right hr₁,max_eq_left (by linarith : 0 ≤ r+d-r),
        max_eq_right (by linarith : r+d-1-0 ≤ 0)]; linarith
  · rw [min_eq_left (by linarith : 1≤r+d),max_eq_left (by linarith : 0≤1-r),
        max_eq_left (by linarith : 0 ≤ r+d-1-0)]; linarith

theorem circle_capacity {I : Type*} [Fintype I] (f : ℝ → I)
    {d : ℝ} (h0 : 0≤d) (hd : 3*d<1)
    (h : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, f x=f y → near d x y) :
    1 ≤ (Fintype.card I : ℝ)*d := by
  let S := fun i => {x : ℝ | x ∈ Ico 0 1 ∧ f x = i}
  have he : (⋃ i, S i) = Ico 0 1 := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨_,hw⟩ => hw.1, fun hx => ⟨f x,hx,rfl⟩⟩
  have hS : ∀ i, volume.real (S i) ≤ d := by
    intro i
    refine arc_area (S i) h0 hd (fun _ hx => hx.1) ?_
    intro x hx y hy
    exact h x hx.1 y hy.1 (hx.2.trans hy.2.symm)
  have hm := measureReal_iUnion_fintype_le (μ:=volume) S
  rw [he,Real.volume_real_Ico_of_le (by norm_num : (0:ℝ) ≤ 1),sub_zero] at hm
  exact hm.trans ((Finset.sum_le_sum (fun i _ => hS i)).trans (by simp))


/- Work in turns. d is the single-row arc length, g the cross-row
   angular distance constraint (so a mixed cell has total length ≤2g). -/
def short (S : Set ℝ) (d : ℝ) := ∀ x ∈ S, ∀ y ∈ S, near d x y

theorem area_or (S : Set ℝ) {w t : ℝ} (h : S ⊆ Ico (0:ℝ) 1)
    (hw : volume.real S ≤ w) (h₀ : 0≤t) (hs : 3*w<1) (ht : short S t) :
    volume.real S ≤ t := by
  rcases le_total w t with h₁|h₁
  · exact hw.trans h₁
  · exact arc_area _ h₀ (by linarith) h ht

theorem matched {d g x y z : ℝ} {k i : ℤ}
    (h : |x-y-k| ≤ d) (hi : |x-z-i| ≤ g) (hj : near g y z) (ht : d+2*g<1) :
    |y-z-i+k|≤g := by
  obtain ⟨j,hj⟩ := hj
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨h₃,h₄⟩ := abs_le.mp hi
  obtain ⟨h₅,h₆⟩ := abs_le.mp hj
  have he : |((j-i+k:ℤ):ℝ)|<1 := by
    push_cast;rw [abs_lt]
    constructor <;> linarith
  have he' : ((j-i+k:ℤ):ℝ)=0 := by rw [small_integer he,Int.cast_zero]
  push_cast at he'
  rwa [show y-z-i+k=y-z-j by linarith]

theorem cross_span {d g x y z t : ℝ} {k : ℤ} (hk : |x-y-k|≤d)
    (hxz : near g x z) (hyz : near g y z)
    (hxt : near g x t) (hyt : near g y t) (hs : d+2*g<1) :
    near (2*g-|x-y-k|) z t := by
  obtain ⟨i,hi⟩ := hxz
  obtain ⟨j,hj⟩ := hxt
  have h₁ := abs_le.mp (matched hk hi hyz hs)
  have h₂ := abs_le.mp (matched hk hj hyt hs)
  have h₃ := abs_le.mp hi
  have h₄ := abs_le.mp hj
  refine ⟨j-i,?_⟩
  push_cast
  rcases le_total 0 (x-y-k) with h|h
  · rw [abs_of_nonneg h,abs_le]
    constructor <;> linarith
  · rw [abs_of_nonpos h,abs_le]
    constructor <;> linarith

theorem mixed_area {S T : Set ℝ} {d g : ℝ}
    (hS : S ⊆ Ico (0:ℝ) 1) (hT : T ⊆ Ico (0:ℝ) 1)
    (hs : S.Nonempty) (ht : T.Nonempty)
    (h₁ : short S d) (h₂ : short T d)
    (h₃ : ∀ x ∈ S, ∀ y ∈ T, near g x y)
    (h₀ : 0≤d) (hd : 3*d<1) (hg : d+2*g<1) :
    volume.real S + volume.real T ≤ 2*g := by
  have hs' := arc_area S h₀ hd hS h₁
  have ht' := arc_area T h₀ hd hT h₂
  obtain ⟨z,hz⟩ := ht
  have hw : short S (2*g-volume.real T) := by
    intro x hx y hy
    obtain ⟨k,hk⟩ := h₁ x hx y hy
    have hu : short T (2*g-|x-y-k|) := fun u hu v hv =>
      cross_span hk (h₃ _ hx _ hu) (h₃ _ hy _ hu) (h₃ _ hx _ hv) (h₃ _ hy _ hv) hg
    obtain ⟨i,hi⟩ := hu _ hz _ hz
    have ha := area_or T hT ht' ((abs_nonneg _).trans hi) hd hu
    exact ⟨k,by linarith⟩
  obtain ⟨x,hx⟩ := hs
  obtain ⟨i,hi⟩ := hw _ hx _ hx
  linarith only [area_or S hS hs' ((abs_nonneg _).trans hi) hd hw]


/- Upper bounds attained by tiling the two rows in aligned order.
   Each row has circumference one. -/
def need (d g : ℝ) : ℕ :=
  let L := ⌈1/d⌉₊
  if 2*g≤d then
    if 1-((L:ℝ)-1)*d≤g then 2*L-1 else 2*L
  else ⌈1/g⌉₊

theorem ceiling {d : ℝ} (hd : 0<d) :
    1 ≤ (⌈1/d⌉₊:ℝ)*d ∧ ((⌈1/d⌉₊:ℝ)-1)*d<1 := by
  constructor
  · exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
  · rw [← lt_div_iff₀ hd]
    linarith only [Nat.ceil_lt_add_one (show 0≤1/d by positivity)]

theorem little {d g : ℝ} {M : ℕ} (hd : 0<d) (hg : 2*g≤d)
    (h : 2*⌈1/d⌉₊≤M ∨ 2≤((M:ℝ)-1)*d+2*g) :
    need d g ≤ M := by
  unfold need
  dsimp only
  rw [ite_eq_left hg]
  let L := ⌈1/d⌉₊
  rcases h with hh | hh
  · split <;> omega
  have h₀ : ((L:ℝ)-1)*d<1 := (ceiling hd).2
  have hm : 2*L ≤ M+1 := by
    by_contra! h'
    have hw : M+2 ≤ 2*L := by omega
    have hw' : (M:ℝ)+2≤2*L := by exact_mod_cast hw
    linarith only [hh,hg,h₀,mul_le_mul_of_nonneg_right hw' hd.le]
  split
  · omega
  · next ht =>
      by_contra! hn
      have he : (M:ℝ)+1=2*L := by
        exact_mod_cast (show M+1=2*L by omega)
      change ¬ 1-((L:ℝ)-1)*d≤g at ht
      linarith only [hh,congrArg (fun x => x*d) he,ht]

theorem tie {d g : ℝ} (hd : 0<d) (hg : 2*g=d) :
    need d g = ⌈1/g⌉₊ := by
  have hg' : 0<g := by linarith
  have hh : (⌈1/g⌉₊:ℝ)*d ≥ 2 := by rw [←hg];linarith only [(ceiling hg').1]
  apply le_antisymm
  · exact little hd hg.le (Or.inr (by linarith))
  · rw [Nat.ceil_le,div_le_iff₀ hg']
    unfold need
    dsimp only
    rw [ite_eq_left hg.le]
    split
    · next h =>
      have hp : 0<⌈1/d⌉₊ := Nat.ceil_pos.mpr (by positivity)
      rw [Nat.cast_sub (show 1≤2*⌈1/d⌉₊ by omega)]
      push_cast
      have he := congrArg (fun y : ℝ => ((⌈1/d⌉₊:ℝ)-1)*y) hg
      linarith
    · push_cast
      have hp := (ceiling hd).1
      have he := congrArg (fun y : ℝ => (⌈1/d⌉₊:ℝ)*y) hg
      linarith

theorem tiling {d g : ℝ} (hd : 0<d) :
    ∃ a b : ℕ, 2*a+b = need d g ∧ 1≤(a:ℝ)*d+(b:ℝ)*g := by
  unfold need
  dsimp only
  split
  · split
    · next h =>
      have hp : 0<⌈1/d⌉₊ := Nat.ceil_pos.mpr (by positivity)
      refine ⟨⌈1/d⌉₊-1,1,by omega,?_⟩
      rw [Nat.cast_sub (show 1≤⌈1/d⌉₊ from hp)]
      push_cast
      linarith
    · refine ⟨⌈1/d⌉₊,0,by simp,?_⟩
      simpa using (ceiling hd).1
  · next h =>
    refine ⟨0,⌈1/g⌉₊,by simp,?_⟩
    simpa using (ceiling (by linarith : 0<g)).1

structure Row (I : Type*) [Fintype I] (d : ℝ) where
  cell : I → Set ℝ
  used : Finset I
  ht : ∀ i, cell i ⊆ Ico (0:ℝ) 1
  he : ∀ i, i ∈ used ↔ (cell i).Nonempty
  hs : ∀ i, short (cell i) d
  hc : (⋃ i, cell i) = Ico 0 1

section Counting
variable {I : Type*} [Fintype I] [DecidableEq I] {d g : ℝ}

def mass (r : Row I d) (i : I) := volume.real (r.cell i)

omit [DecidableEq I] in
theorem row_sum (r : Row I d) {s : Finset I} (hu : r.used ⊆ s) :
    1 ≤ ∑ i ∈ s, mass r i := by
  have h := measureReal_iUnion_fintype_le (μ:=volume) r.cell
  rw [r.hc,Real.volume_real_Ico_of_le (by norm_num : (0:ℝ)≤1),sub_zero] at h
  rw [Finset.sum_subset (Finset.subset_univ s)]
  · exact h
  · intro i _ hi
    have hi' : ¬(r.cell i).Nonempty := fun hv => hi (hu ((r.he _).mpr hv))
    unfold mass
    rw [not_nonempty_iff_eq_empty.mp hi',measureReal_empty]

omit [DecidableEq I] in
theorem row_width (r : Row I d) (hd : 0<d) (hs : 3*d<1) :
    ⌈1/d⌉₊ ≤ r.used.card := by
  have h := Finset.sum_le_card_nsmul r.used (mass r) d
    (fun i _ => arc_area _ hd.le hs (r.ht i) (r.hs i))
  rw [nsmul_eq_mul] at h
  rw [Nat.ceil_le,div_le_iff₀ hd]
  exact (row_sum r (Finset.Subset.refl _)).trans h

def joined (r t : Row I d) := r.used ∪ t.used

omit [DecidableEq I] in
theorem merge (r t : Row I d) (hd : 0<d) (hs : 3*d<1) (hg : d+2*g<1)
    (hh : ∀ i, ∀ x ∈ r.cell i, ∀ y ∈ t.cell i, near g x y) (i : I) :
    mass r i+mass t i≤max d (2*g) ∧
    (i∈r.used → i∈t.used → mass r i+mass t i≤2*g) := by
  have h : i∈r.used → i∈t.used → mass r i+mass t i≤2*g :=
    fun hr ht => mixed_area (r.ht _) (t.ht _) ((r.he i).mp hr) ((t.he i).mp ht)
      (r.hs i) (t.hs i) (hh i) hd.le hs hg
  refine ⟨?_,h⟩
  by_cases h₁ : (r.cell i).Nonempty
  · by_cases h₂ : (t.cell i).Nonempty
    · exact (h ((r.he i).mpr h₁) ((t.he i).mpr h₂)).trans (le_max_right _ _)
    · unfold mass
      rw [not_nonempty_iff_eq_empty.mp h₂,measureReal_empty,add_zero]
      exact (arc_area _ hd.le hs (r.ht i) (r.hs i)).trans (le_max_left _ _)
  · unfold mass
    rw [not_nonempty_iff_eq_empty.mp h₁,measureReal_empty,zero_add]
    exact (arc_area _ hd.le hs (t.ht i) (t.hs i)).trans (le_max_left _ _)

theorem exact_count (r t : Row I d) (hd : 0<d) (hs : 3*d<1) (hg : d+2*g<1)
    (hh : ∀ i, ∀ x ∈ r.cell i, ∀ y ∈ t.cell i, near g x y) :
    need d g ≤ (joined r t).card := by
  let S := joined r t
  let f := fun i => mass r i+mass t i
  have total : 2≤∑ i ∈ S, f i := by
    have h₁ := row_sum r (show r.used ⊆ S from Finset.subset_union_left)
    have h₂ := row_sum t (show t.used ⊆ S from Finset.subset_union_right)
    unfold f
    rw [Finset.sum_add_distrib]
    linarith
  have hh' := merge r t hd hs hg hh
  by_cases h : 2*g≤d
  · apply little hd h
    by_cases hu : Disjoint r.used t.used
    · left
      unfold joined
      rw [Finset.card_union_of_disjoint hu]
      have h₁ := row_width r hd hs
      have h₂ := row_width t hd hs
      omega
    · right
      obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp hu
      have hai : i ∈ S := Finset.mem_union_left _ hi
      have he := Finset.sum_le_card_nsmul (S.erase i) f d
        (fun j _ => (hh' j).1.trans (max_le le_rfl h))
      rw [nsmul_eq_mul,Finset.card_erase_of_mem hai,Nat.cast_sub (Finset.card_pos.mpr ⟨i,hai⟩),
        Nat.cast_one] at he
      have hr : f i ≤ 2*g := (hh' i).2 hi hi'
      rw [← Finset.sum_erase_add _ _ hai] at total
      change 2≤((S.card:ℝ)-1)*d+2*g
      linarith
  · have hh₀ : 0<g := by linarith
    have he := Finset.sum_le_card_nsmul S f (2*g)
      (fun i _ => (hh' i).1.trans (max_le (by linarith) le_rfl))
    rw [nsmul_eq_mul] at he
    unfold need
    dsimp only
    rw [ite_eq_right h,Nat.ceil_le,div_le_iff₀ hh₀]
    change 1≤(S.card:ℝ)*g
    linarith

theorem both_components (r t p q : Row I d) (hd : 0<d) (hs : 3*d<1) (hg : d+2*g<1)
    (hh : ∀ i, ∀ x ∈ r.cell i, ∀ y ∈ t.cell i, near g x y)
    (hh' : ∀ i, ∀ x ∈ p.cell i, ∀ y ∈ q.cell i, near g x y)
    (hdis : Disjoint (joined r t) (joined p q)) :
    2*need d g ≤ Fintype.card I := by
  have h₁ := exact_count r t hd hs hg hh
  have h₂ := exact_count p q hd hs hg hh'
  have h := Finset.card_le_univ (joined r t ∪ joined p q)
  rw [Finset.card_union_of_disjoint hdis] at h
  omega
end Counting

end MatrixGauge
end
#print axioms MatrixGauge.expand
#print axioms MatrixGauge.mean_identity
#print axioms MatrixGauge.effective_gain
#print axioms MatrixGauge.separation
#print axioms MatrixGauge.pair_bound
#print axioms MatrixGauge.narrow
#print axioms MatrixGauge.no_reflection
#print axioms MatrixGauge.half_angle
#print axioms MatrixGauge.reached
#print axioms MatrixGauge.gain_step
#print axioms MatrixGauge.marginal_sq
#print axioms MatrixGauge.projected
#print axioms MatrixGauge.angular_inverse
#print axioms MatrixGauge.classify_angle
#print axioms MatrixGauge.scalar_pair
#print axioms MatrixGauge.small_integer
#print axioms MatrixGauge.unwrap
#print axioms MatrixGauge.shift_near
#print axioms MatrixGauge.short_arc
#print axioms MatrixGauge.arc_area
#print axioms MatrixGauge.circle_capacity
#print axioms MatrixGauge.area_or
#print axioms MatrixGauge.matched
#print axioms MatrixGauge.cross_span
#print axioms MatrixGauge.mixed_area
#print axioms MatrixGauge.ceiling
#print axioms MatrixGauge.little
#print axioms MatrixGauge.tie
#print axioms MatrixGauge.tiling
#print axioms MatrixGauge.row_sum
#print axioms MatrixGauge.row_width
#print axioms MatrixGauge.merge
#print axioms MatrixGauge.exact_count
#print axioms MatrixGauge.both_components

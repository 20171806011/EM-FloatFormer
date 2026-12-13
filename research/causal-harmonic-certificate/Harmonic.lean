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
namespace Harmonic
open Real MeasureTheory Set

/- A single standardized receipt statistic S with common law is enough.
   Its construction from a random field is outside this file. -/
def loss (m a b d : ℝ) := (m-a)^2+(b-cos d)^2+sin d^2
def cert (m a d : ℝ) := (m-a)^2+sin d^2

section Prediction
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {S f : Ω → ℝ}

theorem integrated_square (hf : Integrable f μ) (hs : Integrable S μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hs2 : Integrable (fun x => S x ^ 2) μ)
    (hfs : Integrable (fun x => f x * S x) μ)
    (h0 : (∫ x, S x ∂μ)=0) (h1 : (∫ x, S x ^ 2 ∂μ)=1) (u v : ℝ) :
    (∫ x, (f x - u - v * S x)^2 ∂μ) =
    (∫ x, f x^2 ∂μ) + u^2 + v^2 - 2*u*(∫ x, f x ∂μ) - 2*v*(∫ x, f x * S x ∂μ) := by
  have he : (fun x => (f x - u - v * S x)^2) =
      fun x => f x ^ 2 + u^2 + v^2 * (S x)^2 - (2*u) * f x -
        (2*v)*(f x * S x) + (2*u*v) * S x := by
    funext x; ring
  have ha : Integrable (fun x => f x ^ 2 + u^2) μ := hf2.add (integrable_const _)
  have hb : Integrable (fun x => f x ^ 2 + u^2 + v^2 * (S x)^2) μ :=
    ha.add (hs2.const_mul _)
  have hc : Integrable (fun x => f x ^ 2 + u^2 + v^2 * (S x)^2 - (2*u) * f x) μ :=
    hb.sub (hf.const_mul _)
  have hd : Integrable (fun x => f x ^ 2 + u^2 + v^2 * (S x)^2 - (2*u) * f x -
        (2*v)*(f x * S x)) μ := hc.sub (hfs.const_mul _)
  rw [he,integral_add hd (hs.const_mul _),integral_sub hc (hfs.const_mul _),
      integral_sub hb (hf.const_mul _),integral_add ha (hs2.const_mul _),
      integral_add hf2 (integrable_const _),integral_const,probReal_univ,one_smul,
      integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,h0,h1]
  ring

theorem projection (hf : Integrable f μ) (hs : Integrable S μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hs2 : Integrable (fun x => S x ^ 2) μ)
    (hfs : Integrable (fun x => f x * S x) μ)
    (h0 : (∫ x, S x ∂μ)=0) (h1 : (∫ x, S x ^ 2 ∂μ)=1) (m d : ℝ) :
    let a := ∫ x, f x ∂μ
    let b := ∫ x, f x*S x ∂μ
    (∫ x, (f x-m-cos d*S x)^2 ∂μ) + sin d^2 =
      loss m a b d + (∫ x, (f x-a-b*S x)^2 ∂μ) ∧
    loss m a b d ≤ (∫ x, (f x-m-cos d*S x)^2 ∂μ) + sin d^2 := by
  intro a b
  have h : (∫ x, (f x-m-cos d*S x)^2 ∂μ) + sin d^2 =
      loss m a b d + (∫ x, (f x-a-b*S x)^2 ∂μ) := by
    rw [integrated_square hf hs hf2 hs2 hfs h0 h1,
        integrated_square hf hs hf2 hs2 hfs h0 h1]
    unfold a b loss; ring
  exact ⟨h,by rw [h]; exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)⟩
end Prediction

theorem cert_min (m a d b : ℝ) :
    loss m a (cos d) d = cert m a d ∧ cert m a d ≤ loss m a b d := by
  unfold loss cert
  constructor <;> nlinarith [sq_nonneg (b-cos d)]

theorem choose_query (x y : ℝ) :
    let q := (x+y)/2-π/2
    cos (x-q) = -sin ((x-y)/2) ∧ cos (y-q) = sin ((x-y)/2) := by
  intro q
  rw [show x-q=(x-y)/2+π/2 by unfold q;ring,
      show y-q= -((x-y)/2)+π/2 by unfold q;ring,cos_add_pi_div_two,cos_add_pi_div_two,
      sin_neg,neg_neg]
  exact ⟨rfl,rfl⟩

theorem read_pair_identity (m a b d y : ℝ) :
    (loss m a b (d+y) + loss (-m) a b (d-y))/2 =
    m^2+sin y^2 + a^2 + (b-cos d*cos y)^2 + (sin d*cos y)^2 := by
  unfold loss
  rw [sin_sq (d+y),sin_sq (d-y),cos_add,cos_sub,mul_pow (sin d),sin_sq y,sin_sq d]
  ring

theorem read_pair {m a b d y ε : ℝ}
    (hp : loss m a b (d+y) ≤ ε) (hm : loss (-m) a b (d-y) ≤ ε) :
    m^2+sin y^2 ≤ ε := by
  linarith only [hp,hm,read_pair_identity m a b d y,sq_nonneg a,
    sq_nonneg (b-cos d*cos y),sq_nonneg (sin d*cos y)]

theorem sine_double (x : ℝ) : sin x ^ 2 = (1-cos (2*x))/2 := by
  rw [sin_sq,cos_two_mul]; ring

theorem cert_pair_identity (m a d y : ℝ) :
    (cert m a (d+y) + cert (-m) a (d-y))/2 =
    m^2+sin y^2 + a^2 + sin d^2*cos (2*y) := by
  unfold cert
  rw [sine_double (d+y),sine_double (d-y),sine_double y,sine_double d,
      mul_add,mul_sub,cos_add,cos_sub]
  ring

theorem cert_pair {m a d y ε : ℝ} (hy : |y| ≤ π / 4)
    (hp : cert m a (d+y) ≤ ε) (hm : cert (-m) a (d-y) ≤ ε) :
    m^2+sin y^2 ≤ ε := by
  have hc : 0 ≤ cos (2*y) := by
    obtain ⟨hl,hr⟩ := abs_le.mp hy
    exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  linarith only [hp,hm,cert_pair_identity m a d y,sq_nonneg a,
    mul_nonneg (sq_nonneg (sin d)) hc]

theorem line_period (m a d : ℝ) (k : ℤ) : cert m a (d-k*π) = cert m a d := by
  have he : sin (d-k*π)^2=sin d^2 := by
    rw [sine_double,sine_double,show 2*(d-k*π)=2*d-k*(2*π) by ring,
        cos_sub_int_mul_two_pi]
  unfold cert
  rw [he]

theorem oriented_period (m a b d : ℝ) (k : ℤ) : loss m a b (d-k*(2*π)) = loss m a b d := by
  unfold loss
  rw [cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]


theorem chord {r x : ℝ} (hx : |x|≤r) (hr : r≤π/2) :
    (cos x - cos r)^2+sin x^2 ≤ sin r^2 := by
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hx
  rw [cos_abs] at hc
  have hp := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [abs_nonneg x,pi_pos] : -(π / 2) ≤ r) hr
  rw [sin_sq,sin_sq]
  nlinarith [mul_le_mul_of_nonneg_left hc hp]

theorem scalar_chord {r x : ℝ} (q : ℝ) (hx : |x|≤r) (hr : r≤π/2) :
    (cos (q-x) - cos q*cos r)^2 ≤ sin r^2 := by
  have h : (cos (q-x) - cos q*cos r)^2 +
      (sin q*(cos x-cos r)-cos q*sin x)^2 =
      (cos x - cos r)^2+sin x^2 := by
    rw [cos_sub]
    linear_combination ((cos x - cos r)^2+sin x^2) * sin_sq_add_cos_sq q
  linarith only [h,chord hx hr,sq_nonneg (sin q*(cos x-cos r)-cos q*sin x)]

theorem simultaneous_chord {r s x y : ℝ} (q : ℝ)
    (hx : |x|≤r) (hr : r≤π/2) (hy : |y|≤s) (hs : s≤π/2) :
    loss (cos (q-x)) (cos q*cos r) (cos s) y ≤ sin r^2+sin s^2 ∧
    cert (cos (q-x)) (cos q*cos r) y ≤ sin r^2+sin s^2 := by
  have h := scalar_chord q hx hr
  have k := chord hy hs
  unfold loss cert
  constructor <;> nlinarith [sq_nonneg (cos y-cos s)]

theorem sin_strict {u v : ℝ} (hu : 0≤u) (hv : v≤π/2) (h : u<v) :
    sin u^2 < sin v^2 := by
  have h1 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hv h
  have h2 := sin_nonneg_of_nonneg_of_le_pi hu (by linarith [pi_pos])
  nlinarith

theorem abs_sin_sq (t : ℝ) : sin |t| ^ 2 = sin t ^ 2 := by
  rw [sin_sq,sin_sq,cos_abs]

theorem joint_invert {m n b x : ℝ} (hm : 0<m) (hn : 0<n) (hb : 0≤b)
    (h₁ : |m*x|≤π/2) (h₂ : |n*x|≤π/2)
    (h : sin (m*x)^2+sin (n*x)^2 ≤ sin (m*b)^2+sin (n*b)^2) :
    |x|≤b := by
  by_contra! hp
  have h₃ : m*b < |m*x| := by
    rw [abs_mul,abs_of_pos hm];exact mul_lt_mul_of_pos_left hp hm
  have h₄ : n*b < |n*x| := by
    rw [abs_mul,abs_of_pos hn];exact mul_lt_mul_of_pos_left hp hn
  have h₅ := sin_strict (mul_nonneg hm.le hb) h₁ h₃
  have h₆ := sin_strict (mul_nonneg hn.le hb) h₂ h₄
  rw [abs_sin_sq] at h₅ h₆
  linarith

theorem exact_endpoint {m n b : ℝ} (q : ℝ) (hm : 0<m) (hn : 0<n)
    (hx : ℝ) (hb : |hx|≤b) (hr : m*b≤π/2) (hs : n*b≤π/2) :
    let x := m*hx
    let y := n*hx
    loss (cos (q-x)) (cos q*cos (m*b)) (cos (n*b)) y ≤ sin (m*b)^2+sin (n*b)^2 ∧
    cert (cos (q-x)) (cos q*cos (m*b)) y ≤ sin (m*b)^2+sin (n*b)^2 := by
  intro x y
  refine simultaneous_chord q ?_ hr ?_ hs
  · unfold x; rw [abs_mul,abs_of_pos hm]; exact mul_le_mul_of_nonneg_left hb hm.le
  · unfold y; rw [abs_mul,abs_of_pos hn]; exact mul_le_mul_of_nonneg_left hb hn.le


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


/- A=m/g, B=w n/g, where w=1 (signed use) or 2 (line certificate).
   The normalized latent phase z represents θ=2πz/g. The following proof
   takes as input *all* same-label pair constraints in half-angle lifts. -/
def major (A k : ℤ) (z : ℝ) := π*(A*z-k)
def minor (B j : ℤ) (w z : ℝ) := π*(B*z-j)/w
def sheet (A B k j : ℤ) := A*j-B*k
def compatible (a ε x y : ℝ) : Prop :=
  |x| ≤ a ∧ |y| ≤ a ∧ sin x ^ 2 + sin y ^ 2 ≤ ε

theorem sheet_equation (A B k j : ℤ) {w : ℝ} (hw : 0<w) (z : ℝ) :
    (B : ℝ)*major A k z - A*w*minor B j w z = π*sheet A B k j := by
  unfold major minor sheet
  push_cast
  field_simp; ring

theorem bezout (A B k j : ℤ) (hc : IsCoprime A B) (hz : sheet A B k j=0) :
    ∃ h : ℤ, k=A*h ∧ j=B*h := by
  obtain ⟨r,s,h⟩ := hc
  unfold sheet at hz
  use r*k + s*j
  constructor
  · linear_combination -k*h - s*hz
  · linear_combination -j*h + r*hz

theorem prescribe {A B : ℤ} (hc : IsCoprime A B) {w : ℝ} (hw : 0<w)
    (x y : ℝ) (i : ℤ) (h : (B:ℝ)*x-A*w*y = π*i) :
    ∃ (z : ℝ) (k j : ℤ), major A k z=x ∧ minor B j w z=y ∧ sheet A B k j=i := by
  obtain ⟨r,s,hr⟩ := hc
  have he : (r:ℝ)*A+s*B=1 := by exact_mod_cast hr
  use (r*x+s*w*y)/π,-s*i,r*i
  refine ⟨?_,?_,?_⟩
  · unfold major
    push_cast
    field_simp
    linear_combination x*he - (s:ℝ)*h
  · unfold minor
    push_cast
    field_simp
    linear_combination w*y*he + (r:ℝ)*h
  · unfold sheet
    linear_combination i*hr

def residue {N : ℕ} (hN : 0<N) (v : ℤ) : Fin N :=
  let h : (0:ℤ)<N := by exact_mod_cast hN
  ⟨(v%N).toNat,(Int.toNat_lt (Int.emod_nonneg _ (ne_of_gt h))).mpr (Int.emod_lt_of_pos _ h)⟩

theorem same_residue {N : ℕ} (hN : 0<N) (x y : ℤ)
    (he : residue hN x=residue hN y) (hgap : |(x:ℝ)-y| < N) : x=y := by
  have hn : (0:ℤ)<N := by exact_mod_cast hN
  have h : (x%N).toNat = (y%N).toNat := congrArg Fin.val he
  have hu := congrArg (fun z : ℕ => (z:ℤ)) h
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hn))] at hu
  obtain ⟨k,hk⟩ := Int.ModEq.dvd (show y ≡ x [ZMOD (N:ℤ)] from hu.symm)
  have hc : (x:ℝ)-y=(N:ℝ)*k := by exact_mod_cast hk
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  rw [hc,abs_mul,abs_of_pos hN'] at hgap
  have he' : |(k:ℝ)| < 1 := by
    exact (mul_lt_mul_iff_of_pos_left hN').mp (by simpa)
  rw [small_integer he',mul_zero] at hk
  exact sub_eq_zero.mp hk

theorem single_sheet {A B k j : ℤ} {w g m n b a ε z : ℝ}
    (hc : IsCoprime A B) (hz : sheet A B k j = 0)
    (hw : 0<w) (hg : 0<g) (hm : 0<m) (hn : 0<n)
    (ha : a ≤ π/2) (hb : 0≤b)
    (hA : m=A*g) (hB : n=B*g/w)
    (he : sin (m*b)^2+sin (n*b)^2 = ε)
    (hp : compatible a ε (major A k z) (minor B j w z)) :
    ∃ h : ℤ, |z-h| ≤ g*b/π := by
  obtain ⟨h,rfl,rfl⟩ := bezout A B k j hc hz
  let u := (z-h)*π/g
  have hx : major A (A*h) z = m*u := by
    unfold major u
    rw [hA]
    push_cast
    field_simp
  have hy : minor B (B*h) w z = n*u := by
    unfold minor u
    rw [hB]
    push_cast
    field_simp
  rw [hx,hy,←he] at hp
  have hu := joint_invert hm hn hb (hp.1.trans ha) (hp.2.1.trans ha) hp.2.2
  unfold u at hu
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hg,div_le_iff₀ hg] at hu
  exact ⟨h,(le_div_iff₀ Real.pi_pos).mpr (by linarith)⟩


theorem sheet_gap {A B k j : ℤ} {w z a ε : ℝ} {K : ℕ}
    (hw : 0<w)
    (hold : ∀ x y, compatible a ε x y → |B*x - (A:ℝ)*w*y| < π*K)
    (hp : compatible a ε (major A k z) (minor B j w z)) :
    |(sheet A B k j : ℝ)| < K := by
  have h := hold _ _ hp
  rw [sheet_equation _ _ _ _ hw,abs_mul,abs_of_pos pi_pos] at h
  exact (mul_lt_mul_iff_of_pos_left pi_pos).mp h

theorem joint_capacity {I : Type*} [Fintype I] {A B : ℤ} {w g m n b a ε : ℝ}
    {K : ℕ} (hK : 0<K)
    (f : ℝ → I) (k j : ℝ → ℤ)
    (hc : IsCoprime A B) (hw : 0<w) (hg : 0<g) (hm : 0<m) (hn : 0<n)
    (ha : a ≤ π/2) (hb : 0<b) (hs : 3*(g*b/π)<1)
    (hA : m=A*g) (hB : n=B*g/w)
    (he : sin (m*b)^2+sin (n*b)^2 = ε)
    (hold : ∀ x y, compatible a ε x y → |B*x - (A:ℝ)*w*y| < π*K)
    (hp : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, f x=f y →
      compatible a ε (major A (k x-k y) (x-y)) (minor B (j x-j y) w (x-y))) :
    ⌈π/(g*b*K)⌉₊ ≤ Fintype.card I := by
  let idx := fun x => sheet A B (k x) (j x)
  let fi := fun x => (f x,residue hK (idx x))
  have hnear : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, fi x=fi y →
      near (g*b/π) x y := by
    intro x hx y hy hh
    have h₁ : f x=f y := congrArg Prod.fst hh
    have h₂ : residue hK (idx x) = residue hK (idx y) := congrArg Prod.snd hh
    have hp' := hp x hx y hy h₁
    have heq : sheet A B (k x-k y) (j x-j y) = idx x - idx y := by
      unfold idx sheet; ring
    have hgap := sheet_gap hw hold hp'
    rw [heq,Int.cast_sub] at hgap
    have hz : sheet A B (k x-k y) (j x-j y) = 0 := by
      rw [heq,same_residue hK (idx x) (idx y) h₂ hgap,sub_self]
    exact single_sheet hc hz hw hg hm hn ha hb.le hA hB he hp'
  have hh := circle_capacity fi (by positivity) hs hnear
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← mul_div_assoc,
      le_div_iff₀ pi_pos] at hh
  rw [Nat.ceil_le,div_le_iff₀ (by positivity)]
  linarith

theorem crude_support {A B : ℤ} {w a ε x y : ℝ}
    (hw : 0<w) (hA : 0≤(A:ℝ)) (hB : 0≤(B:ℝ)) (hp : compatible a ε x y) :
    |B*x-(A:ℝ)*w*y| ≤ ((B:ℝ)+A*w)*a := by
  have hv := abs_sub (B*x : ℝ) ((A:ℝ)*w*y)
  rw [abs_mul,abs_mul,abs_of_nonneg hB,abs_of_nonneg (mul_nonneg hA hw.le)] at hv
  rw [add_mul]
  exact hv.trans (add_le_add (mul_le_mul_of_nonneg_left hp.1 hB)
    (mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hA hw.le)))

theorem controlled_sheet {A B : ℤ} {w x y a ε : ℝ}
    (hw : 0<w) (hc : IsCoprime A B) (ha : a≤π/2)
    (h : compatible a ε x y) {N i : ℤ} (hN : 0<(N:ℝ))
    (hi : 0≤(i:ℝ)) (hi' : (i:ℝ)≤N)
    (hz : (B:ℝ)*x-A*w*y=π*N) :
    ∃ (z : ℝ) (k j : ℤ), sheet A B k j=i ∧
      ∀ q : ℝ, loss (cos (q-(2*major A k z-x))) (cos q*cos |x|) (cos |y|)
          (2*minor B j w z-y) ≤ ε ∧
        cert (cos (q-(2*major A k z-x))) (cos q*cos |x|) (2*minor B j w z-y) ≤ ε := by
  let t := (i:ℝ)/N
  have he : (B:ℝ)*(t*x)-A*w*(t*y)=π*i := by
    unfold t
    field_simp
    linear_combination (i:ℝ)*hz
  obtain ⟨z,k,j,hx,hy,hz'⟩ := prescribe hc hw _ _ i he
  have ht : |2*t-1| ≤ 1 := by
    have ht₁ : 0≤t := div_nonneg hi hN.le
    have ht₂ : t≤1 := (div_le_iff₀ hN).mpr (by rw [one_mul]; exact hi')
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have step (r : ℝ) : |2*(t*r)-r|≤|r| := by
    rw [show 2*(t*r)-r=(2*t-1)*r by ring,abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (abs_nonneg r)
  refine ⟨z,k,j,hz',?_⟩
  intro q
  rw [hx,hy]
  obtain ⟨h₁,h₂⟩ := simultaneous_chord q (step x) (h.1.trans ha) (step y) (h.2.1.trans ha)
  rw [abs_sin_sq,abs_sin_sq] at h₁ h₂
  exact ⟨h₁.trans h.2.2,h₂.trans h.2.2⟩


/- One extra sign bit is selected *before* the query.
   s denotes one of the two possible orientations, not a random coin. -/
theorem coherent_sign {b₁ b₂ d₁ d₂ : ℝ}
    (hb : cos (b₁-b₂)>0)
    (he : b₁-b₂=d₁-d₂)
    (h₁ : sin d₁^2≤1/4) (h₂ : sin d₂^2≤1/4) :
    0<cos d₁ * cos d₂ := by
  have h : |sin d₁|≤1/2 := by rw [abs_le]; constructor <;> nlinarith
  have k : |sin d₂|≤1/2 := by rw [abs_le]; constructor <;> nlinarith
  have hu : sin d₁ * sin d₂ ≤ 1/4 := by
    have hl := mul_le_mul h k (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hl
    linarith only [hl, le_abs_self (sin d₁ * sin d₂)]
  rw [he,cos_sub] at hb
  have hc : (cos d₁*cos d₂)^2 ≥ (3/4)^2 := by
    rw [mul_pow,cos_sq',cos_sq']
    rw [sq (3/4:ℝ)]
    exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  nlinarith

theorem sign_radius {d t ε : ℝ} (_ht : 0≤t) (he : t^2=1-ε)
    (hε : sin d^2≤ε) : t ≤ |cos d| ∧ |cos d|≤1 := by
  have h := sin_sq_add_cos_sq d
  exact ⟨by nlinarith [abs_nonneg (cos d),sq_abs (cos d)],abs_cos_le_one d⟩

theorem one_bit {m p d t ε : ℝ} (ht : 0≤t) (he : t^2=1-ε)
    (h : cert m p d ≤ ε) (orient : 0≤cos d) :
    loss m p ((1+t)/2) d ≤ ε+(1-t)^2/4 := by
  unfold cert at h
  have h₁ := sign_radius ht he (show sin d^2 ≤ ε by nlinarith [sq_nonneg (m-p)])
  rw [abs_of_nonneg orient] at h₁
  unfold loss
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr h₁.1) (sub_nonneg.mpr h₁.2)]

theorem other_bit {m p d t ε : ℝ} (ht : 0≤t) (he : t^2=1-ε)
    (h : cert m p d ≤ ε) (orient : cos d≤0) :
    loss m p (-(1+t)/2) d ≤ ε+(1-t)^2/4 := by
  unfold cert at h
  have h₁ := sign_radius ht he (show sin d^2 ≤ ε by nlinarith [sq_nonneg (m-p)])
  rw [abs_of_nonpos orient] at h₁
  unfold loss
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr h₁.1) (sub_nonneg.mpr h₁.2)]

theorem inflation_scale {t ε : ℝ} (ht : 0≤t) (he : t^2=1-ε) :
    (1-t)^2/4=ε^2/(4*(1+t)^2) := by
  have h : ε=(1-t)*(1+t) := by nlinarith
  rw [h];field_simp

theorem scalar_intervals {x y z r d : ℝ} (hr : 0≤r) (hd : 0≤d)
    (hxy : |x-y|≤2*r) (hx : |x-z|≤r+d) (hy : |y-z|≤r+d) :
    ∃ p : ℝ, |x-p| ≤ r ∧ |y-p| ≤ r ∧ |z-p| ≤ d := by
  use max (x-r) (max (y-r) (z-d))
  obtain ⟨h₁,h₂⟩ := abs_le.mp hxy
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx
  obtain ⟨h₅,h₆⟩ := abs_le.mp hy
  simp only [abs_le]
  simp only [max_def]; split_ifs <;> exact
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem cos_gap (x y : ℝ) : |cos x - cos y| ≤ 2*|sin ((x-y)/2)| := by
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [abs_sin_le_one ((x+y)/2)]) (abs_nonneg _)

set_option maxHeartbeats 650000 in
theorem three_marginals {a b : ℝ} (q : ℝ) (ha : 0≤a) (hu : a≤π/2)
    (hd : (2*sin (a/2)-sin a)^2 + sin b^2 ≤ sin a^2) :
    ∃ p : ℝ, (cos (q+a)-p)^2 ≤ sin a^2 ∧ (cos (q-a)-p)^2 ≤ sin a^2 ∧
      (cos q-p)^2 + sin b^2 ≤ sin a^2 := by
  have hr := sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos])
  have ht := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0≤a/2) (by linarith [pi_pos])
  have hd' : 0≤2*sin (a/2)-sin a := by
    rw [show sin a=2*sin (a/2)*cos (a/2) by
      have hs := sin_two_mul (a/2)
      rw [show 2*(a/2)=a by ring] at hs
      exact hs]
    nlinarith [cos_le_one (a/2)]
  have hxy := cos_gap (q+a) (q-a)
  have hx := cos_gap (q+a) q
  have hy := cos_gap (q-a) q
  rw [show (q+a-(q-a))/2=a by ring, abs_of_nonneg hr] at hxy
  rw [show (q+a-q)/2=a/2 by ring, abs_of_nonneg ht] at hx
  rw [show (q-a-q)/2= -(a/2) by ring, sin_neg, abs_neg, abs_of_nonneg ht] at hy
  obtain ⟨p,h₁,h₂,h₃⟩ := scalar_intervals (z:=cos q) hr hd' hxy (by linarith) (by linarith)
  refine ⟨p,?_,?_,?_⟩
  · nlinarith only [(sq_le_sq.mpr (h₁.trans (le_abs_self _)))]
  · nlinarith only [(sq_le_sq.mpr (h₂.trans (le_abs_self _)))]
  · nlinarith only [(sq_le_sq.mpr (h₃.trans (le_abs_self _))),hd]


/- Fixed eight histories, all questions.  ε = r². x is the slope deficit. -/
theorem antipode (m a k d : ℝ) : loss m a k (d-π) = loss m a (-k) d := by
  unfold loss;rw [cos_sub_pi,sin_sub_pi];ring

theorem opposite {m₁ m₂ p k d₁ d₂ ε : ℝ}
    (hh : cos (d₁-d₂) ≤ 0)
    (h₁ : loss m₁ p k d₁ ≤ ε) (h₂ : loss m₂ p k d₂ ≤ ε) :
    1/2 ≤ ε := by
  unfold loss at h₁ h₂
  rw [sin_sq] at h₁ h₂
  have h : (cos d₁+cos d₂)^2 + (sin d₁+sin d₂)^2 ≤ 2 := by
    rw [cos_sub] at hh
    linarith [sin_sq_add_cos_sq d₁,sin_sq_add_cos_sq d₂]
  nlinarith only [h,h₁,h₂,sq_nonneg (sin d₁+sin d₂),sq_nonneg (2*k-cos d₁-cos d₂),
    sq_nonneg (m₁-p),sq_nonneg (m₂-p)]

theorem endpoint_budget {p k d r b ε : ℝ}
    (h₁ : loss r p k d ≤ ε) (h₂ : loss (-r) p k d ≤ ε)
    (h₃ : loss 0 p k (d+b) ≤ ε) (h₄ : loss 0 p k (d-b) ≤ ε) :
    let z := 1-k*cos d
    r^2+z^2 ≤ ε ∧ z^2+2*(1-cos b)*(1-z) ≤ ε := by
  intro z
  unfold loss at h₁ h₂ h₃ h₄
  rw [sin_sq] at h₁ h₂
  rw [sin_sq,cos_add] at h₃
  rw [sin_sq,cos_sub] at h₄
  have hx : k^2=(k*cos d)^2+(k*sin d)^2 := by
    linear_combination -k^2 * sin_sq_add_cos_sq d
  unfold z
  constructor
  · linarith only [hx,h₁,h₂,sq_nonneg p,sq_nonneg (k*sin d)]
  · linarith only [hx,h₃,h₄,sq_nonneg p,sq_nonneg (k*sin d)]

theorem minimax {z x s r ε : ℝ} (hl : 0≤x) (hu : x≤s)
    (he : r^2=2*s*(1-x))
    (h₁ : r^2+z^2≤ε) (h₂ : z^2+2*s*(1-z)≤ε) :
    r^2+x^2≤ε := by
  rcases le_total x z with h|h
  · nlinarith
  · nlinarith only [he,h₂,mul_nonneg (sub_nonneg.mpr h)
      (show 0≤2*s-x-z by linarith)]

theorem crossing {s r D : ℝ} (hs : 0<s) (hD : 0≤D) (hu : D<s^2)
    (he : r^2 = D + (2*s-s^2)) :
    let x := 1-r^2/(2*s)
    0<x ∧ x≤s/2 ∧ 2*s*(1-x)=r^2 ∧ x=(s^2-D)/(2*s) := by
  intro x
  have hx : x=(s^2-D)/(2*s) := by
    unfold x; field_simp; linarith
  have hy : 2*s*(1-x)=r^2 := by
    unfold x;field_simp;ring
  have hz : 0<x := by rw [hx];exact div_pos (by linarith) (by linarith)
  exact ⟨hz,by nlinarith,hy,hx⟩

theorem slack {s x u r : ℝ} (hr : 0<r) (ht : r≤1/2)
    (hs : 0<s) (hsu : s≤u) (hu : u≤1/2)
    (he : r^2=2*s*(1-x)) (he' : r^2=2*u-u^2) :
    u≤r^2 ∧ r*u≤s-x := by
  have h : 2*s*(s-x-u/2)=(u-s)*(2-u-2*s) := by
    linarith
  have hh : u/2≤s-x := by
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hsu)
      (show 0≤2-u-2*s by linarith),hs]
  constructor
  · nlinarith
  · nlinarith

theorem high_cos {u r c t : ℝ} (hr : 0<r) (hu : 0≤u)
    (he : r^2=2*u-u^2) (hur : u≤r^2) (h : r≤c) (hc : c≤1) (_ht : 0≤t) (hs : c^2+t^2=1) :
    u*c+r*t≤r := by
  have hvr : u≤r := by nlinarith
  have hk : 0≤r-u*c := by nlinarith
  have hv : (r-u*c)^2 - (r*t)^2 = 2*u*c*(c-r) := by
    linear_combination c^2*he - r^2*hs
  nlinarith only [hk,hv,mul_nonneg (show 0≤2*u*c by nlinarith) (sub_nonneg.mpr h)]

theorem low_cos {u r c t s x : ℝ} (hr : 0<r) (hu : 0≤u) (hc : 0≤c) (h : c≤r)
    (hs : c^2+t^2=1) (hx : 0≤x) (hus : s≤u) (hu' : u≤r^2) (he : r^2=2*s*(1-x))
    (hg : r*u≤s-x) :
    let z := x + (s-x)*(c^2/r^2)
    (r*t)^2+z^2≤r^2+x^2 ∧ (u*c)^2+z^2+2*s*(1-z)≤r^2+x^2 := by
  intro z
  have hxs : x≤s := by nlinarith
  have hz : z-x=(s-x)*(c^2/r^2) := by unfold z;ring
  have hq : 0≤c^2/r^2 := by positivity
  have hq' : c^2/r^2≤1 := by
    apply (div_le_iff₀ (by positivity : 0<r^2)).2
    nlinarith
  have h₁ : x≤z := by linarith [mul_nonneg (sub_nonneg.mpr hxs) hq]
  have h₂ : z≤s := by nlinarith
  have h₃ : (z-x)*r^2=(s-x)*c^2 := by rw [hz];field_simp
  constructor
  · have h₄ : z^2-x^2≤r^2*c^2 := by
      have hk : s^2-x^2≤(r^2)^2 := by nlinarith
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
      linarith only [congrArg (fun y => y*(s+x)) h₃,
        mul_le_mul_of_nonneg_right hk (sq_nonneg c),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)) (sq_nonneg r)]
    linarith only [h₄,congrArg (fun y => r^2*y) hs]
  · have h₄ : (u*c)^2≤(z-x)*(s-x) := by
      have hk : (r*u)^2≤(s-x)^2 := pow_le_pow_left₀ (mul_nonneg hr.le hu) hg 2
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
      linarith only [congrArg (fun y => y*(s-x)) h₃,
        mul_le_mul_of_nonneg_right hk (sq_nonneg c)]
    linarith only [h₄,he,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem exact_program {r u s b x q : ℝ} (hr : 0<r) (hu : 0≤u)
    (he : r^2=2*s*(1-x)) (he' : r^2=2*u-u^2)
    (hx : 0≤x) (hus : s≤u) (hu' : u≤r^2) (hg : r*u≤s-x) (hb : s=1-cos b) :
    ∃ p k : ℝ, loss ((1-u)*cos q+r*sin q) p k 0 ≤ r^2+x^2 ∧
      loss ((1-u)*cos q-r*sin q) p k 0 ≤ r^2+x^2 ∧
      loss (cos q) p k b ≤ r^2+x^2 ∧ loss (cos q) p k (-b) ≤ r^2+x^2 := by
  have hs : |cos q|^2+|sin q|^2=1 := by
    rw [sq_abs,sq_abs,add_comm,sin_sq_add_cos_sq]
  rcases le_total r |cos q| with h|h
  · have hh := high_cos hr hu he' hu' h (abs_cos_le_one q) (abs_nonneg _) hs
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (cos q)) hu
    have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (cos q)) hu
    have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (sin q)) hr.le
    have h₄ := mul_le_mul_of_nonneg_left (neg_le_abs (sin q)) hr.le
    have h₅ : |u*cos q+r*sin q|≤r := by rw [abs_le]; constructor <;> linarith
    have h₆ : |u*cos q-r*sin q|≤r := by rw [abs_le]; constructor <;> linarith
    use cos q,1-x
    unfold loss
    rw [sin_zero,cos_zero,cos_neg,sin_neg,neg_sq,sin_sq b]
    have h₇ := sq_le_sq.mpr (h₅.trans (le_abs_self _))
    have h₈ := sq_le_sq.mpr (h₆.trans (le_abs_self _))
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [h₈]
    · linarith only [h₇]
    · rw [hb] at he;linarith only [he]
    · rw [hb] at he;linarith only [he]
  · have hh := low_cos hr hu (abs_nonneg _) h hs hx hus hu' he hg
    dsimp only at hh
    let z := x + (s-x)*(|cos q|^2/r^2)
    change (r*|sin q|)^2 + z^2 ≤ r^2+x^2 ∧
      (u*|cos q|)^2 + z^2 + 2*s*(1-z) ≤ r^2+x^2 at hh
    rw [mul_pow, sq_abs,mul_pow u, sq_abs,hb] at hh
    use (1-u)*cos q, 1-z
    unfold loss
    rw [sin_zero,cos_zero,cos_neg,sin_neg,neg_sq,sin_sq b]
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [hh.1]
    · linarith only [hh.1]
    · linarith only [hh.2]
    · linarith only [hh.2]


/- At one name, the two antipodes cancel every possible gain. -/
theorem antipodal_lower {p k d r ε : ℝ}
    (hm : loss (-r) p k d ≤ ε)
    (hp' : loss r p k (d-π) ≤ ε) :
    1+r^2 ≤ ε := by
  rw [antipode] at hp'
  unfold loss at hm hp'
  rw [sin_sq] at hm hp'
  linarith only [hm,hp',sq_nonneg p,sq_nonneg k]

theorem ignore_read (p d m : ℝ) : loss m p 0 d=1+(m-p)^2 := by
  unfold loss;rw [sin_sq];ring

theorem pair_order {u r D s : ℝ} (hu : u≤1/2) (hs : 0<s)
    (hsu : s≤u) (he : r^2=2*u-u^2) (hu' : D<s^2) :
    (u+s)/2 < r^2-D := by
  nlinarith

theorem layers {I X : Type*} [Fintype I] (code : Bool → X → I)
    (small : Fintype.card I<4)
    (separate : ∀ x y, code false x ≠ code true y) :
    ∃ b, ∀ x y, code b x = code b y := by
  by_contra! hf
  choose x y h using hf
  let f : Bool × Bool → I := fun z => code z.1 (if z.2 then x z.1 else y z.1)
  have hi : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    cases a <;> cases b <;> cases i <;> cases j <;>
      simp [f,h,Ne.symm (h true),Ne.symm (h false),separate,
        fun x y => Ne.symm (separate x y)]
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_bool] at hh
  exact (not_le_of_gt small) hh

theorem collision {I X : Type*} [Fintype I] [Fintype X] (f : X → I)
    (small : Fintype.card I < Fintype.card X) :
    ∃ x y, x≠y ∧ f x=f y := by
  by_contra! h
  exact (not_le_of_gt small) (Fintype.card_le_of_injective f
    (fun x y e => by by_contra hn; exact h x y hn e))

end Harmonic
end
#print axioms Harmonic.integrated_square
#print axioms Harmonic.projection
#print axioms Harmonic.cert_min
#print axioms Harmonic.choose_query
#print axioms Harmonic.read_pair_identity
#print axioms Harmonic.read_pair
#print axioms Harmonic.sine_double
#print axioms Harmonic.cert_pair_identity
#print axioms Harmonic.cert_pair
#print axioms Harmonic.line_period
#print axioms Harmonic.oriented_period
#print axioms Harmonic.chord
#print axioms Harmonic.scalar_chord
#print axioms Harmonic.simultaneous_chord
#print axioms Harmonic.sin_strict
#print axioms Harmonic.abs_sin_sq
#print axioms Harmonic.joint_invert
#print axioms Harmonic.exact_endpoint
#print axioms Harmonic.small_integer
#print axioms Harmonic.unwrap
#print axioms Harmonic.shift_near
#print axioms Harmonic.short_arc
#print axioms Harmonic.arc_area
#print axioms Harmonic.circle_capacity
#print axioms Harmonic.sheet_equation
#print axioms Harmonic.bezout
#print axioms Harmonic.prescribe
#print axioms Harmonic.same_residue
#print axioms Harmonic.single_sheet
#print axioms Harmonic.sheet_gap
#print axioms Harmonic.joint_capacity
#print axioms Harmonic.crude_support
#print axioms Harmonic.controlled_sheet
#print axioms Harmonic.coherent_sign
#print axioms Harmonic.sign_radius
#print axioms Harmonic.one_bit
#print axioms Harmonic.other_bit
#print axioms Harmonic.inflation_scale
#print axioms Harmonic.scalar_intervals
#print axioms Harmonic.cos_gap
#print axioms Harmonic.three_marginals
#print axioms Harmonic.antipode
#print axioms Harmonic.opposite
#print axioms Harmonic.endpoint_budget
#print axioms Harmonic.minimax
#print axioms Harmonic.crossing
#print axioms Harmonic.slack
#print axioms Harmonic.high_cos
#print axioms Harmonic.low_cos
#print axioms Harmonic.exact_program
#print axioms Harmonic.antipodal_lower
#print axioms Harmonic.ignore_read
#print axioms Harmonic.pair_order
#print axioms Harmonic.layers
#print axioms Harmonic.collision

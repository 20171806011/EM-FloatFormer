import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
namespace PilotExchange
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

theorem cosine_scale {x : ℝ} (hx : |x|≤1) :
    x^2/4 ≤ 1-cos x ∧ 1-cos x ≤ 3*x^2/5 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (cos_bound hx)
  have hh : |x|^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hk : |x|^4≤x^2 := by
    rw [show (4:ℕ)=2+2 by rfl,pow_add,←sq_abs x]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans (le_of_eq (mul_one _))
  constructor <;> linarith only [h₁,h₂,hk,sq_nonneg x]

section Geometry
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/- w=1 for a fixed layer; w=cos b after averaging the two layers.
   z and d are freely chosen at any given terminal transcript. -/
def remCost (z : V) (d w : ℝ) (u : V) :=
  ‖z‖^2+w^2-2*w*cos d*⟪z,u⟫

theorem common_layer {u : V} (hu : ‖u‖=1) (p m : ℝ) (k : V) (d : ℝ) :
    regret m p k d u=(m-p)^2+remCost k d 1 u := by
  rw [expand hu]; unfold remCost; ring

theorem unknown_layer {u : V} (hu : ‖u‖=1) (p s : ℝ) (k : V) (d b : ℝ) :
    (regret s p k (d-b) u + regret (-s) p k (d+b) u)/2 =
    (s^2+sin b^2)+p^2+remCost k d (cos b) u := by
  rw [expand hu,expand hu,cos_sub,cos_add,sin_sq]
  unfold remCost;ring

theorem estimate {u : V} (hu : ‖u‖=1) (k : V) (d w : ℝ) :
    remCost k d w u = ‖cos d • k - w • u‖^2 + sin d^2*‖k‖^2 := by
  unfold remCost
  rw [norm_sub_sq_real,norm_smul,norm_smul,hu,mul_one,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,sin_sq];ring

theorem rem_pair {u v : V} (hu : ‖u‖=1) (hv : ‖v‖=1) (k : V) (d w : ℝ) :
    0 ≤ remCost k d w u ∧
    w^2*‖u-v‖^2/4 ≤ (remCost k d w u + remCost k d w v)/2 := by
  rw [estimate hu,estimate hv]
  constructor
  · positivity
  · have h := norm_sub_le (cos d • k - w • v) (cos d • k - w • u)
    rw [sub_sub_sub_cancel_left,←smul_sub] at h
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h₂
    linarith only [h₂,mul_nonneg (sq_nonneg (sin d)) (sq_nonneg ‖k‖),
      sq_nonneg (‖cos d • k - w • u‖-‖cos d • k - w • v‖)]

theorem sign_gap {u v : V} (p s : ℝ) (k : V) (d b : ℝ) (hb : sin b^2≤1/2) :
    s^2+sin b^2 ≤ (regret s p k (d-b) u + regret (-s) p k (d+b) v)/2 := by
  have he : (sin (d-b)^2+sin (d+b)^2)/2 =
      sin b^2+sin d^2*(1-2*sin b^2) := by
    rw [sin_sub,sin_add]
    linear_combination sin d^2 * sin_sq_add_cos_sq b + sin b^2 * sin_sq_add_cos_sq d
  unfold regret
  linarith only [he,mul_nonneg (sq_nonneg (sin d)) (show 0≤1-2*sin b^2 by linarith),
    sq_nonneg p, sq_nonneg ‖k-cos (d-b) • u‖,sq_nonneg ‖k-cos (d+b) • v‖]

theorem opposite {u : V} (hu : ‖u‖=1) (p s : ℝ) (k : V) (d : ℝ) :
    (regret s p k d u + regret s p k d (-u))/2 = 1+(s-p)^2+‖k‖^2 := by
  rw [expand hu,expand (show ‖-u‖=1 by rwa [norm_neg]),inner_neg_right]; ring

/- Gaussian data term, before taking any expectation. -/
theorem midpoint (a b y : V) :
    (‖y-a‖^2+‖y-b‖^2)/4=‖y-(1/2:ℝ) • (a+b)‖^2/2+‖a-b‖^2/8 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real,
      norm_smul,mul_pow,norm_add_sq_real,real_inner_smul_right,inner_add_right,Real.norm_eq_abs,
      sq_abs];ring

theorem log_shift (a b z : V) :
    (‖(a+z)-b‖^2-‖(a+z)-a‖^2)/2=‖a-b‖^2/2+⟪z,a-b⟫ := by
  rw [add_sub_cancel_left,show a+z-b=z+(a-b) by abel,norm_add_sq_real];ring

theorem adaptive_affinity {n : ℕ} (a b y : Fin n → V) {x : ℝ}
    (h : ∀ i, ‖a i-b i‖^2=x) :
    (∏ i, exp (-((‖y i-a i‖^2+‖y i-b i‖^2)/4))) =
      exp (-(n:ℝ)*x/8) * ∏ i, exp (-(‖y i-(1/2:ℝ) • (a i+b i)‖^2/2)) := by
  have he (i : Fin n) : exp (-((‖y i-a i‖^2+‖y i-b i‖^2)/4)) =
      exp (-(x/8))*exp (-(‖y i-(1/2:ℝ) • (a i+b i)‖^2/2)) := by
    rw [midpoint,h,←exp_add];congr 1;ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←exp_nat_mul]
  congr 2; ring
end Geometry


/- Integrate the common-transcript two-point inequalities. No assumption
   that the pilot apparatus or the intermediate name is independent of H. -/
theorem overlap_point {p q r s u v B : ℝ} (hp : p=u^2) (hq : q=v^2)
    (hr : 0≤r) (hs : 0≤s) (hh : 2*B≤r+s) (t : ℝ) (hB : 0≤B) :
    2*B*(2*t*(u*v)-t^2*(p+q)) ≤ p*r+q*s := by
  let c := 2*t*(u*v)-t^2*(p+q)
  have hc : c≤p := by
    unfold c; rw [hp,hq];linarith only [sq_nonneg (u-t*v),sq_nonneg (t*u)]
  have hc' : c≤q := by
    unfold c;rw [hp,hq];linarith only [sq_nonneg (v-t*u),sq_nonneg (t*v)]
  change 2*B*c≤_
  rcases le_total 0 c with h|h
  · linarith only [mul_le_mul_of_nonneg_right hh h,mul_le_mul_of_nonneg_right hc hr,
      mul_le_mul_of_nonneg_right hc' hs]
  · rw [hp,hq];exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (by positivity)

theorem integrated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q r s u v : Ω → ℝ} {A B : ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ) (hp' : ∫ x, p x ∂μ = 1) (hq' : ∫ x, q x ∂μ = 1)
    (hg : Integrable (fun x => u x*v x) μ) (ha : ∫ x, u x*v x ∂μ=A)
    (hpr : Integrable (fun x => p x*r x) μ) (hqs : Integrable (fun x => q x*s x) μ)
    (h₁ : ∀ x, p x=u x^2) (h₂ : ∀ x, q x=v x^2)
    (hr : ∀ x, 0≤r x) (hs : ∀ x, 0≤s x) (hh : ∀ x, 2*B≤r x+s x) (hB : 0≤B) :
    B*A^2/2 ≤ ((∫ x, p x*r x ∂μ)+(∫ x, q x*s x ∂μ))/2 := by
  let t:=A/2
  have h := integral_mono
    (((hg.const_mul (2*t)).sub ((hp.add hq).const_mul (t^2))).const_mul (2*B))
    (hpr.add hqs)
    (fun x => overlap_point (h₁ x) (h₂ x) (hr x) (hs x) (hh x) t hB)
  simp only [Pi.add_apply, Pi.sub_apply] at h
  have hpq : Integrable (fun x => p x+q x) μ := hp.add hq
  rw [integral_const_mul,integral_sub (hg.const_mul _) (hpq.const_mul _),
      integral_const_mul,integral_const_mul,integral_add hp hq,hp',hq',ha,
      integral_add hpr hqs] at h
  unfold t at h
  linarith only [h]

theorem chord_exp {D M m x d : ℝ} (hM : 1≤M) (hm : 0≤m) (hD : 0<D)
    (hd : d^2≤D) (hx : x≤2*d^2) (ht : m*D≤1+log M) :
    D*exp (m*x/4) ≤ D+2*M*d^2 := by
  have hp : 0<M := by linarith
  have h₁ : exp (m*D/2) ≤ 2*M := by
    have hl : 0≤log M := log_nonneg hM
    have hh := exp_bound_div_one_sub_of_interval (show (0:ℝ)≤1/2 by norm_num)
        (by norm_num)
    norm_num at hh
    refine (exp_le_exp.mpr (show m*D/2≤1/2+log M by linarith)).trans ?_
    rw [exp_add,exp_log hp]
    exact mul_le_mul_of_nonneg_right hh hp.le
  let r := d^2/D
  have hr : 0≤r := by unfold r; positivity
  have hr' : r≤1 := (div_le_one hD).mpr hd
  have hcv := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (m*D/2)) (sub_nonneg.mpr hr') hr
    (show 1-r+r=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at hcv
  have he : m*x/4≤r*(m*D/2) := by
    rw [show r*(m*D/2)=m*d^2/2 by unfold r; field_simp]
    linarith only [mul_le_mul_of_nonneg_left hx hm]
  have ht' := (exp_le_exp.mpr he).trans hcv
  have hw : exp (m*x/4) ≤ 1+r*(2*M) := by
    linarith only [hr,ht',mul_le_mul_of_nonneg_left h₁ hr]
  refine (mul_le_mul_of_nonneg_left hw hD.le).trans_eq ?_
  unfold r; field_simp

theorem uniform_cost {D M m x d : ℝ} (hM : 1≤M) (hm : 0≤m) (hD : 0<D)
    (hd : d^2≤D) (hs : D≤M^2*d^2) (ht : m*D≤1+log M) (ha : |d|≤1)
    (hc : x=2*(1-cos d)) :
    D/(48*M^2) ≤ x/4*exp (-m*x/8)^2/2 := by
  have h₀ : d^2/2≤x := by linarith only [hc,(cosine_scale ha).1]
  have h₁ : x≤2*d^2 := by linarith only [hc,(cosine_scale ha).2,sq_nonneg d]
  have h₂ := chord_exp hM hm hD hd h₁ ht
  have hh : D*exp (m*x/4) ≤ 6*M^2*x := by
    have hp : M≤M^2 := by nlinarith
    linarith only [h₂,hs,mul_le_mul_of_nonneg_right hp (sq_nonneg d),
      mul_le_mul_of_nonneg_left h₀ (sq_nonneg M)]
  rw [sq (exp _),←exp_add,show -m*x/8+-m*x/8 = -(m*x/4) by ring,exp_neg]
  have hp : 0<M := by linarith
  field_simp; rw [mul_comm m x] at hh; linarith only [hh]


def distGrid {N : ℕ} (D : ℝ) (i j : Fin (N+1)) : ℝ :=
  (i.val - (j.val : ℝ))*D/(N:ℝ)

theorem grid_sep {N : ℕ} (hN : 0<N) {D : ℝ} (hD : 0<D) (hD' : D≤1)
    {i j : Fin (N+1)} (h : i≠j) :
    |distGrid D i j|≤1 ∧ (distGrid D i j)^2≤D^2 ∧
      D^2≤(N:ℝ)^2*(distGrid D i j)^2 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hd : |distGrid D i j|=|i.val-(j.val:ℝ)| *D/N := by
    unfold distGrid;rw [abs_div,abs_mul,abs_of_pos hD,abs_of_pos hn]
  have hu : |i.val-(j.val:ℝ)|≤(N:ℝ) := by
    rw [abs_le]
    have hi : (i.val:ℝ) ≤ N := by exact_mod_cast (show i.val≤N by omega)
    have hj : (j.val:ℝ) ≤ N := by exact_mod_cast (show j.val≤N by omega)
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]
  have hl : 1≤|i.val-(j.val:ℝ)| := by
    have hne : i.val≠j.val := fun he => h (Fin.ext he)
    rcases lt_or_gt_of_ne hne with ht|ht
    · have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
      linarith [neg_le_abs (i.val-(j.val:ℝ))]
    · have he : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
      linarith [le_abs_self (i.val-(j.val:ℝ))]
  have hu' : |distGrid D i j|≤D := by
    rw [hd,div_le_iff₀ hn,mul_comm D]
    exact mul_le_mul_of_nonneg_right hu hD.le
  have hl' : D≤(N:ℝ)*|distGrid D i j| := by
    rw [hd,mul_div_cancel₀ _ hn.ne']
    simpa using mul_le_mul_of_nonneg_right hl hD.le
  refine ⟨hu'.trans hD',?_,?_⟩
  · simpa using pow_le_pow_left₀ (abs_nonneg _) hu' 2
  · simpa [mul_pow] using pow_le_pow_left₀ hD.le hl' 2

theorem old_cut {M : ℕ} {D m R : ℝ} (hM : 0<M) (hD : 0<D) (hD' : D≤1)
    (hm : 0≤m) (ht : m*D^2≤1+log M) (f : Fin (M+1) → Fin M)
    (h : ∀ i j, i≠j → f i=f j →
      let x := 2*(1-cos (distGrid D i j))
      x/4*exp (-m*x/8)^2/2 ≤ R) :
    D^2/(48*(M:ℝ)^2) ≤ R := by
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨h₁,h₂,h₃⟩ := grid_sep hM hD hD' hij
  exact (uniform_cost (by exact_mod_cast hM : (1:ℝ)≤M) hm (by positivity)
    h₂ h₃ ht h₁ rfl).trans (h i j hij he)

theorem choose_best {I : Type*} [Fintype I] [Nonempty I] (r p : I → ℝ) {R : ℝ}
    (h : ∀ i, 0≤p i) (h₀ : ∑ i, p i=1) (h₁ : ∑ i, p i*r i ≤ R) :
    ∃ i, r i ≤ R := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (h j))
  rw [←Finset.sum_mul,h₀,one_mul] at ht
  exact ⟨i,ht.trans h₁⟩

theorem terminal_cut {L : ℕ} (hL : 0<L) {R : ℝ} (r p : Fin (L+1) → Fin L → ℝ)
    (hp : ∀ i j, 0≤p i j) (h₀ : ∀ i, ∑ j, p i j=1) (h₁ : ∀ i, ∑ j, p i j*r i j ≤ R)
    (hh : ∀ i j k, 2*(1-cos (distGrid 1 i j))/4 ≤ (r i k+r j k)/2) :
    1/(8*(L:ℝ)^2) ≤ R := by
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  choose f hf using fun i => choose_best (r i) (p i) (hp i) (h₀ i) (h₁ i)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨hu,_,hl⟩ := grid_sep hL (by norm_num : (0:ℝ)<1) le_rfl hij
  have hfi := hf i
  rw [he] at hfi
  have hge : distGrid 1 i j ^ 2 ≤ 8*R := by
    linarith only [hfi,hf j,hh i j (f j),(cosine_scale hu).1]
  rw [div_le_iff₀ (by positivity : 0<8*(L:ℝ)^2)]
  linarith only [hl,mul_le_mul_of_nonneg_left hge (sq_nonneg (L:ℝ))]


section Alias
variable {V : Type*} [NormedAddCommGroup V]

/- Grid center z quantizes u, output v wins the nearest-candidate
   comparison against z on the residue class, y is the measured average. -/
theorem nearest {u v z y : V} {a h : ℝ} (hz : ‖z-u‖≤a)
    (hd : v=z ∨ 2*(a+h)≤‖v-z‖) (hy : ‖v-y‖≤‖z-y‖) :
    (‖y-u‖<h → v=z) ∧ ‖v-u‖ ≤ a+2*‖y-u‖ := by
  have ht := norm_sub_le (z-u) (y-u)
  rw [sub_sub_sub_cancel_right] at ht
  have ht' := norm_sub_le (v-y) (z-y)
  rw [sub_sub_sub_cancel_right] at ht'
  have ht'' := norm_sub_le (v-y) (u-y)
  rw [sub_sub_sub_cancel_right,norm_sub_rev u y] at ht''
  constructor
  · rintro hh
    exact hd.resolve_right (by linarith)
  · linarith

theorem alias_cost {u v z y : V} {a h : ℝ} (hz : ‖z-u‖≤a)
    (hd : v=z ∨ 2*(a+h)≤‖v-z‖) (hy : ‖v-y‖≤‖z-y‖) :
    ‖v-u‖^2 ≤ a^2 + if h≤‖y-u‖ then a^2+8*‖y-u‖^2 else 0 := by
  obtain ⟨hi,hj⟩ := nearest hz hd hy
  split
  · linarith only [pow_le_pow_left₀ (norm_nonneg _) hj 2,
      sq_nonneg (a-2*‖y-u‖)]
  · next ht =>
    rw [hi (not_le.mp ht),add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2

theorem quantized {u v z : V} :
    ‖z-u‖^2 ≤ 5/4*‖v-u‖^2 + 5*‖z-v‖^2 := by
  have h := norm_sub_le (z-v) (u-v)
  rw [sub_sub_sub_cancel_right,norm_sub_rev u v] at h
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖v-u‖-4*‖z-v‖)]

theorem recover_reflection {u y z v : V} (hu : ‖u‖=1) (hv : ‖v‖≤1/4)
    (hy : ‖y-u‖<1/4) (hz : ‖z-v‖<1/4) :
    ‖z‖<‖y‖ := by
  have h := norm_sub_le (z-v) (-v)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
  have h' := norm_sub_le y (y-u)
  rw [sub_sub_cancel] at h'
  linarith
end Alias

theorem split_cost {x y B : ℝ} (hx : x ≤ 10240*B) (hy : y ≤ 490*B)
    (hB : 0≤B) :
    5/4*x+5*y ≤ 16384*B := by linarith

theorem alias_budget {M m k : ℝ} (hM : 1≤M) (hk : 0<k)
    (h : 4*(1+log M)*k^2≤m) :
    exp (-(m/(2*k^2))) ≤ 1/M^2 ∧
    (1/k^2+2/m)*exp (-(m/(2*k^2))) ≤ (3/2)/(k^2*M^2) := by
  have h₀ := log_nonneg hM
  have hp : 0<M := by linarith
  have ht : 4*k^2≤m := by linarith only [h,mul_nonneg h₀ (sq_nonneg k)]
  have hm : 0<m := lt_of_lt_of_le (by positivity) ht
  have he : exp (-(m/(2*k^2)))≤1/M^2 := by
    rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hc : log M+log M≤m/(2*k^2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h,sq_nonneg k]
    have hd := exp_le_exp.mpr hc
    rwa [exp_add,exp_log hp,←sq] at hd
  refine ⟨he,?_⟩
  have hs : 1/k^2+2/m ≤ (3/2)/k^2 := by
    field_simp; linarith
  refine (mul_le_mul hs he (exp_pos _).le (by positivity)).trans_eq ?_
  field_simp

theorem coarse_constants {M k a F : ℝ} (hp : 0<M) (hk : 0<k)
    (hb : a^2*(k^2*M^2)≤250) (hf : 1/k^2≤20*F) :
    2*a^2+8*((3/2)/(k^2*M^2)) ≤ 10240*(F/M^2) := by
  have ha : a^2≤250/(k^2*M^2) := (le_div_iff₀ (by positivity)).mpr hb
  have he := mul_le_mul_of_nonneg_right hf (show 0≤512/M^2 by positivity)
  calc
    _ ≤ 2*(250/(k^2*M^2))+8*((3/2)/(k^2*M^2)) := by linarith
    _ = 1/k^2 * (512/M^2) := by field_simp;ring
    _ ≤ 20*F * (512/M^2) := he
    _ = _ := by ring


/- Helpers for the high-sample constant. The conversion of likelihoods
   into Gaussian probabilities and the limits themselves are written. -/
theorem layer_collision {M K n : ℕ} (h : M<K*(n+1))
    (f : Fin K × Fin (n+1) → Fin M) :
    ∃ i j, f i=f j ∧ (i.1≠j.1 ∨ i.2≠j.2) := by
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa)
  exact ⟨i,j,he,by
    by_contra! hh
    exact hij (Prod.ext hh.1 hh.2)⟩

theorem exact_tail {z M t : ℝ} (hp : 0<M) (ht : 0<t)
    (h : z^2/2 ≤ 2*log M - 8*log t) :
    t^8/M^2 ≤ exp (-(z^2/2)) := by
  have h' := exp_le_exp.mpr (show 8*log t-2*log M ≤ -(z^2/2) by linarith)
  rw [exp_sub,show (8:ℝ)=(↑(8:ℕ):ℝ) by norm_num,show (2:ℝ)*log M=↑(2:ℕ)*log M by norm_num,
    exp_nat_mul,exp_nat_mul,exp_log ht,exp_log hp] at h'
  exact h'

theorem top_tail {h M m t : ℝ} (hp : 0<M) (ht : 0<t)
    (he : 2*log M+4*log t ≤ m*h^2/2) :
    exp (-(m*h^2/2)) ≤ 1/(M^2*t^4) := by
  have h' := exp_le_exp.mpr (neg_le_neg he)
  rw [exp_neg,exp_neg,exp_add,show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,
      show (2:ℝ)*log M=↑(2:ℕ)*log M by norm_num,exp_nat_mul,exp_nat_mul,
      exp_log hp,exp_log ht] at h'
  rw [exp_neg,one_div];exact h'

theorem far_pair {A P S t x k m : ℝ}
    (hA : 0≤A) (hp : A ≤ P)
    (hnear : 1 ≤ t^2*(m*x/4)) (hS : x/4*P ≤ S)
    (hk : k=A/(m*t^2)) (hm : 0<m) (ht : 0<t) :
    k ≤ S := by
  rw [hk,div_le_iff₀ (by positivity)]
  have h : 0≤x := by
    by_contra! hh
    have hx := mul_nonpos_of_nonneg_of_nonpos hm.le hh.le
    linarith only [hnear,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hx]
  linarith only [mul_le_mul_of_nonneg_right hS (mul_nonneg hm.le (sq_nonneg t)),
    mul_le_mul_of_nonneg_right hnear hA, mul_le_mul_of_nonneg_left hp
      (mul_nonneg (sq_nonneg t) (mul_nonneg hm.le h))]

theorem small_pair {A P S t x d : ℝ}
    (hA : 0≤A) (hp : A ≤ P) (hd : d≤x/4) (hS : x/4*P≤S)
    (hx : 0≤x) (ht : t=d*A) : t≤S := by
  rw [ht]
  exact (mul_le_mul hd hp hA (by positivity)).trans hS


/- The hypotheses carry the two Gaussian laws at *one* fixed question.
Density squares are deliberate: they expose the exact chain affinity.
Each score is normalized after subtraction of the layer-only floor. -/
structure Experiment (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) (m D R : ℝ) where
  densityRoot : Fin (N+1) → Ω → ℝ
  cost : Fin (N+1) → Ω → ℝ
  encode : Fin (N+1) → Fin N
  unit : ∀ i, ∫ y, densityRoot i y^2 ∂μ=1
  hi : ∀ i, Integrable (fun y => densityRoot i y^2) μ
  hr : ∀ i, Integrable (fun y => densityRoot i y^2*cost i y) μ
  peak : ∀ i, ∫ y, densityRoot i y^2*cost i y ∂μ ≤ R
  hs : ∀ i y, 0≤cost i y
  meet : ∀ i j, i≠j → encode i=encode j →
    let x := 2*(1-cos (distGrid D i j))
    Integrable (fun y => densityRoot i y*densityRoot j y) μ ∧
    (∫ y, densityRoot i y*densityRoot j y ∂μ)=exp (-m*x/8) ∧
    ∀ y, x/4≤(cost i y+cost j y)/2

theorem pilot_floor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {m D R : ℝ} (P : Experiment Ω μ N m D R)
    (hN : 0<N) (hD : 0<D) (hd : D≤1) (hm : 0≤m) (ht : m*D^2≤1+log N) :
    D^2/(48*(N:ℝ)^2) ≤ R := by
  apply old_cut hN hD hd hm ht P.encode
  intro i j hij he
  let x := 2*(1-cos (distGrid D i j))
  obtain ⟨hg,ha,hh⟩ := P.meet i j hij he
  have hx : 0≤x/4 := by
    unfold x; linarith only [cos_le_one (distGrid D i j)]
  have hb : ∀ y, 2*(x/4)≤P.cost i y+P.cost j y := by
    intro y;unfold x;linarith only [hh y]
  have h := integrated (P.hi i) (P.hi j) (P.unit i) (P.unit j) hg ha
      (P.hr i) (P.hr j) (fun _=>rfl) (fun _=>rfl) (P.hs i) (P.hs j) hb hx
  dsimp only
  linarith only [P.peak i,P.peak j,h]

theorem joint_floor {M m L R w A E : ℝ}
    (hL : 1≤L) (he : E=A+w^2*R)
    (hm' : min 1 ((1+log M)/(m+1))/(48*M^2)≤R) (hl' : 1/(8*L^2)≤R) :
    A+w^2/48*max (1/L^2) (min 1 ((1+log M)/(m+1))/M^2)≤E := by
  have hl : 0<L := by linarith
  have hs : 1/L^2 ≤ 48*R := by
    field_simp at hl' ⊢
    linarith
  have ht : min 1 ((1+log M)/(m+1))/M^2≤48*R := by
    rw [mul_comm, ←div_le_iff₀ (by norm_num : (0:ℝ)<48)]
    ring_nf at hm' ⊢
    exact hm'
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (max_le hs ht) (sq_nonneg w)]


/- A single fixed input line: the sign of the orthogonal direction can be
   different at each angle selected for the packing, not silently fixed. -/
theorem layer_witness {N : ℕ} (hN : N<4) (f : Bool × Bool → Fin N)
    (h : ∀ i j, f i=f j → i.1=j.1) :
    ∃ t, f (t,false)=f (t,true) := by
  obtain ⟨⟨u,v⟩,⟨w,z⟩,hne,he⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simpa)
  have hu : u=w := h _ _ he
  subst w
  use u
  cases v <;> cases z <;> simp_all

theorem reversed_angle {d : ℝ} (hd : |d|≤1) :
    2*(1-cos d) ≤ 2*(1+cos d) := by
  have hu : d^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
  linarith only [hu,(cosine_scale hd).2]

theorem opposite_layers {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : V} (hu : ‖u‖=1) (p s : ℝ) (k : V) (d b : ℝ) :
    1+s^2 ≤ ((regret s p k (d-b) u + regret s p k (d-b) (-u))/2+
      (regret (-s) p k (d+b) u + regret (-s) p k (d+b) (-u))/2)/2 := by
  rw [opposite hu,opposite hu]; linarith only [sq_nonneg p,sq_nonneg ‖k‖]

end PilotExchange
end
#print axioms PilotExchange.expand
#print axioms PilotExchange.marginal_sq
#print axioms PilotExchange.projected
#print axioms PilotExchange.cosine_scale
#print axioms PilotExchange.common_layer
#print axioms PilotExchange.unknown_layer
#print axioms PilotExchange.estimate
#print axioms PilotExchange.rem_pair
#print axioms PilotExchange.sign_gap
#print axioms PilotExchange.opposite
#print axioms PilotExchange.midpoint
#print axioms PilotExchange.log_shift
#print axioms PilotExchange.adaptive_affinity
#print axioms PilotExchange.overlap_point
#print axioms PilotExchange.integrated
#print axioms PilotExchange.chord_exp
#print axioms PilotExchange.uniform_cost
#print axioms PilotExchange.grid_sep
#print axioms PilotExchange.old_cut
#print axioms PilotExchange.choose_best
#print axioms PilotExchange.terminal_cut
#print axioms PilotExchange.nearest
#print axioms PilotExchange.alias_cost
#print axioms PilotExchange.quantized
#print axioms PilotExchange.recover_reflection
#print axioms PilotExchange.split_cost
#print axioms PilotExchange.alias_budget
#print axioms PilotExchange.coarse_constants
#print axioms PilotExchange.layer_collision
#print axioms PilotExchange.exact_tail
#print axioms PilotExchange.top_tail
#print axioms PilotExchange.far_pair
#print axioms PilotExchange.small_pair
#print axioms PilotExchange.pilot_floor
#print axioms PilotExchange.joint_floor
#print axioms PilotExchange.layer_witness
#print axioms PilotExchange.reversed_angle
#print axioms PilotExchange.opposite_layers

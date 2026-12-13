import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Convert

noncomputable section
namespace Owner
open Set MeasureTheory

/- Rational first instrument, then a non-product tilted analog second observation. -/
def first (w x : ℝ) := (1-w^2)/(2*(1-w*x)^2)
def primitive (w x : ℝ) := (x-w)/(1-w*x)/2

theorem first_den {w x : ℝ} (hw : |w|<1) (hx : x∈Icc (-1:ℝ) 1) : 0<1-w*x := by
  have h : |x|≤1 := abs_le.mpr hx
  have h' := mul_le_mul_of_nonneg_left h (abs_nonneg w)
  rw [← abs_mul,mul_one] at h'
  linarith only [h',le_abs_self (w*x),hw]

theorem first_pos {w x : ℝ} (hw : |w|<1) (hx : x∈Icc (-1:ℝ) 1) : 0<first w x := by
  have h := first_den hw hx
  have ht : 0<1-w^2 := by
    obtain ⟨ha,hb⟩ := abs_lt.mp hw
    linarith only [mul_pos (show 0<1-w by linarith) (show 0<1+w by linarith)]
  unfold first
  positivity

theorem first_deriv {w x : ℝ} (h : 0<1-w*x) : HasDerivAt (primitive w) (first w x) x := by
  have hd := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).const_mul w)
  have hn := (hasDerivAt_id' x).sub (hasDerivAt_const x w)
  convert (hn.div hd (show 1-w*x≠0 from h.ne')).div_const 2 using 1
  · rfl
  · unfold first
    simp only [Pi.sub_apply]
    field_simp
    ring

theorem first_mass {w a b : ℝ} (hw : |w|<1) (ha : -1≤a) (hab : a≤b) (hb : b≤1) :
    (∫ x in a..b, first w x) = primitive w b - primitive w a := by
  have hd (x : ℝ) (hx : x∈uIcc a b) : 0<1-w*x := by
    rw [uIcc_of_le hab] at hx
    exact first_den hw ⟨ha.trans hx.1,hx.2.trans hb⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => first_deriv (hd x hx))
  have hc : ContinuousOn (first w) (uIcc a b) := by
    apply ContinuousOn.div continuousOn_const
      (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2))
    intro x hx
    exact mul_ne_zero (show (2:ℝ)≠0 by norm_num) (pow_ne_zero 2 (hd x hx).ne')
  exact hc.intervalIntegrable

theorem first_sign {w : ℝ} (hw : |w|<1) :
    (∫ x in (0:ℝ)..1, first w x)=(1+w)/2 ∧ (∫ x in (-1:ℝ)..0, first w x)=(1-w)/2 := by
  rw [first_mass hw (by norm_num : (-1:ℝ)≤0) (by norm_num : (0:ℝ)≤1) le_rfl,
      first_mass hw le_rfl (by norm_num : (-1:ℝ)≤0) (by norm_num)]
  obtain ⟨ha,hb⟩ := abs_lt.mp hw
  have hp : 0<1-w := by linarith
  have hq : 0<1+w := by linarith
  unfold primitive
  simp only [mul_zero,mul_one,mul_neg_one,sub_zero,sub_neg_eq_add,div_one]
  constructor <;> field_simp <;> ring

def G (x : ℝ) := (630*x^1-840*x^3+756*x^5-360*x^7+70*x^9)/193
def F (x : ℝ) := (315*x^2-210*x^4+126*x^6-45*x^8+7*x^10)/193
def law (s x : ℝ) := (1+s*G x)/2

theorem dG (x : ℝ) : HasDerivAt G (630*(1-x^2)^4/193) x := by
  convert ((((((hasDerivAt_pow 1 x).const_mul (630:ℝ)).sub ((hasDerivAt_pow 3 x).const_mul (840:ℝ))).add ((hasDerivAt_pow 5 x).const_mul (756:ℝ))).sub ((hasDerivAt_pow 7 x).const_mul (360:ℝ))).add ((hasDerivAt_pow 9 x).const_mul (70:ℝ))).div_const 193 using 1
  · rfl
  · norm_num [G]; ring

theorem dF (x : ℝ) : HasDerivAt F (G x) x := by
  convert ((((((hasDerivAt_pow 2 x).const_mul (315:ℝ)).sub ((hasDerivAt_pow 4 x).const_mul (210:ℝ))).add ((hasDerivAt_pow 6 x).const_mul (126:ℝ))).sub ((hasDerivAt_pow 8 x).const_mul (45:ℝ))).add ((hasDerivAt_pow 10 x).const_mul (7:ℝ))).div_const 193 using 1
  · rfl
  · norm_num [G]; ring

theorem G_cont : Continuous G := continuous_iff_continuousAt.mpr fun x => (dG x).continuousAt
theorem F_cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (dF x).continuousAt

theorem G_strict : StrictMonoOn G (Icc (-1:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) G_cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have h : 0<1-x^2 := by
    linarith only [mul_pos (show 0<1-x by linarith [hx.2]) (show 0<1+x by linarith [hx.1])]
  rw [(dG x).deriv]
  positivity

theorem G_bound {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : |G x| ≤ 256/193 := by
  have hl := G_strict.monotoneOn (show (-1:ℝ)∈Icc (-1:ℝ) 1 from ⟨le_rfl,by norm_num⟩) hx hx.1
  have hr := G_strict.monotoneOn hx (show (1:ℝ)∈Icc (-1:ℝ) 1 from ⟨by norm_num,le_rfl⟩) hx.2
  rw [show G (-1)= -(256/193) by norm_num [G]] at hl
  rw [show G 1=256/193 by norm_num [G]] at hr
  exact abs_le.mpr ⟨hl,hr⟩

theorem law_floor {s x : ℝ} (hs : |s| ≤ 3/4) (hx : x∈Icc (-1:ℝ) 1) :
    1/386 ≤ law s x := by
  have h := mul_le_mul hs (G_bound hx) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  unfold law
  linarith only [(abs_le.mp h).1]

theorem law_flip (s x : ℝ) : law s (-x) = law (-s) x := by unfold law G; ring

theorem G_integral (a b : ℝ) : (∫ x in a..b, G x) = F b-F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dF x) (G_cont.intervalIntegrable _ _)

theorem law_integral (s a b : ℝ) :
    (∫ x in a..b, law s x)=((b-a)+s*(F b-F a))/2 := by
  have hd (x : ℝ) : HasDerivAt (fun u => (u+s*F u)/2) (law s x) x :=
    ((hasDerivAt_id' x).add ((dF x).const_mul s)).div_const 2
  have hc : Continuous (law s) := (continuous_const.add (continuous_const.mul G_cont)).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable a b)]
  ring

theorem law_sign (s : ℝ) :
    (∫ x in (0:ℝ)..1, law s x)=(1+s)/2 ∧ (∫ x in (-1:ℝ)..0, law s x)=(1-s)/2 := by
  rw [law_integral,law_integral]; norm_num [F]; ring

section Balance
variable {a b x p : ℝ}

theorem chord (ha : 0≤a) (hb : b≤1) (hl : a<x) (hr : x<b) :
    (F x-F a)*(b-a) < (x-a)*(F b-F a) := by
  obtain ⟨l,h₁,e₁⟩ := exists_hasDerivAt_eq_slope F G hl F_cont.continuousOn (fun t _ => dF t)
  obtain ⟨r,h₂,e₂⟩ := exists_hasDerivAt_eq_slope F G hr F_cont.continuousOn (fun t _ => dF t)
  have h : G l < G r := by
    apply G_strict _ _ (h₁.2.trans h₂.1)
    · exact ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
    · exact ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
  rw [e₁,e₂] at h
  linarith only [(div_lt_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr hr)).mp h]

theorem one_cut_low (ha : 0≤a) (hb : b≤1) (hab : a<b) (hp : 0<p) (hq : p<1) :
    F (a+p*(b-a))-F a < p*(F b-F a) := by
  have h := sub_pos.mpr hab
  have hl : a<a+p*(b-a) := lt_add_of_pos_right _ (mul_pos hp h)
  have hr : a+p*(b-a)<b := by linarith only [mul_lt_mul_of_pos_right hq h]
  apply lt_of_mul_lt_mul_right _ h.le
  linarith only [chord ha hb hl hr]

theorem one_cut_high (ha : 0≤a) (hb : b≤1) (hab : a<b) (hp : 0<p) (hq : p<1) :
    p*(F b-F a) < F b-F (b-p*(b-a)) := by
  have h := one_cut_low ha hb hab (show 0<1-p by linarith) (show 1-p<1 by linarith)
  rw [show a+(1-p)*(b-a)=b-p*(b-a) by ring] at h
  linarith only [h]

/-- One sliding deterministic interval matches every tilt, in each bin. -/
theorem sliding_interval (ha : 0≤a) (hb : b≤1) (hab : a<b) (hp : 0<p) (hq : p<1) :
    ∃ u, a<u ∧ u+p*(b-a)<b ∧
      ∀ s, (∫ t in u..u+p*(b-a), law s t) = p * (∫ t in a..b, law s t) := by
  let f := fun t => F (t+p*(b-a))-F t
  have hc : Continuous f := (F_cont.comp (continuous_id.add continuous_const)).sub F_cont
  have hl : f a < p*(F b-F a) := one_cut_low ha hb hab hp hq
  have hr : p*(F b-F a) < f (b-p*(b-a)) := by
    unfold f
    rw [sub_add_cancel]
    exact one_cut_high ha hb hab hp hq
  have hh : a≤b-p*(b-a) := by linarith only [mul_lt_mul_of_pos_right hq (sub_pos.mpr hab)]
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc hh hc.continuousOn ⟨hl.le,hr.le⟩
  have h₁ : a<u := hu.1.lt_of_ne (fun e => (hl.trans_eq eq.symm).ne (congrArg f e))
  have h₂ : u<b-p*(b-a) := hu.2.lt_of_ne (by intro e; rw [←e,eq] at hr; exact lt_irrefl _ hr)
  refine ⟨u,h₁,by linarith only [h₂],?_⟩
  intro s
  unfold f at eq
  rw [law_integral,law_integral,eq]
  ring

theorem two_cuts (hp : 0<p) (hq : p<1) :
    ∃ u, 0<u ∧ u+p<1 ∧ ∀ s, (∫ t in u..u+p, law s t)=p*((1+s)/2) := by
  obtain ⟨u,ha,hb,h⟩ := sliding_interval (a:=0) (b:=1) le_rfl le_rfl (by norm_num) hp hq
  simp only [sub_zero,mul_one] at hb h
  exact ⟨u,ha,hb,fun s => (h s).trans (congrArg (p*·) (law_sign s).1)⟩

end Balance

section Moments
def tiltM (M : ℕ → ℝ) (k : ℕ) :=
  (630*M (k+1)-840*M (k+3)+756*M (k+5)-360*M (k+7)+70*M (k+9))/193

theorem tilt_identity (k : ℕ) (x : ℝ) :
    tiltM (fun i => x^i) k = x^k * G x := by
  unfold tiltM G
  simp only [pow_add]
  ring

def test (k : ℕ) (x : ℝ) := 1/2+x^k/4

theorem test_range (k : ℕ) {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    1/4 ≤ test k x ∧ test k x ≤ 3/4 := by
  have h : |x|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)
  rw [← abs_pow] at h
  unfold test
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

/-- Positive magnitude variable, q is the sign. M denotes signed moment discrepancies.
    First term is half the old joint sign/name error. -/
def plusError (M : ℕ → ℝ) (s q : ℝ) (k : ℕ) :=
  (M 0+s*q*tiltM M 0)/4 + q^k*(M k+s*q*tiltM M k)/8

theorem test_atom (s q t : ℝ) (k : ℕ) :
    plusError (fun i => t^i) s q k=(1+s*q*G t)/2 * test k (q*t) := by
  unfold plusError test
  rw [tilt_identity,tilt_identity,mul_pow]
  ring

theorem recover_tilt {M : ℕ → ℝ} {s q : ℝ} {k : ℕ} (hq : q≠0)
    (hm : M 0+s*q*tiltM M 0=0) (hw : plusError M s q k=0) :
    M k + s*q*tiltM M k=0 := by
  unfold plusError at hw
  rw [hm] at hw
  exact (mul_eq_zero.mp (by linarith only [hw] :
     q^k * (M k+s*q*tiltM M k)=0)).resolve_left (pow_ne_zero _ hq)

theorem two_tilts {s r q z y : ℝ} (hs : s≠r) (hq : q≠0)
    (hp : z+s*q*y=0) (hn : z+r*q*y=0) : z=0 ∧ y=0 := by
  have h : ((s-r)*q)*y=0 := by linarith
  have hy := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr hs) hq)
  rw [hy] at hp
  exact ⟨by linarith,hy⟩

theorem moment_span {M : ℕ → ℝ} {N : ℕ} (hn : 8≤N)
    (h : ∀ k ≤ N, M k=0 ∧ tiltM M k=0) : ∀ i ≤ N+9, M i=0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h' : i≤N
    · exact (h i h').1
    let k := i-9
    have he : k+9=i := by unfold k;omega
    have hk := (h k (by omega)).2
    unfold tiltM at hk
    rw [he,ih (k+1) (by omega) (by omega),ih (k+3) (by omega) (by omega),
      ih (k+5) (by omega) (by omega),ih (k+7) (by omega) (by omega)] at hk
    linarith only [hk]

theorem audit_force {M : ℕ → ℝ} {N : ℕ} {s r q : ℝ}
    (hn : 8≤N) (hs : s≠r) (hq : q≠0) (hp : M 0+s*q*tiltM M 0=0)
    (hm : M 0+r*q*tiltM M 0=0)
    (hw : ∀ k, 1≤k → k≤N → plusError M s q k=0 ∧ plusError M r q k=0) :
    ∀ i≤N+9, M i=0 := by
  apply moment_span hn
  intro k hk
  by_cases hz : k=0
  · subst k
    exact two_tilts hs hq hp hm
  obtain ⟨a,b⟩ := hw k (by omega) hk
  exact two_tilts hs hq (recover_tilt hq hp a) (recover_tilt hq hm b)

theorem audit_pass {M : ℕ → ℝ} {N : ℕ} (h : ∀ i≤N+9, M i=0) (s q : ℝ) :
    M 0+s*q*tiltM M 0=0 ∧ ∀ k≤N, plusError M s q k=0 := by
  have ht (k : ℕ) (hk : k≤N) : M k+s*q*tiltM M k=0 := by
    unfold tiltM
    rw [h k (by omega),h (k+1) (by omega),h (k+3) (by omega),h (k+5) (by omega),
      h (k+7) (by omega),h (k+9) (by omega)]
    ring
  refine ⟨ht 0 (by omega),?_⟩
  intro k hk
  unfold plusError
  rw [ht 0 (by omega),ht k hk]
  ring

theorem next_test {M : ℕ → ℝ} {N : ℕ} (h : ∀ i≤N+9, M i=0) :
    plusError M (3/4) 1 (N+1)=105/3088*M (N+10) := by
  unfold plusError
  rw [(audit_pass h _ _).1]
  unfold tiltM
  rw [h (N+1) (by omega),h (N+1+1) (by omega),h (N+1+3) (by omega),
     h (N+1+5) (by omega),h (N+1+7) (by omega),one_pow]
  ring

end Moments

section Switches
def mom (f : ℝ → ℝ) (k : ℕ) := ∫ x in (0:ℝ)..1, x^k*f x
def timesLinear (r : ℝ) (f : ℝ → ℝ) (x : ℝ) := (x-r)*f x
def cutProduct : List ℝ → (ℝ → ℝ) → (ℝ → ℝ)
  | [],f => f
  | r :: rs,f => cutProduct rs (timesLinear r f)

def good (f : ℝ → ℝ) := ∀ i : ℕ, IntervalIntegrable (fun t => t^i*f t) volume 0 1

theorem expand (r : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    (fun t : ℝ => t^k * timesLinear r f t) =
    (fun t => t^(k+1)*f t-r*(t^k*f t)) := by
  funext t; unfold timesLinear;ring

theorem next_good {f : ℝ → ℝ} (hf : good f) (r : ℝ) : good (timesLinear r f) := by
  intro i
  rw [expand]
  exact (hf (i+1)).sub ((hf i).const_mul r)

theorem next_mom {f : ℝ → ℝ} (hf : good f) (r : ℝ) (k : ℕ) :
    mom (timesLinear r f) k=mom f (k+1)-r*mom f k := by
  unfold mom
  rw [expand,intervalIntegral.integral_sub (hf (k+1)) ((hf k).const_mul r),
      intervalIntegral.integral_const_mul]

theorem no_cuts {f : ℝ → ℝ} {rs : List ℝ} (hf : good f)
    (he : ∀ i≤rs.length, mom f i=0) : (∫ x in (0:ℝ)..1, cutProduct rs f x)=0 := by
  induction rs generalizing f with
  | nil =>
    have h := he 0 (by simp)
    simpa [mom,cutProduct] using h
  | cons r rs ih =>
    apply ih (next_good hf r)
    intro k hk
    rw [next_mom hf,he (k+1) (by simp;omega),he k (by simp;omega)]
    ring

theorem exact_switch_bound {f : ℝ → ℝ} {rs : List ℝ} {N : ℕ} {s r q : ℝ}
    (hf : good f) (hsg : (∫ t in (0:ℝ)..1, cutProduct rs f t)≠0)
    (hn : 8≤N) (hs : s≠r) (hq : q≠0) (hp : mom f 0+s*q*tiltM (mom f) 0=0)
    (hm : mom f 0+r*q*tiltM (mom f) 0=0)
    (hw : ∀ k, 1≤k → k≤N → plusError (mom f) s q k=0 ∧ plusError (mom f) r q k=0) :
    N+10≤rs.length := by
  by_contra! hh
  apply hsg
  exact no_cuts hf (fun i hi => audit_force hn hs hq hp hm hw i (by omega))

end Switches

section Positivity

def roots : List ℝ → ℝ → ℝ
  | [],_ => 1
  | r::rs,t => (t-r)*roots rs t

theorem rootsC (rs : List ℝ) : Continuous (roots rs) := by
  induction rs with
  | nil => exact continuous_const
  | cons r rs ih => exact (continuous_id.sub continuous_const).mul ih

theorem at_zero {rs : List ℝ} (hr : ∀ r∈rs,0<r) : roots rs 0≠0 := by
  induction rs with
  | nil => exact one_ne_zero
  | cons r rs ih =>
    have h₁ : 0<r := hr _ (by simp)
    exact mul_ne_zero (sub_ne_zero.mpr h₁.ne) (ih (fun y hy => hr y (by simp [hy])))

theorem product_decomp (rs : List ℝ) (f : ℝ → ℝ) (t : ℝ) :
    cutProduct rs f t=roots rs t*f t := by
  induction rs generalizing f with
  | nil => simp [roots,cutProduct]
  | cons r rs ih =>
    rw [cutProduct,ih,roots]
    unfold timesLinear
    ring

theorem product_good {f : ℝ → ℝ} (hf : good f) (rs : List ℝ) : good (cutProduct rs f) := by
  induction rs generalizing f with
  | nil => exact hf
  | cons r rs ih => exact ih (next_good hf r)

theorem switched_strict {rs : List ℝ} {f : ℝ → ℝ} {p : ℝ} (hf : good f)
    (hp : 0<p) (hq : p<1) (hr : ∀ r∈rs,0<r)
    (hstep : ∀ t∈Icc (0:ℝ) 1, f t= -p ∨ f t=1-p)
    (hs : ∀ t∈Icc (0:ℝ) 1, 0≤roots rs t*f t) :
    0 < ∫ t in (0:ℝ)..1, cutProduct rs f t := by
  let g := fun t => |roots rs t| * min p (1-p)
  have hc : Continuous g := (rootsC rs).abs.mul continuous_const
  have hmin : 0<min p (1-p) := lt_min hp (by linarith)
  have h₀ : 0 < g 0 := mul_pos (abs_pos.mpr (at_zero hr)) hmin
  have hg : 0 < ∫ t in (0:ℝ)..1, g t :=
    intervalIntegral.integral_pos zero_lt_one hc.continuousOn
      (fun t _ => mul_nonneg (abs_nonneg _) hmin.le) ⟨0,⟨le_rfl,zero_le_one⟩,h₀⟩
  have hi : IntervalIntegrable (cutProduct rs f) volume 0 1 := by
    simpa using product_good hf rs 0
  apply lt_of_lt_of_le hg (intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1) hi _)
  intro t ht
  rw [product_decomp,← abs_of_nonneg (hs t ht),abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases hstep t ht with h|h
  · rw [h,abs_neg,abs_of_pos hp]
    exact min_le_left _ _
  · rw [h,abs_of_pos (show 0<1-p by linarith)]
    exact min_le_right _ _

theorem binary_switch_bound {f : ℝ → ℝ} {rs : List ℝ} {N : ℕ} {s r q p : ℝ}
    (hf : good f) (hp : 0<p) (hq : p<1) (hr : ∀ a∈rs,0<a)
    (hstep : ∀ t∈Icc (0:ℝ) 1, f t= -p ∨ f t=1-p)
    (hsg : ∀ t∈Icc (0:ℝ) 1, 0≤roots rs t*f t)
    (hn : 8≤N) (hs : s≠r) (hy : q≠0) (ha : mom f 0+s*q*tiltM (mom f) 0=0)
    (hm : mom f 0+r*q*tiltM (mom f) 0=0)
    (hw : ∀ k, 1≤k → k≤N → plusError (mom f) s q k=0 ∧ plusError (mom f) r q k=0) :
    N+10≤rs.length :=
  exact_switch_bound hf (switched_strict hf hp hq hr hstep hsg).ne' hn hs hy ha hm hw

theorem failed_plus {f : ℝ → ℝ} {rs : List ℝ} {N : ℕ} {p : ℝ}
    (hf : good f) (hp : 0<p) (hq : p<1) (hr : ∀ a∈rs,0<a)
    (hstep : ∀ t∈Icc (0:ℝ) 1, f t= -p ∨ f t=1-p)
    (hsg : ∀ t∈Icc (0:ℝ) 1, 0≤roots rs t*f t)
    (hsize : rs.length=N+10) (hlow : ∀ i≤N+9, mom f i=0) :
    plusError (mom f) (3/4) 1 (N+1)≠0 := by
  rw [next_test hlow]
  apply mul_ne_zero (by norm_num)
  intro h
  apply (switched_strict hf hp hq hr hstep hsg).ne'
  apply no_cuts hf
  intro i hi
  by_cases eq : i=N+10
  · exact eq.symm ▸ h
  exact hlow i (by omega)

end Positivity

section Payoff

def atom (z x c a t v : ℝ) := (1+z*t/2)/2 * law (v*(1/2+c*a*t/4)) x

theorem conditional_density (z x c a : ℝ) :
    (atom z x c a 1 1 + atom z x c a 1 (-1) +
       atom z x c a (-1) 1 + atom z x c a (-1) (-1))/4=1/4 := by
  unfold atom law
  ring

theorem post_T (z x c a : ℝ) :
    atom z x c a 1 1 + atom z x c a 1 (-1) -
       atom z x c a (-1) 1 - atom z x c a (-1) (-1)=z/2 := by
  unfold atom law
  ring

theorem post_V (z x c a : ℝ) :
    atom z x c a 1 1 - atom z x c a 1 (-1) +
       atom z x c a (-1) 1 - atom z x c a (-1) (-1)=(1/2+c*a*z/8)*G x := by
  unfold atom law
  ring

theorem score (hz caz r f : ℝ) :
    6-20*((1-hz/2*r)/10+4*(1-(1/2+caz/8)*f)/10)=hz*r+caz-(4+caz)*(1-f) := by
  ring

theorem boundV {x y : ℝ} (hy : |y|≤1) : G x*y≤|G x| := by
  have h := mul_le_mul_of_nonneg_left hy (abs_nonneg (G x))
  rw [← abs_mul,mul_one] at h
  exact (le_abs_self _).trans h

theorem folded_marginal (s t : ℝ) : law s t + law s (-t)=1 := by
  rw [law_flip]
  unfold law;ring

theorem clip (s t : ℝ) :
    ((1+s)/2)*((1+t)/2) + ((1-s)/2)*((1-t)/2)=(1+s*t)/2 := by ring

theorem reverse_dual {ρ δ a b z p q : ℝ} (hρ : |ρ|≤1)
    (ha : a≤p+δ) (hb : q-δ≤b)
    (hk : (1-ρ)*p≤(1+ρ)*q) (hw : (1-ρ)*a-(1+ρ)*b=ρ*z) :
    ρ*z/2≤δ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hρ
  linarith only [hw,hk,mul_le_mul_of_nonneg_left ha (show 0≤1-ρ by linarith),
                       mul_le_mul_of_nonneg_left hb (show 0≤1+ρ by linarith)]

theorem signed_event (ρ z l : ℝ) :
    (1-ρ)*((l+ρ*z)/2)-(1+ρ)*((l-ρ*z)/2) = ρ*(z-l) := by ring

theorem kernel_order {ρ u : ℝ} (hρ : 0≤ρ) (hu : 0≤u) (v : ℝ) :
    (1-ρ)*((1+ρ)/2*v+(1-ρ)/2*u) ≤ (1+ρ)*((1-ρ)/2*v+(1+ρ)/2*u) := by
  linarith only [mul_nonneg hρ hu]

theorem witness_tail : 0<3/8*(F 1-F (1/2)-1/2) ∧ 1<G (1/2) := by
  norm_num [F,G]

theorem strict_exchange :
    2*(5:ℝ)/7-1=3/7 ∧ (6-(5:ℝ)/4)/20=19/80 ∧
    (6-(9:ℝ)/7)/20=33/140 ∧ 19/80-(33:ℝ)/140=1/560 := by
  norm_num

end Payoff

section TV
open Finset

/-- Within a sign/bin, A and its complement have masses p*w and (1-p)*w.
    a,b are their masses intersected with the positive test outcome. -/
theorem covariance {a b p w lo hi : ℝ} (hp : 0≤p) (hq : p≤1)
    (ha : lo*(p*w) ≤ a) (ha' : a≤hi*(p*w))
    (hb : lo*((1-p)*w) ≤ b) (hb' : b≤hi*((1-p)*w)) :
    |a-p*(a+b)| ≤ p*(1-p)*w*(hi-lo) := by
  have he := sub_nonneg.mpr hq
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha he,mul_le_mul_of_nonneg_left hb' hp]
  · linarith only [mul_le_mul_of_nonneg_left ha' he,mul_le_mul_of_nonneg_left hb hp]

theorem bin_tv {p q w z d e h : ℝ} (hw : 0≤w) (hz : 0≤z) (hh : 0≤h)
    (ha : |d|≤p*(1-p)*w*h) (hb : |e|≤q*(1-q)*z*h) :
    2*(|d|+|e|) ≤ (w+z)*h/2 := by
  have hp : p*(1-p)≤1/4 := by linarith only [sq_nonneg (p-1/2)]
  have hq : q*(1-q)≤1/4 := by linarith only [sq_nonneg (q-1/2)]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hw) hh,
     mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hz) hh]

theorem tv_four_atoms (d : ℝ) :
    (|d| + |-d| + |-d| + |d|)/2=2*|d| := by
  rw [abs_neg];ring

def osc (m k i : ℕ) := ((((i:ℝ)+1)/(m:ℝ))^k-((i:ℝ)/(m:ℝ))^k)/4

theorem oscillations {k m : ℕ} (hm : 0<m) (hk : 0<k) :
    ∑ i ∈ range m, osc m k i=1/4 := by
  let f (i : ℕ) := ((i:ℝ)/(m:ℝ))^k/4
  have hi (i : ℕ) : osc m k i=f (i+1)-f i := by
    unfold osc f
    rw [Nat.cast_add,Nat.cast_one];ring
  simp_rw [hi]
  rw [sum_range_sub]
  have hn : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  simp [f,div_self hn,zero_pow hk.ne']

theorem all_tv {k m : ℕ} (hm : 0<m) (hk : 0<k) (d e : ℕ → ℝ)
    (h : ∀ i ∈ range m, 2*(|d i| + |e i|) ≤ (1/(m:ℝ))*osc m k i/2) :
    2*(|(∑ i ∈ range m, d i)| + |(∑ i ∈ range m, e i)|) ≤ 1/(8*(m:ℝ)) := by
  have h' := sum_le_sum h
  calc
    _ ≤ ∑ i ∈ range m, 2*(|d i| + |e i|) := by
      rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)) (by norm_num)
    _ ≤ _ := h'
    _ = _ := by
      rw [← sum_div,← mul_sum,oscillations hm hk]
      ring

end TV

section Rate

/-- At the optimum the level fixes the sum of the two true mixing fractions.
    No exact stochastic simulation premise appears here. -/
theorem pinned_mixture {a b p q δ : ℝ} (ha : a≤1) (hb : b≤1) (he : a+b=10/7)
    (hd : δ≤1/56) (hp : |a-p|≤2*δ) (hq : |b-q|≤2*δ) :
    (1/4≤p ∧ p≤3/4) ∨ (1/4≤q ∧ q≤3/4) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hp
  obtain ⟨hx,hy⟩ := abs_le.mp hq
  rcases le_total a b with h|h
  · left;constructor <;> linarith
  · right;constructor <;> linarith

theorem signed_difference {M : ℕ → ℝ} (s q : ℝ) (k : ℕ) :
    plusError M s q k - ((M 0+s*q*tiltM M 0)/2 - plusError M s q k)
      =q^k*(M k+s*q*tiltM M k)/4 := by unfold plusError;ring

theorem unweighted_moment {u v q δ : ℝ} (hq : |q|=1)
    (hp : |q*(u+v)/4|≤2*δ) (hn : |q*(u-v)/4|≤2*δ) :
    |u|≤8*δ := by
  rw [abs_div,abs_mul,hq,abs_of_pos (by norm_num : (0:ℝ)<4),one_mul] at hp hn
  obtain ⟨hl,hr⟩ := abs_le.mp ((div_le_iff₀ (by norm_num : (0:ℝ)<4)).mp hp)
  obtain ⟨hx,hy⟩ := abs_le.mp ((div_le_iff₀ (by norm_num : (0:ℝ)<4)).mp hn)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem shell_scale : ((15:ℝ)/16)^64 < 1/16 ∧ (15:ℝ)/256 < (3/16)/3 := by norm_num

theorem shell_weight {x : ℝ} (hx : x∈Icc (1/4:ℝ) (3/4)) :
    3/16≤x*(1-x) := by linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]

theorem tail_weight {x : ℝ} (hx : x≤1/16 ∨ 15/16≤x) :
    x*(1-x)≤15/256 := by
  rcases hx with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤15/16-x by linarith)]
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤x-1/16 by linarith)]

/-- Lower bound after substituting v=2^s into the local shell and polynomial estimates. -/
theorem rate_lower {δ w v : ℝ} (hv : 1≤v)
    (hcore : 1/v^16 ≤ w) (hdual : w ≤ v^6/4*(v^5*(8*δ))) :
    1/(2*v^27) ≤ δ := by
  have h : 0<v := by linarith
  have hh := (div_le_iff₀ (show 0<v^16 by positivity)).mp (hcore.trans hdual)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hh]

theorem rate_upper {n : ℕ} :
    (((1:ℝ)/3)^n+(1/2)^n)/2 ≤ (1/2)^n := by
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1:ℝ)/3≤1/2) n]

theorem switches_count (n : ℕ) : n*(n+9)+n+2=n*(n+10)+2 := by ring

end Rate
end Owner
end
#print axioms Owner.first_den
#print axioms Owner.first_pos
#print axioms Owner.first_deriv
#print axioms Owner.first_mass
#print axioms Owner.first_sign
#print axioms Owner.dG
#print axioms Owner.dF
#print axioms Owner.G_cont
#print axioms Owner.F_cont
#print axioms Owner.G_strict
#print axioms Owner.G_bound
#print axioms Owner.law_floor
#print axioms Owner.law_flip
#print axioms Owner.G_integral
#print axioms Owner.law_integral
#print axioms Owner.law_sign
#print axioms Owner.chord
#print axioms Owner.one_cut_low
#print axioms Owner.one_cut_high
#print axioms Owner.sliding_interval
#print axioms Owner.two_cuts
#print axioms Owner.tilt_identity
#print axioms Owner.test_range
#print axioms Owner.test_atom
#print axioms Owner.recover_tilt
#print axioms Owner.two_tilts
#print axioms Owner.moment_span
#print axioms Owner.audit_force
#print axioms Owner.audit_pass
#print axioms Owner.next_test
#print axioms Owner.expand
#print axioms Owner.next_good
#print axioms Owner.next_mom
#print axioms Owner.no_cuts
#print axioms Owner.exact_switch_bound
#print axioms Owner.rootsC
#print axioms Owner.at_zero
#print axioms Owner.product_decomp
#print axioms Owner.product_good
#print axioms Owner.switched_strict
#print axioms Owner.binary_switch_bound
#print axioms Owner.failed_plus
#print axioms Owner.conditional_density
#print axioms Owner.post_T
#print axioms Owner.post_V
#print axioms Owner.score
#print axioms Owner.boundV
#print axioms Owner.folded_marginal
#print axioms Owner.clip
#print axioms Owner.reverse_dual
#print axioms Owner.signed_event
#print axioms Owner.kernel_order
#print axioms Owner.witness_tail
#print axioms Owner.strict_exchange
#print axioms Owner.covariance
#print axioms Owner.bin_tv
#print axioms Owner.tv_four_atoms
#print axioms Owner.oscillations
#print axioms Owner.all_tv
#print axioms Owner.pinned_mixture
#print axioms Owner.signed_difference
#print axioms Owner.unweighted_moment
#print axioms Owner.shell_scale
#print axioms Owner.shell_weight
#print axioms Owner.tail_weight
#print axioms Owner.rate_lower
#print axioms Owner.rate_upper
#print axioms Owner.switches_count

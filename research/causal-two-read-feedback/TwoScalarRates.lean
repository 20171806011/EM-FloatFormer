import TwoScalarQuantization

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RateSmooth

variable {f p g u : ℝ → ℝ} {x y a b R : ℝ}

def speedQ (x : ℝ) := (2+x)/10

def signalRate (x : ℝ) := 8*speedQ x/(3*(1-speedQ x^2))

def slopeRate (x : ℝ) := 8*(1+speedQ x^2)/(30*(1-speedQ x^2)^2)

theorem speed_sq (hx : unitPt x) : 1/25≤speedQ x^2 ∧ speedQ x^2≤9/100 := by
  have he := rate_param ⟨x,hx⟩
  change 1/5≤speedQ x ∧ speedQ x≤3/10 at he
  constructor <;> nlinarith only [he]

theorem speed_nonzero (hx : unitPt x) : 0<1-speedQ x^2 := by
  linarith only [(speed_sq hx).2]

theorem rate_smooth : smoothScale signalRate slopeRate := by
  constructor
  · have hv : Continuous speedQ := by unfold speedQ;fun_prop
    exact (continuous_const.mul (continuous_const.add (hv.pow 2))).continuousOn.div
      (continuous_const.mul ((continuous_const.sub (hv.pow 2)).pow 2)).continuousOn
      (fun y hy => mul_ne_zero (show (30:ℝ)≠0 by norm_num)
        (pow_ne_zero _ (speed_nonzero hy).ne'))
  intro x hx
  constructor
  · exact div_pos (by positivity)
      (mul_pos (by norm_num) (pow_pos (speed_nonzero hx) _))
  have hq : HasDerivAt speedQ (1/10) x :=
    ((hasDerivAt_id' x).const_add 2).div_const 10
  have hd : HasDerivAt (fun v => 3*(1-speedQ v^2))
      (3*(-(2*speedQ x*(1/10)))) x := by
    simpa using ((hq.pow 2).const_sub 1).const_mul 3
  have hu := (hq.const_mul 8).div hd
    (mul_ne_zero (show (3:ℝ)≠0 by norm_num) (speed_nonzero hx).ne')
  change HasDerivAt signalRate _ x at hu
  convert hu using 1
  unfold slopeRate
  field_simp
  ring

theorem slope_nonconstant : ¬∀ x,unitPt x → slopeRate x=slopeRate 0 := by
  intro h
  have he := h 1 atOne
  norm_num [slopeRate,speedQ] at he

theorem rate_linear {J : Type} [Fintype J] (t : Facing J) :
    linearAxis (rateFog t) signalRate := by
  refine ⟨smooth_increasing rate_smooth,scale_cont rate_smooth,0,t,fun x => ?_⟩
  rw [rate_mean,zero_add]
  rfl

theorem span_rate : spanSize signalRate=265/819 := by norm_num [spanSize,signalRate,speedQ]

end RateSmooth

section SpeedLocal

variable {f p g u : ℝ → ℝ} {x y a b R : ℝ}

theorem speed_ratio_lower {u v : ℝ} (hu : 1/25≤u ∧ u≤1/16)
    (hv : v≤9/100) (hh : 19/1600≤v-u) :
    33/32*(1+u)*(1-v)^2≤(1+v)*(1-u)^2 := by
  let q : ℝ := 1011/1000
  have h₁ : q*(1+u)≤1+v := by unfold q;linarith only [hu.2,hh]
  have h₂ : q*(1-v)≤1-u := by unfold q;linarith only [hu.1,hv,hh]
  have h₃ : 0≤q*(1-v) := by unfold q;linarith only [hv]
  have h₄ := mul_le_mul h₁ (pow_le_pow_left₀ h₃ h₂ 2) (sq_nonneg _)
    (by linarith only [hu.1,hh])
  have h₅ := mul_le_mul_of_nonneg_right (show (33:ℝ)/32≤q^3 by norm_num [q])
    (mul_nonneg (show 0≤1+u by linarith only [hu.1]) (sq_nonneg (1-v)))
  rw [show q*(1+u)*(q*(1-v))^2=q^3*((1+u)*(1-v)^2) by ring] at h₄
  simpa only [mul_assoc] using h₅.trans h₄

theorem speed_ratio_upper {u v : ℝ} (hu : 1/25≤u)
    (hv : v≤9/100) (hu' : u≤1/16) :
    (1+v)*(1-u)^2≤5/4*(1+u)*(1-v)^2 := by
  let q : ℝ := 107/100
  have h₁ : 1+v≤q*(1+u) := by unfold q;linarith only [hu,hv]
  have h₂ : 1-u≤q*(1-v) := by unfold q;linarith only [hu,hv]
  have h₃ : 0≤1-u := by linarith only [hu']
  have h₄ := mul_le_mul h₁ (pow_le_pow_left₀ h₃ h₂ 2) (sq_nonneg _)
    (by unfold q;linarith only [hu])
  have h₅ := mul_le_mul_of_nonneg_right (show q^3≤(5:ℝ)/4 by norm_num [q])
    (mul_nonneg (show 0≤1+u by linarith only [hu]) (sq_nonneg (1-v)))
  rw [show q*(1+u)*(q*(1-v))^2=q^3*((1+u)*(1-v)^2) by ring] at h₄
  simpa only [mul_assoc] using h₄.trans h₅

theorem speed_sandwich (hx : x∈Set.Icc (1/4:ℝ) (1/2)) :
    2+2*(1/32)≤doubleSlope slopeRate x ∧ doubleSlope slopeRate x≤2+1-1/32 := by
  have hu : unitPt x := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hv : unitPt (2*x) := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hp := (rate_smooth.2 x hu).1
  have h₁ : speedQ x^2≤1/16 := by unfold speedQ;nlinarith only [hx.1,hx.2]
  have h₂ : 19/1600≤speedQ (2*x)^2-speedQ x^2 := by
    have hh := mul_le_mul
      (show (1:ℝ)/40≤speedQ (2*x)-speedQ x by unfold speedQ;linarith only [hx.1])
      (show (19:ℝ)/40≤speedQ (2*x)+speedQ x by unfold speedQ;linarith only [hx.1])
      (by norm_num) (by unfold speedQ;linarith only [hx.1])
    linarith only [hh]
  have hd := speed_nonzero hu
  have he := speed_nonzero hv
  have h₃ := speed_ratio_lower ⟨(speed_sq hu).1,h₁⟩ (speed_sq hv).2 h₂
  have h₄ := speed_ratio_upper (speed_sq hu).1 (speed_sq hv).2 h₁
  rw [doubleSlope,le_div_iff₀ hp,div_le_iff₀ hp]
  unfold slopeRate
  constructor
  · field_simp
    linarith only [h₃]
  apply le_trans (b:=5/2*slopeRate x)
  · unfold slopeRate
    field_simp
    linarith only [h₄]
  exact mul_le_mul_of_nonneg_right (by norm_num) hp.le

end SpeedLocal

section RatePenalty

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

theorem rate_uneven : distorted signalRate (1/4) (1/2) (1/32) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,fun x y hx he hy => Or.inr ?_⟩
  simpa only [show (2:ℝ)+1=3 by norm_num] using
    ratio_secants (c:=2) rate_smooth (by norm_num : (0:ℝ)<1/4) (le_refl _)
      (fun _ => speed_sandwich) hx he hy

theorem uniform_rate_penalty [Fintype M] (t : Facing J) (hb : Function.Surjective b)
    (ht : fogFits true (rateFog t ∘ axisAt b) M K L E) :
    halfWidthBill ((96574/296205)/(Fintype.card M+1/16))≤E := by
  have hu := width_stream_floor (rate_linear t) hb rate_uneven ht
  have he := risk_width_cost (floor_sample (sampled_necessary ht 0))
  rw [←he]
  apply width_mono (by positivity)
  rw [div_le_iff₀ (by positivity)]
  norm_num [span_rate,signalRate,speedQ,spanSize] at hu
  linarith only [hu]

theorem rate_one_percent [Fintype M] (t : Facing J) (hb : Function.Surjective b)
    (hm : 25≤Fintype.card M)
    (ht : fogFits true (rateFog t ∘ axisAt b) M K L E) :
    101/100*halfWidthBill ((265/819)/Fintype.card M)≤E := by
  have hh : (25:ℝ)≤Fintype.card M := by exact_mod_cast hm
  have hp : (0:ℝ)<Fintype.card M := by linarith only [hh]
  apply le_trans _ (uniform_rate_penalty t hb ht)
  have hc : (201:ℝ)/200*((265/819)/(Fintype.card M:ℝ))≤
      (96574/296205)/((Fintype.card M:ℝ)+1/16) := by
    field_simp
    linarith only [hh]
  apply le_trans _ (width_mono (X:=(201:ℝ)/200*((265/819)/(Fintype.card M:ℝ))) (by positivity) hc)
  unfold halfWidthBill
  linarith only [sq_nonneg ((265/819)/(Fintype.card M:ℝ))]

end RatePenalty

section MeshExact

variable {G : Finset ℝ} {f : ℝ → ℝ} {x y a b D R : ℝ} {n : ℕ}

theorem rank_credit {hg : CutsIn G} (hD : 0≤D) (hc : metricMesh f hg D)
    (hn : G.card+1≤n) (he : f 1-f 0=D*n) (hx : Listed G x) :
    f x-f 0=D*pointRank G x := by
  have h₁ := unspent_monotone hD hc (x:=0) (Or.inl rfl) hx (listed_unit hg hx).1
  have h₂ := unspent_monotone hD hc hx (y:=1) (Or.inr (Or.inl rfl)) (listed_unit hg hx).2
  have hh : (pointRank G 1:ℝ)≤n := by exact_mod_cast (point_rank_bound G 1).trans hn
  unfold unspent at h₁ h₂
  linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_left hh hD,
    mul_nonneg hD (Nat.cast_nonneg (α:=ℝ) (pointRank G 0))]

theorem first_price {hg : CutsIn G} (hd : routeDomain true G n)
    (hc : metricMesh f hg D) (hn : 2≤n) (hp : 0<D) (he : f 1-f 0=D*n) :
    ∃ x,0<x ∧ x≤1/2 ∧ f x-f 0=D ∧ ∃ j : ℕ,f (2*x)-f 0=D*j := by
  let j : Cell G := ⟨0,Finset.mem_insert_self _ _⟩
  let x := boundary hg j
  have hx := listed_right hg j
  have hx' : 0<x := (boundary_mem hg j).2
  have ha : f x-f 0=D := by
    apply le_antisymm (hc j)
    have hu := listed_index hg (x:=0) (Or.inl rfl) hx hx'
    have hi : (1:ℝ)≤pointRank G x := by exact_mod_cast (Nat.zero_le _).trans_lt hu
    rw [rank_credit hp.le hc hd.1 he hx]
    exact le_mul_of_one_le_right hp.le hi
  have hb : x<1 := by
    apply lt_of_le_of_ne (listed_unit hg hx).2
    intro eq
    change x=1 at eq
    rw [eq,he] at ha
    have hu : (2:ℝ)≤n := by exact_mod_cast hn
    linarith only [ha,hp,mul_le_mul_of_nonneg_left hu hp.le]
  have hu : x≤1/2 := by
    by_contra! hh
    have hv : x∈G := (hx.resolve_left hx'.ne').resolve_left hb.ne
    have hk : twice x=2*x-1 := by rw [twice,ite_eq_right (not_lt.mpr hh.le)]
    have ht := hd.2 rfl x hv
    rw [hk] at ht
    exact boundary_gap hg j _ (ht.resolve_left (by linarith only [hh]))
      (show 0<2*x-1 by linarith only [hh]) (show 2*x-1<x by linarith only [hb])
  exact ⟨x,hx',hu,ha,_,rank_credit hp.le hc hd.1 he (listed_twice (hd.2 rfl) hx hx' hu)⟩

end MeshExact

section SecantGap

variable {f p g u : ℝ → ℝ} {x y a b R : ℝ}

def signalSecant (x : ℝ) := (260+5*x)/(900*(1-speedQ x^2))

theorem signal_secant (hx : unitPt x) :
    signalRate x-signalRate 0=x*signalSecant x := by
  have hp := speed_nonzero hx
  have he : signalRate 0=5/9 := by norm_num [signalRate,speedQ]
  rw [he,signalRate,signalSecant]
  field_simp
  unfold speedQ
  ring

theorem secant_range (hx : unitPt x) :
    1/4<signalSecant x ∧ signalSecant x<3/8 := by
  have he := mul_pos (show (0:ℝ)<900 by norm_num) (speed_nonzero hx)
  rw [signalSecant,lt_div_iff₀ he,div_lt_iff₀ he]
  constructor <;> linarith only [hx.1,hx.2,speed_sq hx]

theorem secant_rises (hx : 0<x) (hu : x≤1/2) : signalSecant x<signalSecant (2*x) := by
  have hp := speed_nonzero (show unitPt x from ⟨hx.le,by linarith only [hu]⟩)
  have hv := speed_nonzero (show unitPt (2*x) from ⟨by positivity,by linarith only [hu]⟩)
  have h₁ : speedQ x^2≤speedQ (2*x)^2 := by
    apply pow_le_pow_left₀
    · unfold speedQ;positivity
    unfold speedQ
    linarith only [hx]
  unfold signalSecant
  apply lt_of_lt_of_le (b:=(260+5*(2*x))/(900*(1-speedQ x^2)))
  · exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith only [hx])
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [h₁])

theorem secant_gap (hx : 0<x) (hu : x≤1/2) :
    2*(signalRate x-signalRate 0)<signalRate (2*x)-signalRate 0 ∧
    signalRate (2*x)-signalRate 0<3*(signalRate x-signalRate 0) := by
  have h₁ : unitPt x := ⟨hx.le,by linarith only [hu]⟩
  have h₂ : unitPt (2*x) := ⟨by positivity,by linarith only [hu]⟩
  rw [signal_secant h₁,signal_secant h₂]
  have h₃ := secant_rises hx hu
  have h₄ : 2*signalSecant (2*x)<3*signalSecant x := by
    linarith only [(secant_range h₁).1,(secant_range h₂).2]
  constructor <;> linarith only [mul_lt_mul_of_pos_left h₃ hx,mul_lt_mul_of_pos_left h₄ hx]

end SecantGap

section RateSeparated

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

theorem no_equal_tiling [Fintype M] (t : Facing J) (hb : Function.Surjective b)
    (hm : 2≤Fintype.card M) :
    ¬fogFits true (rateFog t ∘ axisAt b) M K L (halfWidthBill ((265/819)/Fintype.card M)) := by
  intro h
  let D := (265:ℝ)/819/Fintype.card M
  have hv : 0<(Fintype.card M:ℝ) := by exact_mod_cast (by omega : 0<Fintype.card M)
  have hp : 0<D := by unfold D;positivity
  have he : signalRate 1-signalRate 0=D*Fintype.card M := by
    rw [show D*Fintype.card M=(265:ℝ)/819 from div_mul_cancel₀ _ hv.ne']
    exact span_rate
  obtain ⟨G,hg,hd,hc⟩ := line_required (rate_linear t) hb hp.le h
  obtain ⟨x,hx,hu,hd,j,hj⟩ := first_price (hg:=hg) hd hc hm hp he
  have ha := secant_gap hx hu
  rw [hd,hj,mul_comm (2:ℝ) D,mul_comm (3:ℝ) D] at ha
  have hl : 2<j := by exact_mod_cast (mul_lt_mul_iff_right₀ hp).mp ha.1
  have hr : j<3 := by exact_mod_cast (mul_lt_mul_iff_right₀ hp).mp ha.2
  omega

theorem rate_strict [Fintype M] (t : Facing J) (hb : Function.Surjective b)
    (hm : 2≤Fintype.card M) (h : fogFits true (rateFog t ∘ axisAt b) M K L E) :
    halfWidthBill ((265/819)/Fintype.card M)<E :=
  lt_of_not_ge fun he => no_equal_tiling t hb hm (raise_risk h he)

end RateSeparated

end Feedback

#print axioms Feedback.speed_sq
#print axioms Feedback.speed_nonzero
#print axioms Feedback.rate_smooth
#print axioms Feedback.slope_nonconstant
#print axioms Feedback.rate_linear
#print axioms Feedback.span_rate
#print axioms Feedback.speed_ratio_lower
#print axioms Feedback.speed_ratio_upper
#print axioms Feedback.speed_sandwich
#print axioms Feedback.rate_uneven
#print axioms Feedback.uniform_rate_penalty
#print axioms Feedback.rate_one_percent
#print axioms Feedback.rank_credit
#print axioms Feedback.first_price
#print axioms Feedback.signal_secant
#print axioms Feedback.secant_range
#print axioms Feedback.secant_rises
#print axioms Feedback.secant_gap
#print axioms Feedback.no_equal_tiling
#print axioms Feedback.rate_strict

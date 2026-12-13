import TwoTailCuts

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RatioPair

variable {σ t u w F : ℝ} {j : ℕ}

def dropFactor (j : ℕ) : ℝ := 4*j+1

theorem drop_pos (j : ℕ) : 0<dropFactor j := by unfold dropFactor;positivity

theorem ratio_diff (ht : 0<t) (hu : t<1) (hu' : u<1) :
    (1-pivotRatio u/pivotRatio t)*((1-u)*(1+t))=2*(t-u) := by
  have hh := sub_pos.mpr hu
  have he := sub_pos.mpr hu'
  unfold pivotRatio
  field_simp
  ring

theorem ratio_drop (hσ : 0<σ) (hs : σ≤1/2) (hw : 0<w) (hu : dropFactor j*w<σ) :
    pivotRatio (σ-dropFactor j*w)/pivotRatio σ≤1-dropFactor j*w := by
  let u := σ-dropFactor j*w
  have hp := mul_pos (drop_pos j) hw
  have hh : 0<u := sub_pos.mpr hu
  have he : u<1 := by unfold u;linarith only [hs,hp]
  have hv := ratio_diff hσ (by linarith only [hs]) he
  have hd : 0<(1-u)*(1+σ) := mul_pos (sub_pos.mpr he) (by positivity)
  have hf : (1-u)*(1+σ)≤2 := by nlinarith only [hs,hσ,hh]
  change pivotRatio u/pivotRatio σ≤_
  apply le_of_mul_le_mul_right _ hd
  have ha := mul_le_mul_of_nonneg_left hf hp.le
  have hb : σ-u=dropFactor j*w := by unfold u;ring
  linarith only [hv,ha,hb]

theorem ratio_rise (hσ : 0<σ) (hs : σ≤1/2) (hw : 0<w) (hu : σ+w<1) :
    1-4*w≤pivotRatio σ/pivotRatio (σ+w) := by
  have hv := ratio_diff (show 0<σ+w by positivity) hu (by linarith only [hs] : σ<1)
  have hd : 1/2≤(1-σ)*(1+(σ+w)) := by
    linarith only [hs,mul_nonneg (by linarith only [hs] : 0≤1-σ)
      (show 0≤σ+w by positivity)]
  apply le_of_mul_le_mul_right _ (by linarith only [hd] : 0<(1-σ)*(1+(σ+w)))
  linarith only [hv,mul_le_mul_of_nonneg_left hd hw.le]

theorem ratio_pair (hσ : 0<σ) (hs : σ≤1/2) (hw : 0<w) (hu : dropFactor j*w<σ)
    (hv : σ+w<1) :
    pivotRatio (σ-dropFactor j*w)*(pivotRatio (σ+w))^j<(pivotRatio σ)^(j+1) := by
  have hp := zero_lt_one.trans (opening_large hσ (by linarith only [hs]))
  have hq := zero_lt_one.trans (opening_large (by positivity : 0<σ+w) hv)
  have h₀ := ratio_drop hσ hs hw hu
  have h₁ := ratio_rise hσ hs hw hv
  let r := pivotRatio σ/pivotRatio (σ+w)
  have hr : 0<r := div_pos hp hq
  have hh : 1+(j:ℝ)*(r-1)≤r^j := by
    simpa using one_add_mul_le_pow (show -2≤r-1 by linarith only [hr]) j
  have ht : pivotRatio (σ-dropFactor j*w)/pivotRatio σ<r^j := by
    have he : 1-4*w≤r := h₁
    have hz := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) j)
    have hk : dropFactor j=4*j+1 := rfl
    rw [hk] at h₀ ⊢
    linarith only [hz,h₀,hh,hw]
  unfold r at ht
  rw [div_pow,div_lt_div_iff₀ hp (pow_pos hq _)] at ht
  rwa [pow_succ]

theorem safe_rise (hσ : 0<σ) (hs : σ≤1/2) (hF : (pivotRatio σ)^(j+1)≤F) :
    ∃ δ : ℝ,0<δ ∧ ∀ w : ℝ,0<w → w≤δ →
      dropFactor j*w<σ ∧ σ+w<3/5 ∧ (pivotRatio (σ+w))^j<F := by
  have he : σ<1 := by linarith only [hs]
  have hp := opening_large hσ he
  have ht := (pow_lt_pow_right₀ hp (Nat.lt_succ_self j)).trans_le hF
  have hc : ContinuousAt (fun u => pivotRatio u^j) σ := by
    unfold pivotRatio
    fun_prop (disch:=linarith only [hs])
  obtain ⟨ε,hε,hw⟩ := Metric.continuousAt_iff.mp hc _ (sub_pos.mpr ht)
  have hj := drop_pos j
  have hh := lt_min (div_pos hσ hj) (lt_min
    (by linarith only [hs] : 0<3/5-σ) hε)
  refine ⟨_,half_pos hh,?_⟩
  intro w h₀ h₁
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp (h₁.trans_lt (half_lt_self hh))
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃
  have hu := hw (x:=σ+w) (by rwa [Real.dist_eq,add_sub_cancel_left,abs_of_pos h₀])
  rw [Real.dist_eq] at hu
  exact ⟨by rw [mul_comm];exact (lt_div_iff₀ hj).mp h₂,
    by linarith only [h₄],by linarith only [(abs_lt.mp hu).2]⟩

end RatioPair

section RatesWindow

variable {R S F σ w : ℝ} {j : ℕ} {A B : Finset ℝ}

structure BandRates (F R S : ℝ) (j : ℕ) : Prop where
  span : 4≤F
  Rlo : 1<R
  Rhi : R<4
  Slo : 1<S
  Shi : S<4
  fine : R^j<F
  coarse : S^(j+1)<F
  joint : S*R^j<F

theorem rates_window (hσ : 0<σ) (hs : σ≤1/2) (hf : 4≤F)
    (hF : (pivotRatio σ)^(j+1)≤F) (hw : 0<w)
    (hd : dropFactor j*w<σ) (hu : σ+w<3/5) (hr : (pivotRatio (σ+w))^j<F) :
    BandRates F (pivotRatio (σ+w)) (pivotRatio (σ-dropFactor j*w)) j := by
  have h₀ : 0<σ+w := add_pos hσ hw
  have h₁ : 0<σ-dropFactor j*w := sub_pos.mpr hd
  have h₂ : σ+w<1 := by linarith only [hu]
  have h₃ : σ-dropFactor j*w<1 := by
    linarith only [hs,mul_pos (drop_pos j) hw]
  have h₄ := opening_large h₁ h₃
  have h₅ : pivotRatio (σ-dropFactor j*w)<pivotRatio σ := by
    have hp := mul_pos (drop_pos j) hw
    exact (div_lt_one (zero_lt_one.trans (opening_large hσ (by linarith only [hs])))).mp
      ((ratio_drop hσ hs hw hd).trans_lt (by linarith only [hp]))
  refine ⟨hf,opening_large h₀ h₂,?_,h₄,?_,hr,?_,(ratio_pair hσ hs hw hd h₂).trans_le hF⟩
  · exact (div_lt_iff₀ (sub_pos.mpr h₂)).mpr (by linarith only [hu])
  · exact h₅.trans ((div_lt_iff₀ (by linarith only [hs] : 0<1-σ)).mpr
      (by linarith only [hs]))
  exact (pow_lt_pow_left₀ h₅ (zero_lt_one.trans h₄).le (Nat.succ_ne_zero j)).trans_le hF

theorem band_rates_pay (h : CyclicNet A F R) (g : CyclicNet B F S)
    (hAB : A⊆B) (hr : BandRates F R S j) :
    2*(j+2)≤A.card+B.card := by
  have hF : 1<F := by linarith only [hr.span]
  have hh : 4<F^2 := by nlinarith only [hr.span]
  have h₀ := hr.Rhi.trans hh
  have h₁ := hr.Shi.trans hh
  by_cases hj : j=0
  · subst j
    have h₂ := cyclic_floor h hF hr.Rlo.le h₀ (j:=1) (by rw [pow_one];exact hr.Rhi.trans_le hr.span)
    have h₃ := cyclic_floor g hF hr.Slo.le h₁ hr.coarse
    omega
  exact paired_floor h g hAB hF hr.Rlo.le hr.Slo.le h₀ h₁
    (Nat.pos_of_ne_zero hj) hr.fine hr.coarse hr.joint

end RatesWindow

section Tilts

variable {P : Model} {d : Profile} {n p j N : ℕ} {D u r : ℝ}

def resonantBelow (P : Model) (d : Profile) (n p j : ℕ) :=
  2≤p ∧ (pivotRatio (pivotSlope P d n))^(j+1)≤2^p

structure Tilts (P : Model) (d : Profile) (n p j : ℕ) where
  ε : ℝ
  η : ℝ
  active : 0<n
  below : resonantBelow P d n p j
  step : 0<ε
  cap : 0<η
  small : ∀ w : ℝ,0<w → w≤ε → dropFactor j*w<pivotSlope P d n ∧
    pivotSlope P d n+w<3/5 ∧ (pivotRatio (pivotSlope P d n+w))^j<2^p
  margin : ((2*dropFactor j+1)*pivotSlope P d n)*ε≤
    pivotPower P d/4*(pix p*pix p)^2
  budget : baseDebt P d n*η^2≤pivotSlope P d n*ε*(pix p*pix p)^2

theorem choose_tilts (hn : 0<n) (h : resonantBelow P d n p j) :
    Nonempty (Tilts P d n p j) := by
  obtain ⟨hp,hs⟩ := pivot_range P d hn
  obtain ⟨δ,hδ,h₀⟩ := safe_rise hp hs h.2
  let Z := (2*dropFactor j+1)*pivotSlope P d n
  let W := pivotPower P d/4*(pix p*pix p)^2
  let ε := min δ (W/Z)
  have hu := drop_pos j
  have hv := power_pos P d
  have hw := pix_pos p
  have hZ : 0<Z := by unfold Z;positivity
  have hW : 0<W := by unfold W;positivity
  have hε : 0<ε := lt_min hδ (div_pos hW hZ)
  have h₁ : 0<pivotSlope P d n*ε*(pix p*pix p)^2/baseDebt P d n :=
    div_pos (by positivity) (debt_pos _ _ _)
  refine ⟨⟨ε,√(_/_),hn,h,hε,Real.sqrt_pos.mpr h₁,?_,?_,?_⟩⟩
  · exact fun w h₁ h₂ => h₀ w h₁ (h₂.trans (min_le_left _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ hZ).mp (min_le_right _ _)
  rw [Real.sq_sqrt h₁.le,mul_div_cancel₀ _ (debt_pos _ _ _).ne']

theorem tilt_square (T : Tilts P d n p j) (hu : 0<u) (hD : 0<D)
    (hτ : pix N≤T.η*D*u) (hr : u*pix p*pix p≤r) :
    baseDebt P d n*(pix N)^2≤pivotSlope P d n*(T.ε*D^2)*r^2 := by
  have hp := (pivot_range P d T.active).1
  have he := T.step
  have h₀ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pix_pos N).le hτ 2)
    (debt_pos P d n).le
  have h₁ := mul_le_mul_of_nonneg_right T.budget (sq_nonneg (D*u))
  have hv := pix_pos p
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0≤u*pix p*pix p) hr 2)
    (show 0≤pivotSlope P d n*(T.ε*D^2) by positivity)
  linarith only [h₀,h₁,h₂]

theorem tilt_margin (T : Tilts P d n p j) (hD : 0<D) (hr : D*pix p*pix p≤r) :
    ((2*dropFactor j+1)*pivotSlope P d n)*(T.ε*D^2)*r^2≤pivotPower P d/4*(r^2)^2 := by
  have hv := pix_pos p
  have hw := power_pos P d
  have h₀ := mul_le_mul_of_nonneg_right T.margin (sq_nonneg (D*r))
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0≤D*pix p*pix p) hr 2)
    (show 0≤pivotPower P d/4*r^2 by positivity)
  linarith only [h₀,h₁]

end Tilts

section TwoTilts

variable {P : Model} {d : Profile} {n p j N : ℕ} {D u r : ℝ}

theorem fine_tilt (T : Tilts P d n p j) (hu : 0<u) (hD : 0<D)
    (hτ : pix N≤T.η*D*u) (hr : u*pix p*pix p≤r) :
    quarticBill P d n N r≤((pivotSlope P d n+T.ε*D^2)*r)^2 := by
  have hh := tilt_square T hu hD hτ hr
  have hi := mul_nonneg (div_nonneg (power_pos P d).le (by norm_num : (0:ℝ)≤4))
    (sq_nonneg (r^2))
  unfold quarticBill
  linarith only [hh,hi,mul_pos (debt_pos P d n) (sq_pos_of_pos (pix_pos N)),
    sq_nonneg (T.ε*D^2*r)]

theorem coarse_tilt (T : Tilts P d n p j) (hu : 0<u) (hD : 0<D) (hd : u≤D)
    (hτ : pix N≤T.η*D*u) (hr : D*pix p*pix p≤r) :
    quarticBill P d n N r≤((pivotSlope P d n-dropFactor j*(T.ε*D^2))*r)^2 := by
  have hp := (pix_pos p).le
  have hr' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hp) hp).trans hr
  have hh := tilt_square T hu hD hτ hr'
  have hi := tilt_margin T hD hr
  unfold quarticBill
  linarith only [hh,hi,sq_nonneg (dropFactor j*(T.ε*D^2)*r)]

theorem two_tilts (T : Tilts P d n p j) (hu : 0<u) (hd : u≤D) (hD : D≤1)
    (hτ : pix N≤T.η*D*u) :
    ∃ R S : ℝ,BandRates (2^p) R S j ∧
      worksOn P d n N p (u*pix p) (u*2^p) R ∧
      worksOn P d n N p (D*pix p) (D*2^p) S := by
  let σ := pivotSlope P d n
  let w := T.ε*D^2
  obtain ⟨hp,hs⟩ := pivot_range P d T.active
  have hh := hu.trans_le hd
  have hw : 0<w := mul_pos T.step (sq_pos_of_pos hh)
  have hw' : w≤T.ε := mul_le_of_le_one_right T.step.le (by nlinarith only [hh,hD])
  obtain ⟨h₀,h₁,h₂⟩ := T.small w hw hw'
  have hf : (4:ℝ)≤2^p := by
    have hh' := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) T.below.1
    norm_num at hh'
    exact hh'
  refine ⟨_,_,rates_window hp hs hf T.below.2 hw h₀ h₁ h₂,
    ⟨σ+w,add_pos hp hw,by unfold σ;linarith only [h₁],rfl,?_⟩,
    ⟨σ-dropFactor j*w,sub_pos.mpr h₀,?_,rfl,?_⟩⟩
  · exact fun r hr _ => fine_tilt T hu hh hτ hr
  · unfold σ
    linarith only [hs,mul_pos (drop_pos j) hw]
  exact fun r hr _ => coarse_tilt T hu hh hd hτ hr

end TwoTilts

section Sites

variable {P : Model} {d : Profile} {p n N i C : ℕ} {E : Finset ℝ} {l h R : ℝ}

def site (P : Model) (i : Fin p) := stripDigit P.c i.val

theorem site_loop (hp : repeats P p) (i : Fin p) :
    stripDigit (site P i) p=site P i := by
  rw [site,digit_combine,Nat.add_comm,←digit_combine,hp.2]

theorem site_bounds (hp : repeats P p) (i : Fin p) :
    0<site P i ∧ site P i<1 := by
  obtain ⟨hl,hr⟩ := digit_bounds P.c i.val
  refine ⟨hl.lt_of_ne ?_,hr⟩
  intro hh
  have he := digit_combine P.c i.val (p-i.val)
  rw [Nat.add_sub_of_le i.isLt.le,hp.2,←hh] at he
  have hz : (0:ℝ)=P.c := by simpa [stripDigit] using he
  exact (pivot_pos P).ne hz

theorem site_injective (hp : minimalPeriod P p) : Function.Injective (site P (p:=p)) := by
  intro i j h
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · exact (hp.2 _ _ h' j.isLt h).elim
  · exact Fin.ext h'
  exact (hp.2 _ _ h' i.isLt h.symm).elim

theorem site_hits (hE : guardedAt P d n N p E) (hp : repeats P p) (i : Fin p)
    (hl : h≤site P i) (hr : h≤1-site P i) (hc : h≤coreRadius P d n)
    (hw : worksOn P d n N p l h R) :
    RingHits E (site P i) R l h := by
  by_cases he : i.val=0
  · have hh : site P i=stripDigit P.c p := by rw [hp.2,site,he,digit_zero (pivot_pos P).le P.right]
    rw [hh] at hl hr ⊢
    exact hE.2 p hp.1 le_rfl l h R hl hr hc hw
  exact hE.2 _ (Nat.pos_of_ne_zero he) i.isLt.le l h R hl hr hc hw

structure SiteRoom (P : Model) (d : Profile) (n p C : ℕ) : Prop where
  center : pix C≤coreRadius P d n
  left : ∀ i : Fin p,pix C≤site P i
  right : ∀ i : Fin p,pix C≤1-site P i
  apart : ∀ i j : Fin p,i≠j → 2*pix C≤ |site P i-site P j|

theorem site_room (hp : minimalPeriod P p) (hn : 0<n) (d : Profile) :
    ∃ C : ℕ,SiteRoom P d n p C := by
  have hh {x : ℝ} (hx : 0<x) : ∀ᶠ C : ℕ in atTop, pix C≤x := by
    obtain ⟨k,hk⟩ := pick_depth hx
    exact (eventually_ge_atTop k).mono (fun _ h => (pix_le h).trans hk.le)
  have hc := hh (core_pos P d hn)
  have hl : ∀ᶠ C : ℕ in atTop, ∀ i : Fin p,pix C≤site P i :=
    eventually_all.mpr (fun i => hh (site_bounds hp.1 i).1)
  have hr : ∀ᶠ C : ℕ in atTop, ∀ i : Fin p,pix C≤1-site P i :=
    eventually_all.mpr (fun i => hh (sub_pos.mpr (site_bounds hp.1 i).2))
  have ht : ∀ᶠ C : ℕ in atTop, ∀ i j : Fin p,i≠j → 2*pix C≤ |site P i-site P j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i=j
    · exact Eventually.of_forall (fun _ h => (h he).elim)
    have hz := abs_pos.mpr (sub_ne_zero.mpr (fun h => he (site_injective hp h)))
    exact (hh (half_pos hz)).mono (fun _ h _ => by linarith only [h])
  obtain ⟨C,h₀,h₁,h₂,h₃⟩ := (hc.and (hl.and (hr.and ht))).exists
  exact ⟨C,h₀,h₁,h₂,h₃⟩

end Sites

section Scales

variable {P : Model} {d : Profile} {p n C k l m N j : ℕ} {E : Finset ℝ}

def ringScale (C p k : ℕ) := pix (C+p*(k+1))

theorem scale_pos (C p k : ℕ) : 0<ringScale C p k := pix_pos _

theorem scale_decreasing (C p : ℕ) (h : k≤l) : ringScale C p l≤ringScale C p k :=
  pix_le (Nat.add_le_add_left (Nat.mul_le_mul_left p (Nat.succ_le_succ h)) _)

theorem scale_next (C p k : ℕ) : ringScale C p (k+1)=ringScale C p k*pix p := by
  rw [ringScale,ringScale,←zoom_add,Nat.mul_succ p (k+1),Nat.add_assoc]

theorem scale_outer (C p k : ℕ) :
    ringScale C p k*2^p=pix (C+p*k) := by
  rw [ringScale,Nat.mul_succ,←Nat.add_assoc,zoom_add,mul_assoc,mul_comm (pix p),pix_mul,mul_one]

theorem scale_upper (C p k : ℕ) : ringScale C p k*2^p≤pix C := by
  rw [scale_outer]
  exact pix_le (Nat.le_add_right _ _)

theorem scale_strict (C p : ℕ) (h : k<l) : ringScale C p l*2^p≤ringScale C p k := by
  rw [scale_outer]
  exact pix_le (Nat.add_le_add_left (Nat.mul_le_mul_left p h) _)

theorem phase_tower (hE : ClosedCuts E) (hp : repeats P p) (i : Fin p)
    (hs : SiteRoom P d n p C) (s : Bool) (h : k≤l) :
    phases E (site P i) (2^p) (ringScale C p l) s⊆
      phases E (site P i) (2^p) (ringScale C p k) s := by
  induction l,h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ l _ ih =>
    rw [scale_next]
    exact Finset.Subset.trans (next_phase hE (site_loop hp i) (scale_pos C p l)
      ((scale_upper C p l).trans (hs.left i))
      ((scale_upper C p l).trans (hs.right i)) s) ih

theorem scale_net (hE : guardedAt P d n N p E) (hp : repeats P p) (i : Fin p)
    (hs : SiteRoom P d n p C) (s : Bool) {R : ℝ}
    (hw : worksOn P d n N p (ringScale C p k*pix p) (ringScale C p k*2^p) R) :
    CyclicNet (phases E (site P i) (2^p) (ringScale C p k) s) (2^p) R := by
  have hh := scale_upper C p k
  have hl := hh.trans (hs.left i)
  have hr := hh.trans (hs.right i)
  exact phase_net hE.1 (site_loop hp i) (scale_pos _ _ _) hl hr
    (site_hits hE hp i hl hr (hh.trans hs.center) hw) s

theorem scale_charge (hE : guardedAt P d n N p E) (hp : repeats P p) (i : Fin p)
    (hs : SiteRoom P d n p C) (s : Bool)
    (T : Tilts P d n p j) (h : k≤l)
    (hτ : pix N≤T.η*ringScale C p k*ringScale C p l) :
    2*(j+2)≤(bandCells E (site P i) (2^p) (ringScale C p k) s).card+
      (bandCells E (site P i) (2^p) (ringScale C p l) s).card := by
  obtain ⟨R,S,hr,h₀,h₁⟩ := two_tilts T (scale_pos _ _ _) (scale_decreasing C p h)
    (pix_zero _) hτ
  have hh := band_rates_pay (scale_net hE hp i hs s h₀) (scale_net hE hp i hs s h₁)
    (phase_tower hE.1 hp i hs s h) hr
  rw [Nat.add_comm (_ : ℕ) (bandCells _ _ _ _ _).card]
  exact hh.trans (Nat.add_le_add (phase_bill _ _ _ _ _) (phase_bill _ _ _ _ _))

end Scales

section SiteCounts

variable {P : Model} {d : Profile} {p n C k l m : ℕ} {E : Finset ℝ}
    {s t : Bool} {x y : ℝ} {i j : Fin p}

theorem cut_distance (h : y∈bandCells E x (2^p) (ringScale C p k) s) :
    ringScale C p k≤sg s*(y-x) ∧ sg s*(y-x)<ringScale C p k*2^p := by
  obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp h
  have hp := scale_pos C p k
  unfold atPhase at hl hr
  exact ⟨(one_le_div hp).mp hl,((div_lt_iff₀ hp).mp hr).trans_eq (mul_comm _ _)⟩

theorem cut_site (h : y∈bandCells E x (2^p) (ringScale C p k) s) :
    |y-x|<pix C := by
  obtain ⟨hl,hr⟩ := cut_distance h
  have hh := (scale_pos _ _ _).trans_le hl
  have hu := hr.trans_le (scale_upper _ _ _)
  rw [abs_lt]
  cases s <;> simp only [sg,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] at hh hu <;>
    constructor <;> linarith only [hh,hu]

theorem unique_scale (h : y∈bandCells E x (2^p) (ringScale C p k) s)
    (h' : y∈bandCells E x (2^p) (ringScale C p l) t) :
    s=t ∧ k=l := by
  obtain ⟨hl,hr⟩ := cut_distance h
  obtain ⟨hl',hr'⟩ := cut_distance h'
  have hh := (scale_pos _ _ _).trans_le hl
  have hh' := (scale_pos _ _ _).trans_le hl'
  have he : s=t := by
    cases s <;> cases t <;> first | rfl | (norm_num [sg] at hh hh';linarith only [hh,hh'])
  subst t
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy k l with h|h|h
  · exact (hl.not_gt (hr'.trans_le (scale_strict C p h))).elim
  · exact h
  exact (hl'.not_gt (hr.trans_le (scale_strict C p h))).elim

theorem unique_site (hs : SiteRoom P d n p C)
    (h : y∈bandCells E (site P i) (2^p) (ringScale C p k) s)
    (h' : y∈bandCells E (site P j) (2^p) (ringScale C p l) t) :
    i=j := by
  by_contra he
  obtain ⟨h₀,h₁⟩ := abs_lt.mp (cut_site h)
  obtain ⟨h₂,h₃⟩ := abs_lt.mp (cut_site h')
  exact (hs.apart i j he).not_gt (abs_lt.mpr
    ⟨by linarith only [h₁,h₂],by linarith only [h₀,h₃]⟩)

def siteBands (P : Model) (p m C : ℕ) (E : Finset ℝ) (u : Fin p × Bool × Fin m) :=
  bandCells E (site P u.1) (2^p) (ringScale C p u.2.2.val) u.2.1

theorem site_bill (hs : SiteRoom P d n p C) (E : Finset ℝ) (m : ℕ) :
    (∑ i : Fin p,∑ s : Bool,∑ k∈Finset.range m,
      (bandCells E (site P i) (2^p) (ringScale C p k) s).card)≤E.card := by
  let W:=siteBands P p m C E
  have hh : (↑(Finset.univ : Finset (Fin p × Bool × Fin m)) :
      Set (Fin p × Bool × Fin m)).PairwiseDisjoint W := by
    rintro ⟨i,s,k⟩ _ ⟨j,t,l⟩ _ he
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    have hz := unique_site hs hy hy'
    change i=j at hz
    subst j
    obtain ⟨h₀,h₁⟩ := unique_scale hy hy'
    exact he (Prod.ext rfl (Prod.ext h₀ (Fin.ext h₁)))
  have hu : Finset.univ.biUnion W⊆E := by
    intro y hy
    obtain ⟨u,_,h⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp h).1
  have hc := Finset.card_le_card hu
  rw [Finset.card_biUnion hh,Fintype.sum_prod_type] at hc
  have he (i : Fin p) (s : Bool) := Fin.sum_univ_eq_sum_range
    (fun k => (bandCells E (site P i) (2^p) (ringScale C p k) s).card) m
  simp only [Fintype.sum_prod_type,W,siteBands,he] at hc
  exact hc

end SiteCounts

section MirrorBill

variable {P : Model} {d : Profile} {p n C K k m N j : ℕ} {E : Finset ℝ}

def layersNeed (p C K : ℕ) := 2*C+p+K

theorem paired_sum {f : ℕ → ℕ} {L : ℕ}
    (h : ∀ k<m,L≤f k+f (m+(m-1-k))) :
    m*L≤∑ k∈Finset.range (2*m),f k := by
  have hh := Finset.sum_le_sum (s:=Finset.range m)
    (fun i hi => h i (Finset.mem_range.mp hi))
  rw [two_mul,Finset.sum_range_add]
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul,Finset.sum_add_distrib] at hh
  have he := Finset.sum_range_reflect (fun i => f (m+i)) m
  rwa [he] at hh

theorem paired_position (hk : k<m) :
    ringScale C p k*ringScale C p (m+(m-1-k))=
      pix (2*C+p+2*p*m) := by
  rw [ringScale,ringScale,←zoom_add]
  congr 1
  have hu : k+1+(m+(m-1-k)+1)=2*m+1 := by omega
  rw [show C+p*(k+1)+(C+p*(m+(m-1-k)+1))=
    2*C+p*(k+1+(m+(m-1-k)+1)) by ring,hu]
  ring

theorem paired_rates (hE : guardedAt P d n N p E) (hp : repeats P p)
    (hs : SiteRoom P d n p C) (T : Tilts P d n p j) (hK : pix K≤T.η)
    (hN : layersNeed p C K+2*p*m≤N) (i : Fin p) (s : Bool) :
    m*(2*(j+2))≤∑ k∈Finset.range (2*m),
      (bandCells E (site P i) (2^p) (ringScale C p k) s).card := by
  apply paired_sum
  intro k hk
  refine scale_charge hE hp i hs s T (by omega) ?_
  rw [mul_assoc,paired_position hk]
  have hh := (pix_le hN).trans_eq (show pix (layersNeed p C K+2*p*m)=
      pix K*pix (2*C+p+2*p*m) by
    rw [←zoom_add,layersNeed];congr 1;omega)
  exact hh.trans (mul_le_mul_of_nonneg_right hK (pix_pos _).le)

theorem paired_sites (hE : guardedAt P d n N p E) (hp : repeats P p)
    (hs : SiteRoom P d n p C) (T : Tilts P d n p j) (hK : pix K≤T.η)
    (hN : layersNeed p C K+2*p*m≤N) :
    2*(j+2)*(2*p*m)≤E.card := by
  refine le_trans ?_ (site_bill hs E (2*m))
  have hh := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin p))) (fun i _ =>
    Finset.sum_le_sum (s:=(Finset.univ : Finset Bool)) (fun s _ =>
      paired_rates hE hp hs T hK hN i s))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,Fintype.card_fin,smul_eq_mul] at hh
  exact (show 2*(j+2)*(2*p*m)=p*(2*(m*(2*(j+2)))) by ring).trans_le hh

end MirrorBill

section ResonanceFloor

variable {P : Model} {d : Profile} {s : Bool} {p n C K N j k : ℕ} {E : Finset ℝ}

theorem layers_budget (hE : guardedAt P d n N p E) (hp : repeats P p)
    (hs : SiteRoom P d n p C) (T : Tilts P d n p j) (hK : pix K≤T.η) :
    2*(j+2)*N≤E.card+2*(j+2)*(layersNeed p C K+2*p) := by
  by_cases h : layersNeed p C K≤N
  · let m := (N-layersNeed p C K)/(2*p)
    have hh := Nat.mod_add_div (N-layersNeed p C K) (2*p)
    have hw := Nat.mod_lt (N-layersNeed p C K) (Nat.mul_pos (by decide : 0<2) hp.1)
    have hN : layersNeed p C K+2*p*m≤N := by unfold m;omega
    have ht : N≤2*p*m+(layersNeed p C K+2*p) := by unfold m;omega
    have hs' := paired_sites hE hp hs T hK hN
    linarith only [hs',Nat.mul_le_mul_left (2*(j+2)) ht]
  exact (Nat.mul_le_mul_left _ (show N≤layersNeed p C K+2*p by omega)).trans
    (Nat.le_add_left _ _)

theorem period_lower (hQ : tightTier s d k n) (hp : minimalPeriod P p)
    (hF : (pivotRatio (pivotSlope P d n))^(j+1)≤2^p) :
    ∃ J : ℕ,∀ N : ℕ,copies s (2*(j+2)*N)≤leastNames true s P d k n N+J := by
  obtain ⟨C,hC⟩ := site_room hp hQ.1 d
  obtain ⟨T⟩ := choose_tilts hQ.1 (show resonantBelow P d n p j from
    ⟨cycle_length hp.1,hF⟩)
  obtain ⟨K,hK⟩ := pick_depth T.cap
  exact ⟨_,fun N => guard_minimal (P:=P) (p:=p) hQ (N:=N)
    (fun _ hE => layers_budget hE hp.1 hC T hK.le)⟩

theorem units_upper (hq : 0<j) (hP : 2^p<(pivotRatio (pivotSlope P d n))^j)
    (hn : 0<n) :
    radBase j^p<pivotRatio (pivotSlope P d n) := by
  obtain ⟨hs,hu⟩ := pivot_range P d hn
  apply lt_of_pow_lt_pow_left₀ j (zero_lt_one.trans
    (opening_large hs (by linarith only [hu]))).le
  rw [←pow_mul,Nat.mul_comm,pow_mul,base_power hq]
  exact hP

theorem period_upper (hQ : tightTier s d k n) (hp : repeats P p)
    (hP : 2^p<(pivotRatio (pivotSlope P d n))^(j+2))
    (hG : rationalGrid (inUnit (breakGates P d.both n))) :
    ∃ J : ℕ,∀ N : ℕ,leastNames true s P d k n N≤copies s (2*(j+2)*N)+J := by
  simpa using cycle_size hQ (singleton_cycle hp) (Finset.mem_singleton_self _)
    (show 0<j+2 by omega) hp.1 (units_upper (by omega) hP hQ.1) hG

end ResonanceFloor

section PeriodLimit

variable {P : Model} {d : Profile} {s : Bool} {p n j k : ℕ}

def periodClass (P : Model) (d : Profile) (n p j : ℕ) :=
  (pivotRatio (pivotSlope P d n))^(j+1)≤2^p ∧
  2^p<(pivotRatio (pivotSlope P d n))^(j+2)

theorem period_exists (hn : 0<n) (hp : repeats P p) (d : Profile) :
    ∃ j,periodClass P d n p j := by
  let R:=pivotRatio (pivotSlope P d n)
  obtain ⟨hl,hu⟩ := pivot_range P d hn
  have hh : 1<R := opening_large hl (by linarith only [hu])
  have hR : R≤3 := (div_le_iff₀ (by linarith only [hu] :
    0<1-pivotSlope P d n)).mpr (by linarith only [hu])
  have hF := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (cycle_length hp)
  norm_num at hF
  have h := pow_unbounded_of_one_lt ((2:ℝ)^p) hh
  have h₁ := Nat.find_spec h
  have h₂ : 2≤Nat.find h := by
    by_contra! he
    have hv := pow_le_pow_right₀ hh.le (show Nat.find h≤1 by omega)
    rw [pow_one] at hv
    linarith only [hv,h₁,hR,hF]
  refine ⟨Nat.find h-2,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min h (by omega : Nat.find h-2+1<Nat.find h))
  rw [Nat.sub_add_cancel h₂]
  exact h₁

theorem period_unique (hn : 0<n) {i : ℕ} (hi : periodClass P d n p i)
    (hj : periodClass P d n p j) : i=j := by
  obtain ⟨hl,hu⟩ := pivot_range P d hn
  have hp := (opening_large hl (by linarith only [hu])).le
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2.not_ge ((pow_le_pow_right₀ hp (show i+2≤j+1 by omega)).trans hj.1)).elim
  · exact h
  exact (hj.2.not_ge ((pow_le_pow_right₀ hp (show j+2≤ i+1 by omega)).trans hi.1)).elim

theorem limit_at_integer {m : ℕ → ℕ} {q : ℕ}
    (hl : ∃ J : ℕ,∀ N : ℕ,q*N≤m N+J) (hu : ∃ J : ℕ,∀ N : ℕ,m N≤q*N+J) :
    Tendsto (perUnit m id) atTop (𝓝 (q:ℝ)) := by
  obtain ⟨A,hA⟩ := hl
  obtain ⟨B,hB⟩ := hu
  rw [tendsto_order]
  constructor
  · intro r hr
    exact rate_from_below (q:=q) (J:=A) terminal_grows
      (by decide : 0<1) (by simpa using hr) (by simpa using hA)
  intro r hr
  exact rate_from_above (q:=q) (J:=B) terminal_grows
    (by decide : 0<1) (by simpa using hr) (by simpa using hB)

theorem period_limit (hQ : tightTier s d k n) (hp : minimalPeriod P p)
    (h : periodClass P d n p j)
    (hG : rationalGrid (inUnit (breakGates P d.both n))) :
    Tendsto (perUnit (leastNames true s P d k n) id) atTop
      (𝓝 (multiplicity s*(2*((j:ℝ)+2)))) := by
  have hl := period_lower hQ hp h.1
  have hu := period_upper hQ hp.1 h.2 hG
  simp only [copies_product s (2*(j+2))] at hl hu
  have hh := limit_at_integer (q:=copies s (2*(j+2))) hl hu
  rw [copy_count] at hh
  push_cast at hh
  exact hh

theorem period_one (hQ : tightTier s d k 1) (hp : minimalPeriod P p)
    (h : periodClass P d 1 p j) :
    Tendsto (perUnit (leastNames true s P d k 1) id) atTop
      (𝓝 (multiplicity s*(2*((j:ℝ)+2)))) :=
  period_limit hQ hp h (one_rational (cycle_rational hp.1) d.both)

end PeriodLimit

end Feedback

#print axioms Feedback.drop_pos
#print axioms Feedback.ratio_diff
#print axioms Feedback.ratio_drop
#print axioms Feedback.ratio_rise
#print axioms Feedback.ratio_pair
#print axioms Feedback.safe_rise
#print axioms Feedback.rates_window
#print axioms Feedback.band_rates_pay
#print axioms Feedback.choose_tilts
#print axioms Feedback.tilt_square
#print axioms Feedback.tilt_margin
#print axioms Feedback.fine_tilt
#print axioms Feedback.coarse_tilt
#print axioms Feedback.two_tilts
#print axioms Feedback.site_loop
#print axioms Feedback.site_bounds
#print axioms Feedback.site_injective
#print axioms Feedback.site_hits
#print axioms Feedback.site_room
#print axioms Feedback.scale_pos
#print axioms Feedback.scale_decreasing
#print axioms Feedback.scale_next
#print axioms Feedback.scale_outer
#print axioms Feedback.scale_upper
#print axioms Feedback.scale_strict
#print axioms Feedback.phase_tower
#print axioms Feedback.scale_net
#print axioms Feedback.scale_charge
#print axioms Feedback.cut_distance
#print axioms Feedback.cut_site
#print axioms Feedback.unique_scale
#print axioms Feedback.unique_site
#print axioms Feedback.site_bill
#print axioms Feedback.paired_sum
#print axioms Feedback.paired_position
#print axioms Feedback.paired_rates
#print axioms Feedback.paired_sites
#print axioms Feedback.layers_budget
#print axioms Feedback.period_lower
#print axioms Feedback.units_upper
#print axioms Feedback.period_upper
#print axioms Feedback.period_exists
#print axioms Feedback.period_unique
#print axioms Feedback.limit_at_integer
#print axioms Feedback.period_limit
#print axioms Feedback.period_one

import TwoThreePrices

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section AxialSlot

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

def onRay (x : Plane J) (D : ℝ) (p : Bool → ℝ) :=
  0<D ∧ 16+9*‖x‖^2=D^2 ∧ ∀ y,0<p y

def travel (p : Bool → ℝ) (D : ℝ) := radialMean p/D

def rayLoss (p : Bool → ℝ) (D z : ℝ) :=
  fair (fun y => (p y-D)^2)+travel p D*z+(travel p D-1)*(D^2-25)

variable {x : Plane J} {D : ℝ}

theorem ray_positive (h : onRay x D p) : 0<radialMean p :=
  div_pos (add_pos (h.2.2 false) (h.2.2 true)) (by norm_num : (0:ℝ)<2)

def axialSlot (r : Bool) (h : onRay x D p) : Socket J where
  sign := r
  x := travel p D • x
  a := 4*travel p D
  p := p
  positive := ray_positive h
  radial y := (h.2.2 y).le
  offset := mul_nonneg (by norm_num) (div_pos (ray_positive h) h.1).le
  joins := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow (|_|),sq_abs]
    have he : travel p D*D=radialMean p := div_mul_cancel₀ _ h.1.ne'
    linarith only [congrArg (fun z => z*travel p D^2) h.2.1,congrArg (fun z => z^2) he]

theorem axial_loss (r : Bool) (h : onRay x D p) (u : Facing J) :
    socketBill u (axialSlot r h)=rayLoss p D (9*‖u.v-x‖^2) := by
  have he : travel p D*D=radialMean p := div_mul_cancel₀ _ h.1.ne'
  rw [←cone_charge]
  simp only [axialSlot,targetPlane,conePoint,lift_inner,real_inner_smul_left,
    real_inner_smul_right,rayLoss,norm_sub_sq_real,u.norm,fair]
  rw [radialMean,fair] at he
  linarith only [congrArg (fun z => z*D) he,congrArg (fun z => z*travel p D) h.2.1]

def axisMix (T : Triad J) (p : Bool → ℝ) (r : Bool) :=
  chordBlend T.mid.v (T.edge r).v (sideRatio p r)

theorem axis_matches (T : Triad J) (hp : p∈smallSimplex) (r : Bool) :
    16+9*‖axisMix T p r‖^2=branchRad T.gap p r^2 := by
  rw [axisMix,chordBlend_square,T.mid.norm,(T.edge r).norm,(branch_pos T.small hp r).2]
  linarith only [congrArg (fun z => z*sideRatio p r*(1-sideRatio p r)) (T.chord r)]

theorem aim_middle (T : Triad J) (p : Bool → ℝ) (r : Bool) :
    9*‖T.mid.v-axisMix T p r‖^2=sideRatio p r^2*T.gap := by
  rw [axisMix,chord_interpolation,sub_self,norm_zero,←T.chord r]
  ring

theorem aim_corner (T : Triad J) (p : Bool → ℝ) (r : Bool) :
    9*‖(T.edge r).v-axisMix T p r‖^2=(1-sideRatio p r)^2*T.gap := by
  rw [axisMix,chord_interpolation,sub_self,norm_zero,norm_sub_rev (T.edge r).v,←T.chord r]
  ring

end AxialSlot

section JointWidth

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

def tieWidth (d : ℝ) (p : Bool → ℝ) (r : Bool) :=
  twoMass p r*branchRad d p r+p (!r)*5

def mixedWidth (d : ℝ) (t : Bool → Bool → Bool) (p : Bool → ℝ) (r y : Bool) :=
  if t r y then tieWidth d p r else branchRad d p r

def loneWidth (d : ℝ) (t : Bool → Bool → Bool) (p : Bool → ℝ) (r y : Bool) :=
  if t r y then tieWidth d p r else 5

theorem tie_between (hd : 0<d) (hs : d≤1) (hp : p∈smallSimplex) (r : Bool) :
    branchRad d p r≤tieWidth d p r ∧ tieWidth d p r≤5 := by
  have h := (radius_gap hd hs hp r).1
  have hh := mul_pos (mass_pair hp r) h
  rw [tieWidth,twoMass]
  unfold twoMass at hh
  constructor <;> linarith only [hh,mul_pos (mass_left hp (!r)) h]

theorem cash_limits (hd : 0<d) (hs : d≤1) (hp : p∈smallSimplex)
    (t : Bool → Bool → Bool) (r y : Bool) :
    branchRad d p r≤mixedWidth d t p r y ∧ mixedWidth d t p r y≤loneWidth d t p r y ∧
      loneWidth d t p r y≤5 := by
  have h := tie_between hd hs hp r
  unfold mixedWidth loneWidth
  split
  · exact ⟨h.1,le_rfl,h.2⟩
  exact ⟨le_rfl,h.1.trans h.2,le_rfl⟩

theorem mixed_align (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r : Bool) :
    onRay (axisMix T p r) (branchRad T.gap p r) (mixedWidth T.gap t p r) := by
  have hh : 0<branchRad T.gap p r := lt_of_lt_of_le (by norm_num) (branch_pos T.small hp r).1
  exact ⟨hh,axis_matches T hp r,fun y => hh.trans_le (cash_limits T.pos T.small hp t r y).1⟩

theorem lone_align (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r : Bool) :
    onRay (T.edge (!r)).v 5 (loneWidth T.gap t p r) :=
  ⟨by norm_num,by rw [Facing.norm];norm_num,fun y => ((mixed_align T t hp r).2.2 y).trans_le
    (cash_limits T.pos T.small hp t r y).2.1⟩

def mixedChair (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r : Bool) :=
  axialSlot r (mixed_align T t hp r)

def loneChair (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r : Bool) :=
  axialSlot r (lone_align T t hp r)

theorem chair_links (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) :
    follows t (mixedChair T t hp) (loneChair T t hp) := by
  intro r y h
  simp [mixedChair,loneChair,axialSlot,mixedWidth,loneWidth,h]

theorem tie_paid (d : ℝ) (t : Bool → Bool → Bool) (p : Bool → ℝ) (r y : Bool) :
    twoMass p r*(mixedWidth d t p r y-branchRad d p r)^2+
      p (!r)*(loneWidth d t p r y-5)^2=
      if t r y then sharedTax d p r else 0 := by
  unfold mixedWidth loneWidth
  split
  · unfold sharedTax tieWidth twoMass
    ring
  ring

theorem linked_paid (d : ℝ) (t : Bool → Bool → Bool) (p : Bool → ℝ) (r : Bool) :
    twoMass p r*fair (fun y => (mixedWidth d t p r y-branchRad d p r)^2)+
      p (!r)*fair (fun y => (loneWidth d t p r y-5)^2)=
      (tieCount t r:ℝ)/2*sharedTax d p r := by
  have he := mean_pattern t r (sharedTax d p r) 0
  simp only [←tie_paid,sub_zero,zero_add,fair] at he
  simp only [fair]
  linarith only [he]

end JointWidth

section OfferProfile

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

def sharedHit (d : ℝ) (t : Bool → Bool → Bool) (p : Bool → ℝ) (r : Bool) (b : ℝ) :=
  rayLoss (mixedWidth d t p r) (branchRad d p r) (b^2*d)

def midHit (d : ℝ) (t : Bool → Bool → Bool) (p : Bool → ℝ) (r : Bool) :=
  sharedHit d t p r (sideRatio p r)

def wingHit (d : ℝ) (t : Bool → Bool → Bool) (p : Bool → ℝ) (r : Bool) :=
  sharedHit d t p r (1-sideRatio p r)

def loneHit (d : ℝ) (t : Bool → Bool → Bool) (p : Bool → ℝ) (r : Bool) :=
  fair (fun y => (loneWidth d t p r y-5)^2)

def offerProfile (d : ℝ) (t : Bool → Bool → Bool) (p : Bool → ℝ) : Option Bool → ℝ
  | none => fair (midHit d t p)
  | some r => (wingHit d t p r+loneHit d t p (!r))/2

theorem chair_middle (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r : Bool) :
    socketBill T.mid (mixedChair T t hp r)=midHit T.gap t p r := by
  rw [mixedChair,axial_loss,aim_middle]
  rfl

theorem chair_outer (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r : Bool) :
    socketBill (T.edge r) (mixedChair T t hp r)=wingHit T.gap t p r := by
  rw [mixedChair,axial_loss,aim_corner]
  rfl

theorem chair_single (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r : Bool) :
    socketBill (T.edge (!r)) (loneChair T t hp r)=loneHit T.gap t p r := by
  rw [loneChair,axial_loss,sub_self,norm_zero,rayLoss,loneHit]
  ring

theorem chair_profile (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) :
    threeCost T id (mixedChair T t hp) (loneChair T t hp)=offerProfile T.gap t p := by
  funext q
  cases q with
  | none =>
    simp only [threeCost,offerProfile,chair_middle]
  | some r =>
    have h := chair_single T t hp (!r)
    rw [Bool.not_not] at h
    simp only [threeCost,offerProfile,id_eq,chair_outer,h]

theorem mix_weighted (hs : d≤1) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r : Bool) :
    (1-sideRatio p r)*midHit d t p r+sideRatio p r*wingHit d t p r=
      fair (fun y => (mixedWidth d t p r y-branchRad d p r)^2)+
      sideRatio p r*(1-sideRatio p r)*d := by
  unfold midHit wingHit sharedHit rayLoss
  rw [(branch_pos hs hp r).2]
  ring

theorem pay_hit (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r : Bool) :
    payOne T id (mixedChair T t hp) (loneChair T t hp) p r=
      sharedPrice T.gap (tieCount t) p r := by
  have he := congrArg (fun z => twoMass p r*z) (mix_weighted T.small t hp r)
  rw [mul_add,←mul_assoc (twoMass p r) (1-sideRatio p r),
    ←mul_assoc (twoMass p r) (sideRatio p r),ratio_center hp,ratio_cancel hp] at he
  rw [payOne,id_eq,id_eq,chair_middle,chair_outer,chair_single,he]
  unfold loneHit sharedPrice baseLine
  linarith only [linked_paid T.gap t p r]

theorem profile_equal (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) :
    averageThree p (offerProfile T.gap t p)=offer T.gap (tieCount t) p := by
  rw [←chair_profile T t hp,split_three]
  exact congrArg fair (funext (pay_hit T t hp))

theorem profile_floor (T : Triad J) (t : Bool → Bool → Bool)
    (hp : p∈smallSimplex) {q : Bool → ℝ} (hq : q∈smallSimplex) :
    offer T.gap (tieCount t) p≤averageThree p (offerProfile T.gap t q) := by
  rw [←chair_profile T t hq]
  exact cost_floor (chair_links T t hq) T id hp

end OfferProfile

section OfferCont

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

theorem width_cont (d : ℝ) (hp : p∈smallSimplex) (r : Bool) :
    ContinuousAt (fun q => tieWidth d q r) p := by
  have hv : ContinuousAt (fun q => q (!r)) p := (continuous_apply _).continuousAt
  exact ((continuousAt_const.sub hv).mul (branch_cont d hp r)).add (hv.mul continuousAt_const)

theorem mixed_cont (d : ℝ) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r y : Bool) :
    ContinuousAt (fun q => mixedWidth d t q r y) p := by
  unfold mixedWidth
  by_cases h : t r y=true
  · simp only [h,ite_true]
    exact width_cont d hp r
  simp only [h]
  exact branch_cont d hp r

theorem lone_cont (d : ℝ) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r y : Bool) :
    ContinuousAt (fun q => loneWidth d t q r y) p := by
  unfold loneWidth
  by_cases h : t r y=true
  · simp only [h,ite_true]
    exact width_cont d hp r
  simp only [h]
  exact continuousAt_const

theorem shared_cont (hs : d≤1) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (r : Bool)
    {b : (Bool → ℝ) → ℝ} (hb : ContinuousAt b p) :
    ContinuousAt (fun q => sharedHit d t q r (b q)) p := by
  have hw := mixed_cont d t hp r
  have hd := branch_cont d hp r
  have he : branchRad d p r≠0 := by linarith only [(branch_pos hs hp r).1]
  have ht : ContinuousAt (fun q => travel (mixedWidth d t q r) (branchRad d q r)) p :=
    (((hw false).add (hw true)).div_const 2).div hd he
  exact ((((((hw false).sub hd).pow 2).add (((hw true).sub hd).pow 2)).div_const 2).add
    (ht.mul ((hb.pow 2).mul continuousAt_const))).add ((ht.sub continuousAt_const).mul
      ((hd.pow 2).sub continuousAt_const))

theorem profile_cont (hs : d≤1) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (i : Option Bool) :
    ContinuousAt (fun q => offerProfile d t q i) p := by
  cases i with
  | none =>
    exact ((shared_cont hs t hp false (ratio_cont hp false)).add
      (shared_cont hs t hp true (ratio_cont hp true))).div_const 2
  | some r =>
    have hw := lone_cont d t hp (!r)
    have hw' : ContinuousAt (fun q => loneHit d t q (!r)) p :=
      ((((hw false).sub continuousAt_const).pow 2).add
        (((hw true).sub continuousAt_const).pow 2)).div_const 2
    exact ((shared_cont hs t hp r (continuousAt_const.sub (ratio_cont hp r))).add hw').div_const 2

end OfferCont

section Perturb

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

def increase (p : Bool → ℝ) (i : Option Bool) (a : ℝ) (r : Bool) :=
  (1-a)*p r+if i=some r then a else 0

theorem increase_zero (p : Bool → ℝ) (i : Option Bool) : increase p i 0=p := by
  funext r
  simp [increase]

theorem increase_mean (p : Bool → ℝ) (i : Option Bool) (a : ℝ) (f : Option Bool → ℝ) :
    averageThree (increase p i a) f=(1-a)*averageThree p f+a*f i := by
  rcases i with _|(_|_) <;> simp [averageThree,centerMass,increase] <;> ring

theorem increase_tends (p : Bool → ℝ) (i : Option Bool) :
    Tendsto (increase p i) (𝓝[>] 0) (𝓝 p) := by
  have hc : Continuous (increase p i) := by
    apply continuous_pi
    intro r
    unfold increase
    split <;> fun_prop
  simpa only [increase_zero] using hc.continuousAt.continuousWithinAt
    (x:=(0:ℝ)) (s:=Set.Ioi 0) |>.tendsto

theorem increase_valid (hf : fullBid p) (i : Option Bool) :
    ∀ᶠ a in 𝓝[>] (0:ℝ),increase p i a∈smallSimplex := by
  have hh (r : Bool) : ∀ᶠ a in 𝓝[>] (0:ℝ),1/100< increase p i a r :=
    (tendsto_pi_nhds.mp (increase_tends p i) r).eventually (lt_mem_nhds (hf.1 r))
  have hm : Continuous centerMass := by unfold centerMass;fun_prop
  have hu := (hm.continuousAt.tendsto.comp (increase_tends p i)).eventually (lt_mem_nhds hf.2)
  filter_upwards [eventually_all.mpr hh,hu] with a he ht
  exact ⟨fun r => (he r).le,le_of_lt ht⟩

theorem optimal_profile (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex)
    (he : offer T.gap (tieCount t) p=bestOffer T.gap (tieCount t)) (i : Option Bool) :
    offerProfile T.gap t p i≤bestOffer T.gap (tieCount t) := by
  have hf := offer_interior T.pos T.small (count_two t) hp
    ((uniform_offer T.pos T.small (count_two t)).trans (by rw [he];exact offer_below _ _ flat_third))
  apply le_of_tendsto ((profile_cont T.small t hp i).tendsto.comp (increase_tends p i))
  have hl : ∀ᶠ a in 𝓝[>] (0:ℝ),0<a := self_mem_nhdsWithin
  have hh : ∀ᶠ a in 𝓝[>] (0:ℝ),a<1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hl,hh,increase_valid hf i] with a h₁ h₂ ha
  have hu := offer_below T.gap (tieCount t) ha
  rw [←profile_equal T t ha,increase_mean] at hu
  have hw := profile_floor T t hp ha
  rw [he] at hw
  apply le_of_mul_le_mul_left _ h₁
  change a*offerProfile T.gap t (increase p i a) i≤_
  linarith only [hu,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr h₂.le)]

end Perturb

section EqualRisk

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

theorem equality_cases {f : Option Bool → ℝ} {E : ℝ} (hp : p∈smallSimplex)
    (hu : ∀ i,f i≤E) (he : averageThree p f=E) (i : Option Bool) : f i=E := by
  apply le_antisymm (hu i)
  have ha := mul_le_mul_of_nonneg_left (hu none) (mass_middle hp).le
  have hb := mul_le_mul_of_nonneg_left (hu (some false)) (mass_left hp false).le
  have hc := mul_le_mul_of_nonneg_left (hu (some true)) (mass_left hp true).le
  unfold averageThree centerMass at he
  unfold centerMass at ha
  rcases i with _|(_|_)
  · apply le_of_mul_le_mul_left _ (mass_middle hp)
    unfold centerMass
    linarith only [he,hb,hc]
  · apply le_of_mul_le_mul_left _ (mass_left hp false)
    linarith only [he,ha,hc]
  apply le_of_mul_le_mul_left _ (mass_left hp true)
  linarith only [he,ha,hb]

theorem equal_profile (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex)
    (he : offer T.gap (tieCount t) p=bestOffer T.gap (tieCount t)) (i : Option Bool) :
    offerProfile T.gap t p i=bestOffer T.gap (tieCount t) :=
  equality_cases hp (optimal_profile T t hp he) ((profile_equal T t hp).trans he) i

theorem travel_range (hd : 0<d) (hs : d≤1) (hp : p∈smallSimplex)
    (t : Bool → Bool → Bool) (r : Bool) :
    1≤travel (mixedWidth d t p r) (branchRad d p r) ∧
    travel (mixedWidth d t p r) (branchRad d p r)≤5/4 ∧
    travel (loneWidth d t p r) 5≤1 := by
  have hb := (branch_pos hs hp r).1
  have ht := cash_limits hd hs hp t r
  have hh : 0<branchRad d p r := by linarith only [hb]
  rw [travel,travel,le_div_iff₀ hh,div_le_iff₀ hh,div_le_iff₀ (by norm_num : (0:ℝ)<5),one_mul,one_mul]
  refine ⟨le_fair (fun y => (ht y).1),fair_le (fun y => ?_),fair_le fun y => (ht y).2.2⟩
  linarith only [(ht y).2.1,(ht y).2.2,hb]

theorem shared_low (hd : 0<d) (hs : d≤1) (hp : p∈smallSimplex)
    (t : Bool → Bool → Bool) (r : Bool) (b : ℝ) :
    (b^2-1/16)*d≤sharedHit d t p r b := by
  obtain ⟨h₁,h₂,_⟩ := travel_range hd hs hp t r
  have hb := mul_le_mul (show travel (mixedWidth d t p r) (branchRad d p r)-1≤1/4 by
    linarith only [h₂]) (ratio_mix hp r).2 (ratio_mix hp r).1.le (by norm_num)
  have he : 0≤fair (fun y => (mixedWidth d t p r y-branchRad d p r)^2) :=
    le_fair (fun _ => sq_nonneg _)
  rw [sharedHit,rayLoss,(branch_pos hs hp r).2]
  linarith only [he,mul_le_mul_of_nonneg_right hb hd.le,
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg b) hd.le)]

theorem lone_limits (hd : 0<d) (hs : d≤1) (hp : p∈smallSimplex)
    (t : Bool → Bool → Bool) (r : Bool) :
    0≤loneHit d t p r ∧ loneHit d t p r≤d/1000 := by
  refine ⟨le_fair (fun _ => sq_nonneg _),fair_le (fun y => ?_)⟩
  have h := cash_limits hd hs hp t r y
  have he := radius_gap hd hs hp r
  have hu := (sq_le_sq₀ (sub_nonneg.mpr h.2.2) (by positivity : 0≤d/36)).mpr
    (show 5-loneWidth d t p r y≤d/36 by linarith only [he.2,h.1,h.2.1])
  linarith only [hu,mul_le_of_le_one_left hd.le hs,hd]

end EqualRisk

section PeakRatios

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

theorem ratio_lower (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex)
    (he : offer T.gap (tieCount t) p=bestOffer T.gap (tieCount t)) (r : Bool) :
    3/10<sideRatio p r := by
  have hl := equal_profile T t hp he (some r)
  rw [offerProfile,←he] at hl
  have hb : ((1-sideRatio p r)^2-1/16)*T.gap≤wingHit T.gap t p r :=
    shared_low T.pos T.small hp t r _
  by_contra! hf
  have ha := (sq_le_sq₀ (by norm_num : (0:ℝ)≤7/10) (sub_nonneg.mpr (ratio_bounds hp r).2.le)).mpr
    (by linarith only [hf])
  linarith only [hl,hb,T.pos,mul_le_mul_of_nonneg_right ha T.pos.le,
    (lone_limits T.pos T.small hp t (!r)).1,offer_upper T.pos T.small (count_two t) hp]

theorem lone_smaller (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex)
    (he : offer T.gap (tieCount t) p=bestOffer T.gap (tieCount t)) (r : Bool) :
    loneHit T.gap t p r<midHit T.gap t p r := by
  have hb : (sideRatio p r^2-1/16)*T.gap≤midHit T.gap t p r :=
    shared_low T.pos T.small hp t r _
  have hu := (sq_le_sq₀ (by norm_num : (0:ℝ)≤3/10) (ratio_bounds hp r).1.le).mpr
    (ratio_lower T t hp he r).le
  linarith only [hb,mul_le_mul_of_nonneg_right hu T.pos.le,T.pos,(lone_limits T.pos T.small hp t r).2]

theorem ratio_upper (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex)
    (he : offer T.gap (tieCount t) p=bestOffer T.gap (tieCount t)) (r : Bool) :
    sideRatio p r<1/2 := by
  have h := (equal_profile T t hp he none).trans (equal_profile T t hp he (some r)).symm
  rw [offerProfile,fair_reindex _ r,offerProfile] at h
  have hu : midHit T.gap t p r<wingHit T.gap t p r := by
    linarith only [h,lone_smaller T t hp he (!r)]
  by_contra! hn
  have ha : (1-sideRatio p r)^2≤sideRatio p r^2 := by linarith only [hn]
  have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha T.pos.le)
    (zero_le_one.trans (travel_range T.pos T.small hp t r).1)
  unfold midHit wingHit sharedHit rayLoss at hu
  exact (not_lt_of_ge (add_le_add (add_le_add le_rfl hs) le_rfl)) hu

theorem wing_envelope {u : Facing J} {r : Bool} (ht : inWing T r u)
    (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (hr : sideRatio p r≤1/2) :
    socketBill u (mixedChair T t hp r)+socketBill u (loneChair T t hp (!r))≤
      wingHit T.gap t p r+loneHit T.gap t p (!r) := by
  obtain ⟨h₁,_,_⟩ := travel_range T.pos T.small hp t r
  have h₂ := (travel_range T.pos T.small hp t (!r)).2.2
  have he : 9*‖u.v-axisMix T p r‖^2+9*‖u.v-(T.edge r).v‖^2≤
      (1-sideRatio p r)^2*T.gap := by
    rw [axisMix,chord_interpolation,←T.chord r]
    have hh := wing_gain ht hr
    rw [norm_sub_rev (T.edge r).v T.mid.v] at hh
    linarith only [hh]
  have hh := mul_le_mul_of_nonneg_left he (zero_le_one.trans h₁)
  have ha := mul_le_mul_of_nonneg_right (h₂.trans h₁)
    (show 0≤9*‖u.v-(T.edge r).v‖^2 by positivity)
  rw [mixedChair,loneChair,axial_loss,axial_loss,Bool.not_not]
  unfold wingHit sharedHit rayLoss loneHit
  linarith only [ha,hh]

end PeakRatios

section VerdictPlan

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

abbrev claimTags (t : Bool → Bool → Bool) :=
  SignPair ⊕ {s : SignPair // t s.1 s.2=false}

theorem tags_formula (t : Bool → Bool → Bool) :
    Fintype.card (claimTags t)+tieCount t false+tieCount t true=8 := by
  have hh (S : Finset SignPair) : S.card=∑ _i∈S,(1:ℕ) := by simp
  unfold claimTags
  rw [Fintype.card_sum,
    Fintype.card_subtype,hh,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,tieCount]
  cases h₁ : t true true <;> cases h₂ : t true false <;>
    cases h₃ : t false true <;> cases h₄ : t false false <;>
    norm_num [SignPair,h₁,h₂,h₃,h₄]

def pairSeat (A B : Bool → Socket J) (j : SignPair) :=
  if j.1=j.2 then A j.1 else B j.1

def saveTag (t : Bool → Bool → Bool) (j : SignPair) (y : Bool) : claimTags t :=
  if j.1=j.2 then .inl (j.1,y)
  else if h : t j.1 y=false then .inr ⟨(j.1,y),h⟩ else .inl (j.1,y)

def readTag (t : Bool → Bool → Bool) (A B : Bool → Socket J) : claimTags t → Bool × Bool × ℝ
  | .inl s => (s.1,s.2,(A s.1).p s.2)
  | .inr ⟨s,_⟩ => (s.1,s.2,(B s.1).p s.2)

def rowPlan (t : Bool → Bool → Bool) (A B : Bool → Socket J) :
    BallTables J (Option Bool) SignPair (claimTags t) where
  slot := pairSeat A B
  pick := wingChoice
  last := saveTag t
  book := readTag t A B

theorem tag_recover {A B : Bool → Socket J} (h : follows t A B) (j : SignPair) (y : Bool) :
    readTag t A B (saveTag t j y)=(j.1,y,(pairSeat A B j).p y) := by
  by_cases he : j.1=j.2
  · simp only [saveTag,pairSeat,he,ite_true,readTag]
  cases ht : t j.1 y
  · simp only [saveTag,he,pairSeat,ht,ite_false,dite_true,readTag]
  simp [saveTag,he,pairSeat,ht,readTag,h j.1 y ht]

def peakPlan (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) :=
  rowPlan t (mixedChair T t hp) (loneChair T t hp)

theorem plan_valid (T : Triad J) (t : Bool → Bool → Bool) (hp : p∈smallSimplex) (m : Option Bool) :
    ballWired (peakPlan T t hp) m := by
  intro r
  refine ⟨?_,tag_recover (chair_links T t hp) (wingChoice m r)⟩
  simp only [laneSlot,peakPlan,rowPlan,pairSeat]
  split <;> rfl

theorem plan_charge {u : Facing J} {m : Option Bool} (h : triadCell T u m)
    (t : Bool → Bool → Bool) (hp : p∈smallSimplex)
    (he : offer T.gap (tieCount t) p=bestOffer T.gap (tieCount t)) :
    ballBill u (peakPlan T t hp) m≤bestOffer T.gap (tieCount t) := by
  cases m with
  | none =>
    rw [show u=T.mid from h,←equal_profile T t hp he none]
    simp only [ballBill,laneSlot,peakPlan,rowPlan,wingChoice,Option.getD_none,pairSeat,
      ↓reduceIte,chair_middle,offerProfile,le_refl]
  | some r =>
    rw [←equal_profile T t hp he (some r),offerProfile,ballBill,fair_reindex _ r]
    simp only [laneSlot,peakPlan,rowPlan,wingChoice,Option.getD_some,pairSeat,
      ↓reduceIte,Bool.not_eq_self]
    exact div_le_div_of_nonneg_right
      (wing_envelope (T:=T) (r:=r) h t hp (ratio_upper T t hp he r).le) (by norm_num)

end VerdictPlan

section AllTriad

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

theorem simple_pattern {online : Bool} {W : List I → Facing J}
    (h : onWings online W T) (t : Bool → Bool → Bool) :
    bladeFits online W (Option Bool) SignPair (claimTags t) (bestOffer T.gap (tieCount t)) := by
  obtain ⟨p,hp,he,_⟩ := offer_peak T.gap (tieCount t)
  obtain ⟨f,hf,hu⟩ := h
  apply deploy_balls
  exact ⟨f,peakPlan T t hp,hf,fun w =>
    ⟨plan_valid T t hp _,plan_charge (hu w) t hp he⟩⟩

theorem verdict_achieved [Fintype M] [Fintype K] [Fintype L] {online : Bool}
    {W : List I → Facing J} (h : onWings online W T)
    (hm : 3≤Fintype.card M) (hk : 4≤Fintype.card K) (hl : 4≤Fintype.card L) :
    bladeFits online W M K L (verdict T.gap (Fintype.card L)) := by
  let t := patternFor (quota (Fintype.card L))
  have he : tieCount t=quota (Fintype.card L) := count_ok (quota_ok hl)
  have ha : Fintype.card (claimTags t)≤Fintype.card L := by
    have h₁ := tags_formula t
    rw [he,add_assoc,quota_bills] at h₁
    omega
  have hu := simple_pattern h t
  rw [he] at hu
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option Bool)≤Fintype.card M by simpa using hm)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card SignPair≤Fintype.card K by simpa [SignPair] using hk)
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le ha
  rw [←seen_budgets]
  exact fog_extend i j l ((seen_budgets _ _ _ _ _ _).mpr hu)

theorem triad_all_outputs [Fintype M] [Fintype K] [Fintype L] {online : Bool}
    {W : List I → Facing J} (hT : containsTriad W T) (h : onWings online W T)
    (hm : 3≤Fintype.card M) (hk : Fintype.card K=4) (hl : 4≤Fintype.card L) (E : ℝ) :
    bladeFits online W M K L E ↔ verdict T.gap (Fintype.card L)≤E :=
  ⟨verdict_needed hT hk.le hl,vector_budget_mono (verdict_achieved h hm hk.ge hl)⟩

theorem bands_all [Fintype M] [Fintype K] [Fintype L] (online : Bool)
    (hm : 3≤Fintype.card M) (hk : Fintype.card K=4) (hl : 4≤Fintype.card L) (E : ℝ) :
    bladeFits online bands M K L E ↔ verdict (36/65) (Fintype.card L)≤E :=
  triad_all_outputs bands_hit (bands_on online) hm hk hl E

theorem band_values :
    verdict (36/65) 4=quoteFee (36/65) ∧ verdict (36/65) 8=switchFloor (36/65) := by
  have ha (E : ℝ) := bands_all (M:=Option Bool) (K:=SignPair) (L:=SignPair)
    true (by simp) (by norm_num [SignPair]) (by norm_num [SignPair]) E
  have hb (E : ℝ) := bands_all (M:=Option Bool) (K:=SignPair) (L:=SignPair × Bool)
    true (by simp) (by norm_num [SignPair]) (by norm_num [SignPair]) E
  have hc (E : ℝ) := (ha E).symm.trans (bands_exact true E).2
  have hd (E : ℝ) := (hb E).symm.trans (bands_exact true E).1
  rw [show Fintype.card SignPair=4 by norm_num [SignPair]] at hc
  rw [show Fintype.card (SignPair × Bool)=8 by norm_num [SignPair]] at hd
  exact ⟨le_antisymm ((hc _).mpr le_rfl) ((hc _).mp le_rfl),
    le_antisymm ((hd _).mpr le_rfl) ((hd _).mp le_rfl)⟩

theorem band_strict {l : ℕ} (h : l<8) :
    verdict (36/65) (l+1)<verdict (36/65) l :=
  verdict_strict (by norm_num) (by norm_num) h

end AllTriad

end Feedback

#print axioms Feedback.ray_positive
#print axioms Feedback.axial_loss
#print axioms Feedback.axis_matches
#print axioms Feedback.aim_middle
#print axioms Feedback.aim_corner
#print axioms Feedback.tie_between
#print axioms Feedback.cash_limits
#print axioms Feedback.mixed_align
#print axioms Feedback.lone_align
#print axioms Feedback.chair_links
#print axioms Feedback.tie_paid
#print axioms Feedback.linked_paid
#print axioms Feedback.chair_middle
#print axioms Feedback.chair_outer
#print axioms Feedback.chair_single
#print axioms Feedback.chair_profile
#print axioms Feedback.mix_weighted
#print axioms Feedback.pay_hit
#print axioms Feedback.profile_equal
#print axioms Feedback.profile_floor
#print axioms Feedback.width_cont
#print axioms Feedback.mixed_cont
#print axioms Feedback.lone_cont
#print axioms Feedback.shared_cont
#print axioms Feedback.profile_cont
#print axioms Feedback.increase_zero
#print axioms Feedback.increase_mean
#print axioms Feedback.increase_tends
#print axioms Feedback.increase_valid
#print axioms Feedback.optimal_profile
#print axioms Feedback.equality_cases
#print axioms Feedback.equal_profile
#print axioms Feedback.travel_range
#print axioms Feedback.shared_low
#print axioms Feedback.lone_limits
#print axioms Feedback.ratio_lower
#print axioms Feedback.lone_smaller
#print axioms Feedback.ratio_upper
#print axioms Feedback.wing_envelope
#print axioms Feedback.tags_formula
#print axioms Feedback.tag_recover
#print axioms Feedback.plan_valid
#print axioms Feedback.plan_charge
#print axioms Feedback.simple_pattern
#print axioms Feedback.verdict_achieved
#print axioms Feedback.triad_all_outputs
#print axioms Feedback.bands_all
#print axioms Feedback.band_values
#print axioms Feedback.band_strict

import TwoSynthesis

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section WeightsThree

/-- The two endpoint weights determine the third. The positive margin is
only to remove vanishing denominators. Every optimum below is interior. -/
def centerMass (p : Bool → ℝ) := 1-p false-p true

def twoMass (p : Bool → ℝ) (r : Bool) := 1-p (!r)

def sideRatio (p : Bool → ℝ) (r : Bool) := p r/twoMass p r

def smallSimplex : Set (Bool → ℝ) :=
  {p | (∀ r,1/100≤p r) ∧ 1/100≤centerMass p}

def fullBid (p : Bool → ℝ) := (∀ r,1/100<p r) ∧ 1/100<centerMass p

def validTie (N : Bool → ℕ) := ∀ r,N r≤2

variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}

theorem two_mass (p : Bool → ℝ) (r : Bool) :
    twoMass p r=centerMass p+p r := by
  cases r <;> simp [twoMass,centerMass]
  ring

theorem mass_left (hp : p∈smallSimplex) (r : Bool) : 0<p r :=
  lt_of_lt_of_le (by norm_num) (hp.1 r)

theorem mass_middle (hp : p∈smallSimplex) : 0<centerMass p :=
  lt_of_lt_of_le (by norm_num) hp.2

theorem mass_pair (hp : p∈smallSimplex) (r : Bool) : 0<twoMass p r := by
  rw [two_mass]
  exact add_pos (mass_middle hp) (mass_left hp r)

theorem mass_less (hp : p∈smallSimplex) (r : Bool) : p r<1 := by
  have h := mass_pair hp (!r)
  rw [twoMass,Bool.not_not] at h
  linarith only [h]

theorem pair_less (hp : p∈smallSimplex) (r : Bool) : twoMass p r<1 :=
  sub_lt_self _ (mass_left hp _)

theorem ratio_bounds (hp : p∈smallSimplex) (r : Bool) :
    0<sideRatio p r ∧ sideRatio p r<1 := by
  rw [sideRatio,div_lt_iff₀ (mass_pair hp r),one_mul]
  exact ⟨div_pos (mass_left hp r) (mass_pair hp r),
    by rw [two_mass];exact lt_add_of_pos_left _ (mass_middle hp)⟩

theorem ratio_cancel (hp : p∈smallSimplex) (r : Bool) :
    twoMass p r*sideRatio p r=p r := mul_div_cancel₀ _ (mass_pair hp r).ne'

theorem ratio_center (hp : p∈smallSimplex) (r : Bool) :
    twoMass p r*(1-sideRatio p r)=centerMass p := by
  rw [mul_sub,mul_one,ratio_cancel hp,two_mass,add_sub_cancel_right]

theorem flat_third : (fun _ => 1/3)∈smallSimplex := by
  norm_num [smallSimplex,centerMass]

theorem tie_fraction (hn : validTie N) (r : Bool) : (N r:ℝ)/2≤1 := by
  have h : (N r:ℝ)≤2 := by exact_mod_cast hn r
  linarith only [h]

theorem compact_weights : IsCompact smallSimplex := by
  have h : IsClosed smallSimplex := by
    have hc : Continuous centerMass := by unfold centerMass;fun_prop
    simp only [smallSimplex,Bool.forall_bool]
    exact ((isClosed_le continuous_const (continuous_apply false)).inter
      (isClosed_le continuous_const (continuous_apply true))).inter (isClosed_le continuous_const hc)
  apply (isCompact_Icc (a:=(0:Bool → ℝ)) (b:=1)).of_isClosed_subset h
  exact fun p hp => ⟨fun r => (mass_left hp r).le,fun r => (mass_less hp r).le⟩

end WeightsThree

section ChordFees

def branchRad (d : ℝ) (p : Bool → ℝ) (r : Bool) := chordRadius d (sideRatio p r)

def baseLine (p : Bool → ℝ) (r : Bool) :=
  twoMass p r*(sideRatio p r*(1-sideRatio p r))

def sharedTax (d : ℝ) (p : Bool → ℝ) (r : Bool) :=
  twoMass p r*p (!r)*(5-branchRad d p r)^2

def sharedPrice (d : ℝ) (N : Bool → ℕ) (p : Bool → ℝ) (r : Bool) :=
  baseLine p r*d+(N r:ℝ)/2*sharedTax d p r

def offer (d : ℝ) (N : Bool → ℕ) (p : Bool → ℝ) := fair (sharedPrice d N p)

variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}

theorem ratio_mix (hp : p∈smallSimplex) (r : Bool) :
    0<sideRatio p r*(1-sideRatio p r) ∧ sideRatio p r*(1-sideRatio p r)≤1/4 :=
  ⟨mul_pos (ratio_bounds hp r).1 (sub_pos.mpr (ratio_bounds hp r).2),
    by linarith only [sq_nonneg (sideRatio p r-1/2)]⟩

theorem branch_pos (hs : d≤1) (hp : p∈smallSimplex) (r : Bool) :
    4≤branchRad d p r ∧ branchRad d p r^2=25-sideRatio p r*(1-sideRatio p r)*d := by
  have he : sideRatio p r*(1-sideRatio p r)*d≤1/4 :=
    (mul_le_of_le_one_right (ratio_mix hp r).1.le hs).trans (ratio_mix hp r).2
  have hh : 0≤25-sideRatio p r*(1-sideRatio p r)*d := by linarith only [he]
  unfold branchRad chordRadius
  rw [←sq_le_sq₀ (by norm_num : (0:ℝ)≤4) (sqrt_nonneg _),sq_sqrt hh]
  exact ⟨by linarith only [he],rfl⟩

theorem radius_gap (hd : 0<d) (hs : d≤1) (hp : p∈smallSimplex) (r : Bool) :
    0<5-branchRad d p r ∧ 5-branchRad d p r≤d/36 := by
  obtain ⟨ha,hb⟩ := branch_pos hs hp r
  have hh : 0<5-branchRad d p r := by
    by_contra! hn
    linarith only [hb,mul_pos (ratio_mix hp r).1 hd,
      (sq_le_sq₀ (by norm_num : (0:ℝ)≤5) (by linarith only [ha] : 0≤branchRad d p r)).mpr
        (by linarith only [hn])]
  refine ⟨hh,?_⟩
  linarith only [hb,mul_le_mul_of_nonneg_right (ratio_mix hp r).2 hd.le,
    mul_nonneg (sub_nonneg.mpr ha) hh.le]

theorem tax_bounds (hd : 0<d) (hs : d≤1) (hp : p∈smallSimplex) (r : Bool) :
    0<sharedTax d p r ∧ sharedTax d p r≤d/1000 := by
  have h := radius_gap hd hs hp r
  unfold sharedTax
  have ha := mul_le_mul (pair_less hp r).le (mass_less hp (!r)).le
    (mass_left hp (!r)).le zero_le_one
  refine ⟨mul_pos (mul_pos (mass_pair hp r) (mass_left hp _)) (sq_pos_of_pos h.1),?_⟩
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (5-branchRad d p r)),
    (sq_le_sq₀ h.1.le (by positivity)).mpr h.2,mul_le_of_le_one_left hd.le hs,hd]

theorem simple_price (hd : 0<d) (hs : d≤1) (hn : validTie N) (hp : p∈smallSimplex) (r : Bool) :
    baseLine p r*d≤sharedPrice d N p r ∧ sharedPrice d N p r≤(baseLine p r+1/1000)*d := by
  have he := tax_bounds hd hs hp r
  unfold sharedPrice
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) he.1.le)
  linarith only [mul_le_mul (tie_fraction hn r) he.2 he.1.le zero_le_one]

end ChordFees

section OfferPeak

variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}

theorem line_bound (hp : p∈smallSimplex) (r : Bool) (t : ℝ) :
    baseLine p r≤centerMass p*t^2+p r*(1-t)^2 := by
  have he := mul_nonneg (mass_pair hp r).le (sq_nonneg (sideRatio p r-t))
  unfold baseLine
  conv_rhs =>
    rw [←ratio_center hp r,←ratio_cancel hp r]
  linarith only [he]

theorem pair_bound (hp : p∈smallSimplex) (r : Bool) :
    baseLine p r≤1/4 := by
  unfold baseLine
  exact (mul_le_of_le_one_left (ratio_mix hp r).1.le (pair_less hp r).le).trans
    (ratio_mix hp r).2

theorem offer_upper (hd : 0<d) (hs : d≤1) (hn : validTie N) (hp : p∈smallSimplex) :
    offer d N p≤d/5 := by
  have he (r : Bool) := mul_le_mul_of_nonneg_right (line_bound hp r (2/5)) hd.le
  have hm := mul_pos (mass_middle hp) hd
  unfold centerMass at he hm
  rw [offer,fair]
  linarith only [(simple_price hd hs hn hp false).2,(simple_price hd hs hn hp true).2,
    he false,he true,hm,hd]

theorem uniform_offer (hd : 0<d) (hs : d≤1) (hn : validTie N) :
    d/6≤offer d N (fun _ => 1/3) := by
  have he (r : Bool) : d/6≤sharedPrice d N (fun _ => 1/3) r := by
    apply le_trans _ (simple_price hd hs hn flat_third r).1
    norm_num [baseLine,sideRatio,twoMass]
    linarith only
  exact le_fair he

theorem offer_interior (hd : 0<d) (hs : d≤1) (hn : validTie N)
    (hp : p∈smallSimplex) (hm : d/6≤offer d N p) : fullBid p := by
  constructor
  · intro r
    rw [offer,fair_reindex _ r] at hm
    by_contra! he
    linarith only [mul_le_mul_of_nonneg_right (line_bound hp r 0) hd.le,
      mul_le_mul_of_nonneg_right (pair_bound hp (!r)) hd.le,
      mul_le_mul_of_nonneg_right he hd.le,hm,(simple_price hd hs hn hp r).2,
      (simple_price hd hs hn hp (!r)).2,hd]
  rw [offer,fair] at hm
  by_contra! he
  linarith only [mul_le_mul_of_nonneg_right (line_bound hp true 1) hd.le,
    mul_le_mul_of_nonneg_right (line_bound hp false 1) hd.le,
    mul_le_mul_of_nonneg_right he hd.le,hm,(simple_price hd hs hn hp false).2,
    (simple_price hd hs hn hp true).2,hd]

theorem ratio_cont (hp : p∈smallSimplex) (r : Bool) :
    ContinuousAt (fun q => sideRatio q r) p := by
  exact (continuous_apply r).continuousAt.div
    (show ContinuousAt (fun q => twoMass q r) p from continuousAt_const.sub (continuous_apply (!r)).continuousAt)
    (mass_pair hp r).ne'

theorem branch_cont (d : ℝ) (hp : p∈smallSimplex) (r : Bool) :
    ContinuousAt (fun q => branchRad d q r) p := by
  have hh := ratio_cont hp r
  unfold branchRad chordRadius
  fun_prop

theorem offer_cont (d : ℝ) (N : Bool → ℕ) :
    ContinuousOn (offer d N) smallSimplex := by
  intro p hp
  have he (r : Bool) : ContinuousAt (fun q => sharedPrice d N q r) p := by
    have hh := ratio_cont hp r
    have hu := branch_cont d hp r
    have hv : ContinuousAt (fun q => q (!r)) p := (continuous_apply _).continuousAt
    have hg : ContinuousAt (fun q => twoMass q r) p := continuousAt_const.sub hv
    exact ((hg.mul (hh.mul (continuousAt_const.sub hh))).mul continuousAt_const).add
      (continuousAt_const.mul ((hg.mul hv).mul ((continuousAt_const.sub hu).pow 2)))
  exact ((he false).add (he true)).div_const 2 |>.continuousWithinAt

def bestOffer (d : ℝ) (N : Bool → ℕ) := sSup (offer d N '' smallSimplex)

theorem offer_peak (d : ℝ) (N : Bool → ℕ) :
    ∃ p∈smallSimplex,offer d N p=bestOffer d N ∧
      ∀ q∈smallSimplex,offer d N q≤bestOffer d N := by
  obtain ⟨p,hp,h⟩ := compact_weights.exists_isMaxOn ⟨_,flat_third⟩ (offer_cont d N)
  have he : IsGreatest (offer d N '' smallSimplex) (offer d N p) := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact h hq
  refine ⟨p,hp,he.csSup_eq.symm,fun q hq => ?_⟩
  rw [bestOffer,he.csSup_eq]
  exact h hq

theorem offer_below (d : ℝ) (N : Bool → ℕ) (hp : p∈smallSimplex) :
    offer d N p≤bestOffer d N := by
  obtain ⟨_,_,_,h⟩ := offer_peak d N
  exact h _ hp

end OfferPeak

section TiePattern

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

def tieCount (t : Bool → Bool → Bool) (r : Bool) : ℕ :=
  (if t r false then 1 else 0)+(if t r true then 1 else 0)

def patternFor (N : Bool → ℕ) (r y : Bool) : Bool :=
  if y then decide (2≤N r) else decide (1≤N r)

def follows (t : Bool → Bool → Bool) (A B : Bool → Socket J) :=
  ∀ r y,t r y=true → (A r).p y=(B r).p y

def activeTies (A B : Bool → Socket J) (r y : Bool) :=
  decide ((A r).p y=(B r).p y)

theorem count_two (t : Bool → Bool → Bool) : validTie (tieCount t) := by
  intro r
  unfold tieCount
  split <;> split <;> decide

theorem count_ok (hn : validTie N) : tieCount (patternFor N)=N := by
  funext r
  have hh := hn r
  simp only [tieCount,patternFor,Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq]
  split <;> split <;> omega

theorem mean_pattern (t : Bool → Bool → Bool) (r : Bool) (a b : ℝ) :
    fair (fun y => if t r y then a else b)=
      b+(tieCount t r:ℝ)/2*(a-b) := by
  cases h₁ : t r false <;> cases h₂ : t r true <;>
    norm_num [fair,tieCount,h₁,h₂] <;> ring

theorem tied_law (A B : Bool → Socket J) : follows (activeTies A B) A B := by
  intro r y he
  exact of_decide_eq_true he

theorem count_active (A B : Bool → Socket J) :
    Fintype.card (tiedSides (tupleAmp A) (tupleAmp B))=
      tieCount (activeTies A B) false+tieCount (activeTies A B) true := by
  unfold tiedSides
  rw [Fintype.card_subtype]
  have hh (S : Finset SignPair) : S.card=∑ _i∈S,(1:ℕ) := by simp
  rw [hh,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,tupleAmp,activeTies,tieCount,decide_eq_true_eq]
  exact (add_comm _ _).trans (congrArg₂ (·+·) (add_comm _ _) (add_comm _ _))

theorem triad_count [Fintype L] {B : BallTables J M K L} {m : Option Bool → M}
    {E : ℝ} (h : runsTriad T B m E) (e : Bool → Bool) :
    let N := tieCount (activeTies (centralSlot B m) (singleSlot B m e))
    8≤Fintype.card L+N false+N true := by
  have hc := side_count B.book (fun s => B.last (B.pick (m none) s.1) s.2)
    (fun s => B.last (B.pick (m (some (e (!s.1)))) s.1) s.2)
    (tupleAmp (centralSlot B m)) (tupleAmp (singleSlot B m e))
    (fun s => ((h none).1 s.1).2 s.2)
    (fun s => ((h _).1 s.1).2 s.2)
  rw [count_active,←add_assoc] at hc
  exact hc

end TiePattern

section OfferCost

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

def threeCost (T : Triad J) (e : Bool → Bool) (A B : Bool → Socket J) :
    Option Bool → ℝ
  | none => fair (fun r => socketBill T.mid (A r))
  | some r => (socketBill (T.edge (e r)) (A r)+socketBill (T.edge (e r)) (B (!r)))/2

def averageThree (p : Bool → ℝ) (f : Option Bool → ℝ) :=
  centerMass p*f none+p false*f (some false)+p true*f (some true)

def payOne (T : Triad J) (e : Bool → Bool) (A B : Bool → Socket J) (p : Bool → ℝ) (r : Bool) :=
  centerMass p*socketBill T.mid (A r)+p r*socketBill (T.edge (e r)) (A r)
    +p (!r)*socketBill (T.edge (e (!r))) (B r)

theorem split_three (T : Triad J) (e : Bool → Bool) (A B : Bool → Socket J) (p : Bool → ℝ) :
    averageThree p (threeCost T e A B)=fair (payOne T e A B p) := by
  simp only [fair,averageThree,threeCost,payOne,Bool.not_false,Bool.not_true]
  ring

theorem average_upper (hp : p∈smallSimplex) {f : Option Bool → ℝ} {E : ℝ}
    (h : ∀ i,f i≤E) : averageThree p f≤E := by
  have hm := mul_le_mul_of_nonneg_left (h none) (mass_middle hp).le
  unfold averageThree centerMass
  unfold centerMass at hm
  linarith only [hm,mul_le_mul_of_nonneg_left (h (some false)) (mass_left hp false).le,
    mul_le_mul_of_nonneg_left (h (some true)) (mass_left hp true).le]

theorem tie_tax (d : ℝ) (hp : p∈smallSimplex) (r : Bool) (a b : ℝ) (v : Bool)
    (h : v=true → a=b) :
    (if v then sharedTax d p r else 0)≤twoMass p r*(a-branchRad d p r)^2+p (!r)*(b-5)^2 := by
  cases v
  · exact add_nonneg (mul_nonneg (mass_pair hp r).le (sq_nonneg _))
      (mul_nonneg (mass_left hp _).le (sq_nonneg _))
  rw [h rfl,ite_eq_left rfl,sharedTax,twoMass]
  linarith only [sq_nonneg (b-((1-p (!r))*branchRad d p r+p (!r)*5))]

theorem linked_credit {A B : Bool → Socket J} (h : follows t A B)
    (d : ℝ) (hp : p∈smallSimplex) (r : Bool) :
    (tieCount t r:ℝ)/2*sharedTax d p r≤
      twoMass p r*chordPenalty (A r) (branchRad d p r)+p (!r)*chordPenalty (B r) 5 := by
  have he := fair_mono (g:=fun y => twoMass p r*((A r).p y-branchRad d p r)^2+
    p (!r)*((B r).p y-5)^2) (fun y => tie_tax d hp r _ _ (t r y) (h r y))
  rw [mean_pattern,sub_zero,zero_add] at he
  rw [fair] at he
  simp only [chordPenalty,fair]
  linarith only [he]

theorem lane_floor {A B : Bool → Socket J} (h : follows t A B)
    (T : Triad J) (e : Bool → Bool) (hp : p∈smallSimplex) (r : Bool) :
    sharedPrice T.gap (tieCount t) p r≤payOne T e A B p r := by
  have he := mul_le_mul_of_nonneg_left (paired_chord_lower T (e r) (sideRatio p r) (A r))
    (mass_pair hp r).le
  rw [mul_add,mul_add,←mul_assoc (twoMass p r) (1-sideRatio p r),
    ←mul_assoc (twoMass p r) (sideRatio p r),ratio_center hp,ratio_cancel hp] at he
  have hu := linked_credit h T.gap hp r
  unfold branchRad at hu
  unfold sharedPrice baseLine payOne
  linarith only [he,hu,mul_le_mul_of_nonneg_left
    (single_chord_lower (T.edge (e (!r))) (B r)) (mass_left hp (!r)).le]

theorem cost_floor {A B : Bool → Socket J} (h : follows t A B)
    (T : Triad J) (e : Bool → Bool) (hp : p∈smallSimplex) :
    offer T.gap (tieCount t) p≤averageThree p (threeCost T e A B) := by
  rw [split_three]
  exact fair_mono (lane_floor h T e hp)

end OfferCost

section BalancedTie

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

def quota (l : ℕ) (r : Bool) := if r then (8-l)/2 else (8-l+1)/2

def verdict (d : ℝ) (l : ℕ) := bestOffer d (quota l)

theorem quota_ok {l : ℕ} (hl : 4≤l) : validTie (quota l) := by
  intro r
  unfold quota
  split <;> omega

theorem quota_bills (l : ℕ) :
    quota l false+quota l true=8-l := by
  simp only [quota,Bool.false_eq_true,ite_false,ite_true]
  omega

theorem quota_reduction {l : ℕ} (h : 8≤l+N false+N true)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    (quota l false:ℝ)*x+(quota l true:ℝ)*y≤
      max ((N false:ℝ)*x+(N true:ℝ)*y) ((N false:ℝ)*y+(N true:ℝ)*x) := by
  have he : (quota l false:ℝ)+(quota l true:ℝ)≤(N false:ℝ)+(N true:ℝ) := by
    exact_mod_cast (show quota l false+quota l true≤N false+N true by rw [quota_bills];omega)
  have hm (r : Bool) : (quota l r:ℝ)≤N false ∨ (quota l r:ℝ)≤N true := by
    exact_mod_cast (show quota l r≤N false ∨ quota l r≤N true by unfold quota;split <;> omega)
  rcases le_total x y with ha|ha
  · rcases hm true with hg|hg
    · exact le_max_of_le_right (by linarith only [mul_le_mul_of_nonneg_right he hx,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr ha)])
    exact le_max_of_le_left (by linarith only [mul_le_mul_of_nonneg_right he hx,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr ha)])
  rcases hm false with hg|hg
  · exact le_max_of_le_left (by linarith only [mul_le_mul_of_nonneg_right he hy,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr ha)])
  exact le_max_of_le_right (by linarith only [mul_le_mul_of_nonneg_right he hy,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr ha)])

def turnBid (p : Bool → ℝ) (r : Bool) := p (!r)

theorem turn_ok (hp : p∈smallSimplex) : turnBid p∈smallSimplex := by
  refine ⟨fun r => hp.1 _,?_⟩
  have h := hp.2
  simp only [centerMass,turnBid,Bool.not_false,Bool.not_true] at h ⊢
  linarith only [h]

theorem verdict_lower (hd : 0<d) (hs : d≤1) {l : ℕ}
    (h : 8≤l+N false+N true) {E : ℝ}
    (hb : ∀ p∈smallSimplex,offer d N p≤E) : verdict d l≤E := by
  obtain ⟨p,hp,he,_⟩ := offer_peak d (quota l)
  rw [verdict,←he]
  have ho := hb _ hp
  have hu := hb _ (turn_ok hp)
  have hc := quota_reduction h (tax_bounds hd hs hp false).1.le (tax_bounds hd hs hp true).1.le
  have h₁ (r : Bool) : baseLine (turnBid p) r=baseLine p (!r) := rfl
  have h₂ (r : Bool) : sharedTax d (turnBid p) r=sharedTax d p (!r) := rfl
  simp only [offer,fair,sharedPrice,h₁,h₂,Bool.not_true,Bool.not_false] at hu
  simp only [offer,fair,sharedPrice] at ho ⊢
  rcases max_choice ((N false:ℝ)*sharedTax d p false+(N true:ℝ)*sharedTax d p true)
    ((N false:ℝ)*sharedTax d p true+(N true:ℝ)*sharedTax d p false) with hh|hh
  · rw [hh] at hc
    linarith only [hc,ho]
  rw [hh] at hc
  linarith only [hc,hu]

end BalancedTie

section Verdict

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {d : ℝ} {p : Bool → ℝ} {N : Bool → ℕ}
variable {t : Bool → Bool → Bool} {T : Triad J}

theorem verdict_ceiling (hd : 0<d) (hs : d≤1) {l : ℕ} (hl : 4≤l) : verdict d l≤d/5 := by
  obtain ⟨p,hp,he,_⟩ := offer_peak d (quota l)
  rw [verdict,←he]
  exact offer_upper hd hs (quota_ok hl) hp

theorem verdict_needed [Fintype K] [Fintype L] {W : List I → Facing J}
    {online : Bool} {E : ℝ} (hT : containsTriad W T) (hk : Fintype.card K≤4)
    (hl : 4≤Fintype.card L) (h : bladeFits online W M K L E) :
    verdict T.gap (Fintype.card L)≤E := by
  by_cases he : E<T.gap/4
  · obtain ⟨B,m,hb⟩ := triad_extract hT he h
    obtain ⟨e,_,hp⟩ := forced_switch hb he hk
    apply verdict_lower T.pos T.small (triad_count hb e)
    intro p hh
    refine (cost_floor (tied_law _ _) T e hh).trans (average_upper hh ?_)
    rintro (_|r)
    · exact (hb none).2
    have hu := (hb (some (e r))).2
    rw [triPoint,ballBill,fair_reindex _ r] at hu
    rw [threeCost,centralSlot,singleSlot,Bool.not_not,laneSlot,hp]
    exact hu
  linarith only [verdict_ceiling T.pos T.small hl,T.pos,he]

theorem verdict_strict (hd : 0<d) (hs : d≤1) {l : ℕ} (hl : l<8) :
    verdict d (l+1)<verdict d l := by
  obtain ⟨p,hp,he,_⟩ := offer_peak d (quota (l+1))
  rw [verdict,verdict,←he]
  apply lt_of_lt_of_le _ (offer_below _ _ hp)
  have hg := (tax_bounds hd hs hp false).1
  have hh := (tax_bounds hd hs hp true).1
  have h₁ (r : Bool) : (quota (l+1) r:ℝ)≤(quota l r:ℝ) := by
    exact_mod_cast (show quota (l+1) r≤quota l r by unfold quota;split <;> omega)
  have h₂ : quota (l+1) true<quota l true ∨ quota (l+1) false<quota l false := by
    have ha := quota_bills l
    have hb := quota_bills (l+1)
    omega
  simp only [offer,fair,sharedPrice]
  rcases h₂ with ha|ha
  · have hb : (quota (l+1) true:ℝ)<(quota l true:ℝ) := by exact_mod_cast ha
    linarith only [mul_lt_mul_of_pos_right hb hh,mul_le_mul_of_nonneg_right (h₁ false) hg.le]
  have hb : (quota (l+1) false:ℝ)<(quota l false:ℝ) := by exact_mod_cast ha
  linarith only [mul_lt_mul_of_pos_right hb hg,mul_le_mul_of_nonneg_right (h₁ true) hh.le]

end Verdict

end Feedback

#print axioms Feedback.two_mass
#print axioms Feedback.mass_left
#print axioms Feedback.mass_middle
#print axioms Feedback.mass_pair
#print axioms Feedback.mass_less
#print axioms Feedback.pair_less
#print axioms Feedback.ratio_bounds
#print axioms Feedback.ratio_cancel
#print axioms Feedback.ratio_center
#print axioms Feedback.flat_third
#print axioms Feedback.tie_fraction
#print axioms Feedback.compact_weights
#print axioms Feedback.ratio_mix
#print axioms Feedback.branch_pos
#print axioms Feedback.radius_gap
#print axioms Feedback.tax_bounds
#print axioms Feedback.simple_price
#print axioms Feedback.line_bound
#print axioms Feedback.pair_bound
#print axioms Feedback.offer_upper
#print axioms Feedback.uniform_offer
#print axioms Feedback.offer_interior
#print axioms Feedback.ratio_cont
#print axioms Feedback.branch_cont
#print axioms Feedback.offer_cont
#print axioms Feedback.offer_peak
#print axioms Feedback.offer_below
#print axioms Feedback.count_two
#print axioms Feedback.count_ok
#print axioms Feedback.mean_pattern
#print axioms Feedback.tied_law
#print axioms Feedback.count_active
#print axioms Feedback.triad_count
#print axioms Feedback.split_three
#print axioms Feedback.average_upper
#print axioms Feedback.tie_tax
#print axioms Feedback.linked_credit
#print axioms Feedback.lane_floor
#print axioms Feedback.cost_floor
#print axioms Feedback.quota_ok
#print axioms Feedback.quota_bills
#print axioms Feedback.quota_reduction
#print axioms Feedback.turn_ok
#print axioms Feedback.verdict_lower
#print axioms Feedback.verdict_ceiling
#print axioms Feedback.verdict_needed
#print axioms Feedback.verdict_strict

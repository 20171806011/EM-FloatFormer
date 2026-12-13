import TwoTriad

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section TriadWings

variable {J : Type} [Fintype J]
variable {I M K L : Type}

def inWing (T : Triad J) (r : Bool) (t : Facing J) :=
  3*‖t.v-(T.edge r).v‖^2+‖t.v-T.mid.v‖^2≤‖(T.edge r).v-T.mid.v‖^2

def triadCell (T : Triad J) (t : Facing J) : Option Bool → Prop
  | none => t=T.mid
  | some r => inWing T r t

def onWings (online : Bool) (W : List I → Facing J) (T : Triad J) :=
  ∃ f : List I → Option Bool,writes online f ∧ ∀ w,triadCell T (W w) (f w)

def wingChoice (m : Option Bool) (r : Bool) : SignPair := (r,m.getD r)

def wingPoint (T : Triad J) (a : ℝ) (j : SignPair) :=
  if j.1=j.2 then chordBlend T.mid.v (T.edge j.2).v a else (T.edge j.2).v

def wingPartners (T : Triad J) : Partners J (Option Bool) SignPair :=
  ⟨wingPoint T switchShare,Prod.fst,wingChoice⟩

theorem chord_interpolation (t u v : Plane J) (a : ℝ) :
    ‖t-chordBlend u v a‖^2=
      (1-a)*‖t-u‖^2+a*‖t-v‖^2-a*(1-a)*‖u-v‖^2 := by
  rw [norm_sub_sq_real,chordBlend_square]
  simp only [chordBlend,inner_add_right,real_inner_smul_right]
  rw [norm_sub_sq_real t u,norm_sub_sq_real t v]
  ring

theorem chord_first (T : Triad J) (e : Bool) :
    9*‖T.mid.v-chordBlend T.mid.v (T.edge e).v switchShare‖^2=switchFloor T.gap := by
  rw [chord_interpolation,sub_self,norm_zero,switchFloor,←T.chord e]
  ring

theorem chord_last (T : Triad J) (e : Bool) :
    9*‖(T.edge e).v-chordBlend T.mid.v (T.edge e).v switchShare‖^2=2*switchFloor T.gap := by
  rw [chord_interpolation,sub_self,norm_zero,norm_sub_rev (T.edge e).v T.mid.v]
  rw [switchFloor,←T.chord e]
  linarith only [congrArg (fun x => x*‖T.mid.v-(T.edge e).v‖^2) switch_relation]

theorem wing_gain {T : Triad J} {r : Bool} {t : Facing J} (h : inWing T r t)
    {a : ℝ} (ha : a≤1/2) :
    (1-a)*‖t.v-T.mid.v‖^2+(1+a)*‖t.v-(T.edge r).v‖^2≤
      (1-a)*‖(T.edge r).v-T.mid.v‖^2 := by
  linarith only [mul_le_mul_of_nonneg_left h (show 0≤1-a by linarith only [ha]),
    mul_le_mul_of_nonneg_right ha (sq_nonneg ‖t.v-(T.edge r).v‖)]

theorem wing_cost {T : Triad J} {r : Bool} {t : Facing J} (h : inWing T r t) :
    splitBill t (wingPartners T) (some r)≤switchFloor T.gap := by
  rw [splitBill,fair_reindex _ r]
  simp only [wingPartners,wingChoice,Option.getD_some,wingPoint,↓reduceIte,
    Bool.not_eq_self]
  rw [chord_interpolation]
  have he := chord_last T r
  rw [chord_interpolation,sub_self,norm_zero] at he
  linarith only [wing_gain h (show switchShare≤1/2 by linarith only [switch_range.2]),he]

theorem wings_achieve {T : Triad J} {online : Bool} {W : List I → Facing J}
    (h : onWings online W T) :
    bladeFits online W (Option Bool) SignPair (SignPair × Bool) (switchFloor T.gap) := by
  obtain ⟨f,hf,ht⟩ := h
  apply paired_suffices
  refine ⟨f,wingPartners T,hf,fun w => ⟨fun _ => rfl,?_⟩⟩
  have hw := ht w
  cases hs : f w with
  | none =>
    rw [hs] at hw
    rw [show W w=T.mid from hw,splitBill]
    apply fair_le
    intro r
    simp only [wingPartners,wingChoice,Option.getD_none,wingPoint,↓reduceIte,chord_first,
      le_refl]
  | some r =>
    rw [hs] at hw
    exact wing_cost hw

end TriadWings

section FourQuote

def quoteRoot (d : ℝ) := √(50-d/2)
def quoteShare (d : ℝ) := (10+quoteRoot d)/(20+3*quoteRoot d)
def quoteAmp (d : ℝ) := 5-d/(30+4*quoteRoot d)
def quoteFee (d : ℝ) := 25-quoteAmp d^2

theorem quote_root {d : ℝ} (hu : d≤1) : quoteRoot d^2=50-d/2 ∧ 7≤quoteRoot d := by
  have he : quoteRoot d^2=50-d/2 := sq_sqrt (by linarith only [hu])
  exact ⟨he,(sq_le_sq₀ (by norm_num : (0:ℝ)≤7)
    (show 0≤quoteRoot d by unfold quoteRoot;positivity)).mp (by linarith only [hu,he])⟩

theorem quote_share_range {d : ℝ} (hu : d≤1) : 0<quoteShare d ∧ quoteShare d≤1/2 := by
  have hk : 0<quoteRoot d := by linarith only [(quote_root hu).2]
  unfold quoteShare
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [hk]

theorem quote_amp_range {d : ℝ} (hp : 0<d) (hu : d≤1) :
    0<quoteAmp d ∧ quoteAmp d<5 ∧ quoteFee d≤d/4 := by
  have hr := (quote_root hu).2
  have hk : 0<quoteRoot d := by linarith only [hr]
  have hh : d/(30+4*quoteRoot d)≤d/40 := by
    apply div_le_div_of_nonneg_left hp.le (by norm_num)
    linarith only [hr]
  have he : 0<d/(30+4*quoteRoot d) := by positivity
  unfold quoteFee quoteAmp
  refine ⟨by linarith only [hh,hu],by linarith only [he],?_⟩
  linarith only [hh,sq_nonneg (d/(30+4*quoteRoot d))]

theorem quote_radius {d : ℝ} (hu : d≤1) :
    chordRadius d (quoteShare d)=5-d/(20+3*quoteRoot d) := by
  have hk : 0<quoteRoot d := by linarith only [(quote_root hu).2]
  have hp : 0≤5-d/(20+3*quoteRoot d) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [hu,hk]
  have he : 25-quoteShare d*(1-quoteShare d)*d=(5-d/(20+3*quoteRoot d))^2 := by
    unfold quoteShare
    field_simp
    linarith only [congrArg (fun x => x*d) (quote_root hu).1]
  rw [chordRadius,he,sqrt_sq hp]

theorem quote_rad_bounds {d : ℝ} (hp : 0<d) (hu : d≤1) :
    0<chordRadius d (quoteShare d) ∧ chordRadius d (quoteShare d)≤5 := by
  have hk : 0<quoteRoot d := by linarith only [(quote_root hu).2]
  rw [quote_radius hu]
  refine ⟨sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr ?_),sub_le_self _ (by positivity)⟩
  linarith only [hu,hk]

theorem quote_average {d : ℝ} (hu : d≤1) :
    (1+quoteShare d)*quoteAmp d=chordRadius d (quoteShare d)+5*quoteShare d := by
  have hk : 0<quoteRoot d := by linarith only [(quote_root hu).2]
  rw [quote_radius hu,quoteShare,quoteAmp]
  field_simp
  ring

theorem quote_center {d : ℝ} (hu : d≤1) :
    quoteAmp d*chordRadius d (quoteShare d)=25-quoteShare d*d/2 := by
  have hk : 0<quoteRoot d := by linarith only [(quote_root hu).2]
  rw [quote_radius hu,quoteShare,quoteAmp]
  field_simp
  linarith only [congrArg (fun x => x*d) (quote_root hu).1]

theorem quote_edge {d : ℝ} (hu : d≤1) :
    5*chordRadius d (quoteShare d)=25+(1-3*quoteShare d)*d/2 := by
  have hk : 0<quoteRoot d := by linarith only [(quote_root hu).2]
  rw [quote_radius hu,quoteShare]
  field_simp
  ring

end FourQuote

section QuoteProof

theorem tied_four_value {d a r q : ℝ} (ha : 0<a) (hr : r^2=25-a*(1-a)*d)
    (hq : (1+a)*q=r+5*a) :
    (a*(1-a)*d+a/(1+a)*(5-r)^2)/(1+a)=25-q^2 := by
  field_simp
  linarith only [congrArg (fun x => x*(1+a)) hr,congrArg (fun x => x^2) hq]

variable {J : Type} [Fintype J]
variable {I M K L : Type}

theorem four_price (T : Triad J) : triPrice T.gap (quoteShare T.gap) 4=quoteFee T.gap := by
  have he : chordRadius T.gap (quoteShare T.gap)^2=
      25-quoteShare T.gap*(1-quoteShare T.gap)*T.gap := by
    rw [←chord_norm T false,chordBlend_square,target_sq,target_sq,target_distance,T.chord]
    ring
  have hx := tied_four_value (quote_share_range T.small).1 he (quote_average T.small)
  rw [triPrice,tieCost,quoteFee,←hx]
  norm_num

theorem four_price_needed [Fintype K] [Fintype L] {T : Triad J} {W : List I → Facing J}
    {E : ℝ} {online : Bool} (hT : containsTriad W T) (hk : Fintype.card K≤4)
    (hl : Fintype.card L=4) (h : bladeFits online W M K L E) : quoteFee T.gap≤E := by
  rcases lt_or_ge E (T.gap/4) with he|he
  · obtain ⟨_,_,hb⟩ := triad_extract hT he h
    have hu := quote_share_range T.small
    rw [←four_price T,←hl]
    exact triad_pressure hb he hk hu.1.le (by linarith only [hu.2])
  exact (quote_amp_range T.pos T.small).2.2.trans he

theorem target_product (t u : Facing J) :
    ⟪targetPlane t,targetPlane u⟫_ℝ=25-9*‖t.v-u.v‖^2/2 := by
  have hh := target_distance t u
  rw [norm_sub_sq_real,target_sq,target_sq] at hh
  linarith only [hh]

def chordTarget (T : Triad J) (r : Bool) :=
  chordBlend (targetPlane T.mid) (targetPlane (T.edge r)) (quoteShare T.gap)

theorem hit_chord (T : Triad J) (r : Bool) (t : Facing J) :
    chordRadius T.gap (quoteShare T.gap)*⟪targetPlane t,unitVector (chordTarget T r)⟫_ℝ=
    (1-quoteShare T.gap)*(25-9*‖t.v-T.mid.v‖^2/2) +
      quoteShare T.gap*(25-9*‖t.v-(T.edge r).v‖^2/2) := by
  rw [chordTarget,←chord_norm T r,unitVector,←real_inner_smul_right,
    (norm_unit_scale (x:=_) le_rfl).2,chordBlend,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,target_product,target_product]

theorem hit_middle (T : Triad J) (r : Bool) :
    ⟪targetPlane T.mid,unitVector (chordTarget T r)⟫_ℝ=quoteAmp T.gap := by
  apply mul_left_cancel₀ (quote_rad_bounds T.pos T.small).1.ne'
  rw [hit_chord,sub_self,norm_zero]
  linarith only [quote_center T.small,T.chord r,congrArg (fun x => quoteShare T.gap*x) (T.chord r)]

theorem hit_endpoint (t u : Facing J) :
    ⟪targetPlane t,unitVector (targetPlane u)⟫_ℝ=5-9*‖t.v-u.v‖^2/10 := by
  rw [unitVector,real_inner_smul_right,target_plane_norm,target_product]
  ring

end QuoteProof

section QuoteBuild

variable {J : Type} [Fintype J]
variable {I M K L : Type}

theorem hit_outer {T : Triad J} {r : Bool} {t : Facing J} (h : inWing T r t) :
    2*quoteAmp T.gap≤⟪targetPlane t,unitVector (chordTarget T r)⟫_ℝ+
      ⟪targetPlane t,unitVector (targetPlane (T.edge r))⟫_ℝ := by
  have hs := wing_gain h (quote_share_range T.small).2
  rw [norm_sub_rev (T.edge r).v T.mid.v] at hs
  obtain ⟨ha,hb⟩ := quote_rad_bounds T.pos T.small
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add,hit_chord,hit_endpoint]
  linarith only [hs,quote_center T.small,quote_edge T.small,
    T.chord r,congrArg (fun x => quoteShare T.gap*x) (T.chord r),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖t.v-(T.edge r).v‖)]

def quoteVector (T : Triad J) (j : SignPair) :=
  if j.1=j.2 then chordTarget T j.2 else targetPlane (T.edge j.2)

def quoteYard (T : Triad J) : Yard J SignPair SignPair :=
  (fun j => quoteAmp T.gap • unitVector (quoteVector T j),fun _ => quoteAmp T.gap)

theorem quote_cones (T : Triad J) :
    cones (polarWires (wingPartners T)) (quoteYard T) := by
  have ha := (quote_amp_range T.pos T.small).1
  refine ⟨fun j => ?_,fun _ => ha.le⟩
  change ‖quoteAmp T.gap • unitVector (quoteVector T j)‖≤fair (fun _ => quoteAmp T.gap)
  rw [fair_const,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  exact mul_le_of_le_one_right ha.le (price_direction _).1

theorem quote_cost (T : Triad J) (t : Facing J) (m : Option Bool) :
    coneCost (polarWires (wingPartners T)) (quoteYard T) t m=
      25+quoteAmp T.gap^2-2*quoteAmp T.gap*fair
        (fun r => ⟪targetPlane t,unitVector (quoteVector T (wingChoice m r))⟫_ℝ) := by
  simp only [coneCost,polarWires,wingPartners,variableCharge,quoteYard,capAvg,
    fair,real_inner_smul_right]
  ring

theorem quote_ready {T : Triad J} {t : Facing J} {m : Option Bool}
    (h : triadCell T t m) :
    coneCost (polarWires (wingPartners T)) (quoteYard T) t m≤quoteFee T.gap := by
  rw [quote_cost,quoteFee]
  cases m with
  | none =>
    rw [show t=T.mid from h]
    simp only [wingChoice,Option.getD_none,quoteVector,↓reduceIte,hit_middle,fair_const]
    exact le_of_eq (by ring)
  | some r =>
    rw [fair_reindex _ r]
    simp only [wingChoice,Option.getD_some,quoteVector,↓reduceIte,Bool.not_eq_self]
    have he := hit_outer (T:=T) (r:=r) (t:=t) h
    linarith only [mul_le_mul_of_nonneg_left he (quote_amp_range T.pos T.small).1.le]

theorem quote_achieved {T : Triad J} {online : Bool} {W : List I → Facing J}
    (h : onWings online W T) :
    bladeFits online W (Option Bool) SignPair SignPair (quoteFee T.gap) := by
  obtain ⟨f,hf,ht⟩ := h
  apply cones_suffice
  exact ⟨f,_,_,hf,fun _ => polar_wired (wingPartners T) (fun _ => rfl),quote_cones T,
    fun w => quote_ready (ht w)⟩


theorem quote_separation {T : Triad J} {online : Bool} {W : List I → Facing J}
    (hT : containsTriad W T) (h : onWings online W T) :
    switchFloor T.gap+switchFloor T.gap^2/250≤quoteFee T.gap := by
  have hp := triad_surcharge hT (by norm_num [SignPair] : Fintype.card SignPair≤4)
    (quote_achieved h)
  norm_num [SignPair] at hp
  linarith only [hp]

theorem vector_budget_mono {W : List I → Facing J} {online : Bool} {E F : ℝ}
    (h : bladeFits online W M K L E) (he : E≤F) : bladeFits online W M K L F := by
  obtain ⟨f,D,hf,hd⟩ := h
  exact ⟨f,D,hf,fun w => (hd w).trans he⟩

theorem triad_frontiers {T : Triad J} {online : Bool} {W : List I → Facing J}
    (hT : containsTriad W T) (h : onWings online W T) (E : ℝ) :
    (bladeFits online W (Option Bool) SignPair (SignPair × Bool) E ↔ switchFloor T.gap≤E) ∧
    (bladeFits online W (Option Bool) SignPair SignPair E ↔ quoteFee T.gap≤E) := by
  have hk : Fintype.card SignPair=4 := by norm_num [SignPair]
  refine ⟨⟨fun hu => ?_,vector_budget_mono (wings_achieve h)⟩,
    ⟨four_price_needed hT hk.le hk,vector_budget_mono (quote_achieved h)⟩⟩
  have hb := triad_surcharge hT hk.le hu
  simpa [SignPair] using hb

end QuoteBuild

end Feedback

#print axioms Feedback.chord_interpolation
#print axioms Feedback.chord_first
#print axioms Feedback.chord_last
#print axioms Feedback.wing_gain
#print axioms Feedback.wing_cost
#print axioms Feedback.wings_achieve
#print axioms Feedback.quote_root
#print axioms Feedback.quote_share_range
#print axioms Feedback.quote_amp_range
#print axioms Feedback.quote_radius
#print axioms Feedback.quote_rad_bounds
#print axioms Feedback.quote_average
#print axioms Feedback.quote_center
#print axioms Feedback.quote_edge
#print axioms Feedback.tied_four_value
#print axioms Feedback.four_price
#print axioms Feedback.four_price_needed
#print axioms Feedback.target_product
#print axioms Feedback.hit_chord
#print axioms Feedback.hit_middle
#print axioms Feedback.hit_endpoint
#print axioms Feedback.hit_outer
#print axioms Feedback.quote_cones
#print axioms Feedback.quote_cost
#print axioms Feedback.quote_ready
#print axioms Feedback.quote_achieved
#print axioms Feedback.quote_separation
#print axioms Feedback.vector_budget_mono
#print axioms Feedback.triad_frontiers

import TwoExactThirds

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section ThirdFactors

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {A B : ℝ}

def thirdBand (x : ℝ) := x∈Set.Icc (19/100:ℝ) (21/100)

def seamLean (c d : ℝ) := (d-c)*(1-c-2*d)/(c+3*d)

def thirdLeft (c d : ℝ) := (1-d+seamLean c d)/2
def thirdRight (c d : ℝ) := (1-d-seamLean c d)/2
def sideCost (c d : ℝ) := outerBill c (thirdLeft c d)
def thirdCost (c d : ℝ) := sideCost (min c d) (max c d)

theorem lean_limits (hc : thirdBand c) (hd : thirdBand d) (he : c≤d) :
    0≤seamLean c d ∧ seamLean c d≤d-c := by
  have hp : 0<c+3*d := by linarith only [hc.1,hd.1]
  have hh : 0≤1-c-2*d := by linarith only [hc.2,hd.2]
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr he) hh) hp.le,(div_le_iff₀ hp).mpr
    (mul_le_mul_of_nonneg_left (by linarith only [hc.1,hd.1]) (sub_nonneg.mpr he))⟩

theorem third_middle (hc : thirdBand c) (hd : thirdBand d) (he : c≤d) :
    thirdLeft c d∈Set.Icc (38/100:ℝ) (42/100) ∧
    thirdRight c d∈Set.Icc (38/100:ℝ) (42/100) ∧ thirdRight c d≤thirdLeft c d := by
  have hh := lean_limits hc hd he
  unfold thirdLeft thirdRight
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith only [hh.1,hh.2,hc.1,hd.1,hd.2]

theorem side_equal (hc : thirdBand c) (hd : thirdBand d) :
    sideCost c d=lens (-(thirdLeft c d)) (thirdRight c d) d ∧
    sideCost c d=outerBill d (thirdRight c d) := by
  have hp : 0<c+3*d := by linarith only [hc.1,hd.1]
  have ht : seamLean c d*(c+3*d)=(d-c)*(1-c-2*d) :=
    div_mul_cancel₀ _ hp.ne'
  unfold sideCost outerBill lens thirdLeft thirdRight
  constructor <;> linarith only [ht]

theorem side_paid (hc : thirdBand c) (hd : thirdBand d) (he : c≤d) :
    thirdBill c d (thirdLeft c d) (thirdRight c d) (sideCost c d) := by
  obtain ⟨h₁,h₂⟩ := side_equal hc hd
  have hu := (third_middle hc hd he).2.2
  refine ⟨le_rfl,h₂.ge,?_,h₁.ge⟩
  rw [h₁]
  unfold lens
  have ht := mul_nonneg (show 0≤c+d by linarith only [hc.1,hd.1])
    (show 0≤d-c+thirdLeft c d-thirdRight c d by linarith only [he,hu])
  linarith only [ht]

end ThirdFactors

section ThirdOptimal

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {A B : ℝ}

theorem outer_reverse (hc : thirdBand c)
    (hl : L≤42/100) (ha : A≤41/100) (he : outerBill c A<outerBill c L) : L<A := by
  by_contra! h
  have hh := mul_nonneg (sub_nonneg.mpr h)
    (show 0≤1+c-A-L by linarith only [hl,ha,hc.1])
  unfold outerBill at he
  linarith only [hh,he]

theorem side_lower (hc : thirdBand c) (hd : thirdBand d) (he : c≤d)
    (h : thirdPrice c d C) : sideCost c d≤C := by
  obtain ⟨A,hA,B,hB,h₁,h₂,_,h₃⟩ := h
  obtain ⟨hl,hr,_⟩ := third_middle hc hd he
  have hh := side_equal hc hd
  by_contra! hz
  have ha := outer_reverse hc hl.2 hA.2 (h₁.trans_lt hz)
  have hb := outer_reverse hd hr.2 hB.2 (h₂.trans_lt (hz.trans_eq hh.2))
  rw [hh.1] at hz
  unfold lens at hz h₃
  have h₄ : (d- -thirdLeft c d)^2≤(d- -A)^2 :=
    pow_le_pow_left₀ (by linarith only [hd.1,hl.1]) (by linarith only [ha]) _
  have h₅ : (thirdRight c d-d)^2≤(B-d)^2 :=
    pow_le_pow_left₀ (by linarith only [hd.2,hr.1]) (by linarith only [hb]) _
  linarith only [hz,h₃,h₄,h₅]

theorem bill_mirror (h : thirdBill c d L R C) : thirdBill d c R L C := by
  refine ⟨h.2.1,h.1,?_,?_⟩
  · rw [lens_symm]
    have ht := (lens_sign (-L) R d).trans_le h.2.2.2
    rwa [neg_neg] at ht
  have ht := (lens_sign (-L) R (-c)).trans_le h.2.2.1
  rw [lens_symm]
  rwa [neg_neg,neg_neg] at ht

theorem third_lower (hc : thirdBand c) (hd : thirdBand d)
    (h : thirdPrice c d C) : thirdCost c d≤C := by
  rcases le_total c d with he|he
  · rw [thirdCost,min_eq_left he,max_eq_right he]
    exact side_lower hc hd he h
  rw [thirdCost,min_eq_right he,max_eq_left he]
  obtain ⟨L,hL,R,hR,hh⟩ := h
  exact side_lower hd hc he ⟨R,hR,L,hL,bill_mirror hh⟩

theorem third_choose (hc : thirdBand c) (hd : thirdBand d) (ht : thirdCost c d≤C) :
    ∃ L R,thirdBill c d L R C := by
  have hh : ∃ L R,thirdBill c d L R (thirdCost c d) := by
    rcases le_total c d with he|he
    · rw [thirdCost,min_eq_left he,max_eq_right he]
      exact ⟨_,_,side_paid hc hd he⟩
    rw [thirdCost,min_eq_right he,max_eq_left he]
    exact ⟨_,_,bill_mirror (side_paid hd hc he)⟩
  obtain ⟨L,R,h₁,h₂,h₃,h₄⟩ := hh
  exact ⟨L,R,h₁.trans ht,h₂.trans ht,h₃.trans ht,h₄.trans ht⟩

end ThirdOptimal

section SameValue

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]

def sameCost (t : ℝ) := 1/5+t/5+t^2*(12+20*t+25*t^2)/(2*(2+5*t)^2)

theorem same_left (ht : fineSkew t) :
    thirdLeft (edgeA t) (edgeB true t)=2/5-5*t^2/(2+5*t) := by
  have ht' := ht.1
  unfold thirdLeft seamLean edgeA edgeB
  rw [ite_eq_left (rfl : true=true)]
  rw [show (1:ℝ)/5-t+3*(1/5+t)=2*(2+5*t)/5 by ring]
  field_simp
  ring

theorem same_closed (ht : fineSkew t) :
    thirdCost (edgeA t) (edgeB true t)=sameCost t := by
  have he : edgeA t≤edgeB true t := by
    norm_num [edgeA,edgeB]
    linarith only [ht.1]
  rw [thirdCost,min_eq_left he,max_eq_right he,sideCost,same_left ht]
  have ht' := ht.1
  unfold sameCost edgeA outerBill
  field_simp
  ring

theorem same_range (ht : fineSkew t) :
    1/5+t/5<sameCost t ∧ sameCost t≤thirdCeiling := by
  have hp := ht.1
  have hh : 12+20*t+25*t^2≤2*(2*(2+5*t)^2) := by nlinarith only [hp]
  have hu : t^2*(12+20*t+25*t^2)/(2*(2+5*t)^2)≤2*t^2 :=
    (div_le_iff₀ (by positivity)).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)])
  unfold sameCost thirdCeiling
  exact ⟨lt_add_of_pos_right _ (by positivity),by nlinarith only [hu,ht.2,hp]⟩

theorem same_exact {ht : fineSkew t} {a : Facing J}
    (hb : Function.Surjective b) (hm : Fintype.card M=3) (hk : Fintype.card K=4)
    (hu : 8≤Fintype.card U) :
    skewTrial ht true a b M K U C ↔ sameCost t≤C := by
  obtain ⟨ha,hb'⟩ := edge_limits ht true
  constructor
  · intro h
    rcases le_total C thirdCeiling with hh|hh
    · rw [←same_closed ht]
      exact third_lower ha hb' (third_required hb hm hk hh h)
    exact (same_range ht).2.trans hh
  rw [←same_closed ht]
  intro h
  obtain ⟨_,_,hx⟩ := third_choose ha hb' h
  exact third_deploy ht a b hm.ge hk.ge hu hx

theorem skew_gap (ht : fineSkew t) :
    sameCost t-1/5>(antiCost t-1/5)/(7*t) := by
  apply (div_lt_iff₀ (by linarith only [ht.1] : 0<7*t)).mpr
  unfold antiCost
  linarith only [mul_lt_mul_of_pos_right (same_range ht).1 ht.1,sq_nonneg t]

end SameValue

section SkewNorm

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {A B : ℝ}

def seamSquares (c d : ℝ) := (c-1/5)^2+(d-1/5)^2

theorem side_min (h : thirdBill c d L R C) :
    1/5+(d-c)/10+seamSquares c d/24≤C := by
  have ht := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ)≤3))
    h.2.1) (mul_le_mul_of_nonneg_left h.2.2.2 (by norm_num : (0:ℝ)≤2))
  unfold lens outerBill at ht
  unfold seamSquares
  linarith only [ht,sq_nonneg (L-2/5+(L-c-1/5)),sq_nonneg (c-1/5),
    sq_nonneg (R-2/5+(R-d-1/5)),sq_nonneg (R-d-1/5),sq_nonneg (L+d-3/5)]

theorem side_max (hc : thirdBand c) (hd : thirdBand d) (he : c≤d) :
    sideCost c d≤1/5+(d-c)/10+2*seamSquares c d := by
  let L := (2-c-d)/4
  let R := 1-d-L
  have hl : L∈Set.Icc (39/100:ℝ) (41/100) := by
    unfold L
    constructor <;> linarith only [hc.1,hc.2,hd.1,hd.2]
  have hr : R∈Set.Icc (39/100:ℝ) (41/100) := by
    unfold R L
    constructor <;> linarith only [hc.1,hc.2,hd.1,hd.2]
  apply side_lower hc hd he
  refine ⟨L,hl,R,hr,?_,?_,?_,?_⟩
  · unfold outerBill L seamSquares
    linarith only [sq_nonneg (c-1/5-(d-1/5)),sq_nonneg (5*(d-1/5)-(c-1/5)),
      sq_nonneg (c-1/5),sq_nonneg (d-1/5)]
  · unfold outerBill R L seamSquares
    linarith only [sq_nonneg (3*(c-1/5)+(d-1/5)),sq_nonneg (7*(c-1/5)+(d-1/5)),
      sq_nonneg (c-1/5),sq_nonneg (d-1/5)]
  · unfold lens R L seamSquares
    linarith only [sq_nonneg (3*(c-1/5)+(d-1/5)),sq_nonneg (7*(c-1/5)+(d-1/5)),
      sq_nonneg (c-1/5),sq_nonneg (d-1/5),mul_nonneg (sub_nonneg.mpr he)
        (show 0≤c+d by linarith only [hc.1,hd.1])]
  unfold lens R L seamSquares
  linarith only [sq_nonneg (3*(c-1/5)+(d-1/5)),sq_nonneg (7*(c-1/5)+(d-1/5)),
    sq_nonneg (c-1/5),sq_nonneg (d-1/5)]

theorem seam_law (hc : thirdBand c) (hd : thirdBand d) :
    1/5+|d-c|/10+seamSquares c d/24≤thirdCost c d ∧
    thirdCost c d≤1/5+|d-c|/10+2*seamSquares c d := by
  rcases le_total c d with he|he
  · rw [thirdCost,min_eq_left he,max_eq_right he,abs_of_nonneg (sub_nonneg.mpr he)]
    exact ⟨side_min (side_paid hc hd he),side_max hc hd he⟩
  rw [thirdCost,min_eq_right he,max_eq_left he,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr he),show seamSquares c d=seamSquares d c by
      unfold seamSquares;ring]
  exact ⟨side_min (side_paid hd hc he),side_max hd hc he⟩

end SkewNorm

section ThirdGeneral

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]
variable {H : Type} [Fintype H] {W : Action → Fog J H} {online : Bool} {n m : ℕ}

theorem column_floor (hw : linearAxis W f) (hb : Function.Surjective b) (hn : 0<n)
    (hk : Fintype.card K=n+1) (h : fogFits online (W ∘ axisAt b) M K U (dialPrice f C)) :
    floorCost true n≤C := by
  have hm' : Nonempty M ∧ Nonempty K ∧ Nonempty U := by
    obtain ⟨g,T,_⟩ := h
    exact ⟨⟨g []⟩,⟨T.hand (g []) true⟩,⟨T.save (T.hand (g []) true) true⟩⟩
  obtain ⟨hn₁,hn₂,hn₃⟩ := hm'
  let i : M ↪ M ⊕ Fin n := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  have hm : n≤Fintype.card (M ⊕ Fin n) := by simp
  have hn' : Nonempty (M ⊕ Fin n) := Fintype.card_pos_iff.mp (hn.trans_le hm)
  have hh := all_rail_lower hw hb (by omega)
    (fog_extend i (Function.Embedding.refl K) (Function.Embedding.refl U) h)
  rw [thin_target _ hn hk hm,←dial_min _ hn,dialPrice,dialPrice] at hh
  have hs := span_size hw
  exact le_of_mul_le_mul_left hh (by positivity)

def thirdPair (f : ℝ → ℝ) (z : ℕ → ℝ) (C : ℝ) :=
  thirdBand (-ripple (f (z 1))) ∧ thirdBand (ripple (f (z 2))) ∧
    thirdCost (-ripple (f (z 1))) (ripple (f (z 2)))≤C

theorem third_local (hh : dial f) (h : localRange 3 σ) (hq : linedUp Q 3 σ)
    (hz : cutChain f G Q z 3 (nearFloor 3 σ)) :
    thirdBand (-ripple (f (z 1))) ∧ thirdBand (ripple (f (z 2))) := by
  have hd := h.2.1.1
  have hs := h.2.2
  norm_num [stepSize,denom] at hs
  have hv := shape_needed h hh hq hz
  have h₀ : wallShift f z 3 0=0 := by norm_num [wallShift,hz.origin,hh.2.2.1,ripple,start_bottom]
  have h₃ : wallShift f z 3 3=0 := by
    norm_num [wallShift,hz.limit,hh.2.2.2,ripple,end_bottom (by decide : 0<3)]
  have h₁ : bottom true 3 1= -(1/5:ℝ) := by
    norm_num [bottom,midpointAt,halfWidth,vertical,horizontal,swing,denom,stride]
  have h₂ : bottom true 3 2=1/5 := by
    norm_num [bottom,midpointAt,halfWidth,vertical,horizontal,swing,denom,stride]
  rw [joint_test (by positivity),joint_three h₀ h₃] at hv
  have he : 2/3*(4*σ)+(4*σ)^2≤1/100 := by nlinarith only [hd,hs]
  have ha := abs_le.mp (hv.1.trans he)
  have hb := abs_le.mp (hv.2.1.trans he)
  rw [wallShift,h₁] at ha
  rw [wallShift,h₂] at hb
  exact ⟨⟨by linarith only [ha],by linarith only [ha]⟩,⟨by linarith only [hb],
    by linarith only [hb]⟩⟩

theorem third_route (hh : dial f) (h : localRange 3 σ) (hq : linedUp Q 3 σ)
    (hz : cutChain f G Q z 3 (nearFloor 3 σ)) :
    thirdPair f z (nearFloor 3 σ) := by
  obtain ⟨hc,hd⟩ := third_local hh h hq hz
  have hs := h.2.2
  norm_num [stepSize,denom] at hs
  obtain ⟨hl,hu⟩ := third_limits hq (by linarith only [hs])
  have h₀ : ripple (f (z 0))= -1 := by rw [hz.origin,hh.2.2.1];norm_num [ripple]
  have h₃ : ripple (f (z 3))=1 := by rw [hz.limit,hh.2.2.2];norm_num [ripple]
  refine ⟨hc,hd,third_lower hc hd (recover_outer (p:=Q 0) (q:=Q 3)
    hc hd hl hu ?_ ?_ ?_ ?_ ?_ ?_)⟩
  · rw [neg_neg,←h₀];exact hz.enters 0 (by decide)
  · rw [neg_neg,neg_neg];exact hz.exits 0 (by decide)
  · rw [neg_neg,neg_neg];exact hz.enters 1 (by decide)
  · rw [neg_neg];exact hz.exits 1 (by decide)
  · exact hz.enters 2 (by decide)
  rw [←h₃];exact hz.exits 2 (by decide)

end ThirdGeneral

section ThirdOracle

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]
variable {H : Type} [Fintype H] {W : Action → Fog J H} {online : Bool} {n m : ℕ}

def thirdKey (f : ℝ → ℝ) (m : ℕ) (C : ℝ) :=
  ∃ z,orderWalls (wallGrid m) z 3 ∧ (partialOrbit (scheduleCuts z 3) m).card+1≤m ∧
    thirdPair (unitLine f) z C

theorem third_key_cost (hw : linearAxis W f) (hb : Function.Surjective b)
    (hk : Fintype.card K=4) (he : C≤thirdCeiling)
    (ht : fogFits true (W ∘ axisAt b) M K U (dialPrice f C)) :
    thirdKey f (Fintype.card M) C := by
  have hc := column_floor hw hb (by decide : 0<3) hk ht
  norm_num [denom,floorCost] at hc
  obtain ⟨σ,h,rfl⟩ := third_corridor hc he
  obtain ⟨G,hg,hr,Q,z,hq,hz⟩ := chain_required hw hb h hk ht
  have hw' : orderWalls G z 3 := ⟨hz.origin,hz.limit,hz.walls,hz.moves⟩
  have hh := schedule_subset hw'
  exact ⟨z,schedule_reuse hw' (hh.trans (wall_grid hg hr)),
    (Nat.add_le_add_right (Finset.card_le_card (partial_bound hg (hr.2 rfl) hh)) 1).trans hr.1,
    third_route (unitLine_dial hw) h hq hz⟩

theorem third_pair_chain (hh : dial f) (hw : orderWalls G z 3) (ht : thirdPair f z C) :
    ∃ Q,cutChain f G Q z 3 C := by
  obtain ⟨hc,hd,he⟩ := ht
  obtain ⟨l,r,h⟩ := third_choose hc hd he
  have h₀ : ripple (f (z 0))= -1 := by rw [hw.1,hh.2.2.1];norm_num [ripple]
  have h₃ : ripple (f (z 3))=1 := by rw [hw.2.1,hh.2.2.2];norm_num [ripple]
  have hp := bill_points h
  dsimp only at hp
  rw [neg_neg] at hp
  obtain ⟨p₀,p₁,p₂,p₃,p₄,p₅⟩ := hp
  refine ⟨thirdSlots (-ripple (f (z 1))) (ripple (f (z 2))) l r,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,
    fun i hi => ?_,fun i hi => ?_⟩
  · interval_cases i
    · rw [h₀];exact p₀
    · exact p₂
    exact p₄
  interval_cases i
  · exact p₁
  · exact p₃
  rw [h₃];exact p₅

theorem third_key_deploy (hw : linearAxis W f) (b : I → Bool)
    (hk : 4≤Fintype.card K) (hu : 8≤Fintype.card U) (ht : thirdKey f (Fintype.card M) C) :
    fogFits true (W ∘ axisAt b) M K U (dialPrice f C) := by
  obtain ⟨z,hz,hm,h⟩ := ht
  have he := schedule_subset hz
  have hg : CutsIn (scheduleCuts z 3) := fun x hx => wall_grid_in _ x (he hx)
  have hl := schedule_reuse hz (partial_contains hg (Fintype.card M))
  obtain ⟨Q,hh⟩ := third_pair_chain (unitLine_dial hw) hl h
  have hp := ((seam_law h.1 h.2.1).1.trans h.2.2)
  unfold seamSquares at hp
  exact chain_deploy hw b (partial_in _ _) hh (le_trans (by positivity) hp)
    ⟨hm,fun _ => partial_closed hm⟩ hk hu

theorem third_oracle (hw : linearAxis W f) (hb : Function.Surjective b)
    (hk : Fintype.card K=4) (hu : 8≤Fintype.card U) (he : C≤thirdCeiling) :
    fogFits true (W ∘ axisAt b) M K U (dialPrice f C) ↔ thirdKey f (Fintype.card M) C :=
  ⟨third_key_cost hw hb hk he,third_key_deploy hw b hk.ge hu⟩

end ThirdOracle

end Feedback

#print axioms Feedback.lean_limits
#print axioms Feedback.third_middle
#print axioms Feedback.side_equal
#print axioms Feedback.side_paid
#print axioms Feedback.outer_reverse
#print axioms Feedback.side_lower
#print axioms Feedback.bill_mirror
#print axioms Feedback.third_lower
#print axioms Feedback.third_choose
#print axioms Feedback.same_left
#print axioms Feedback.same_closed
#print axioms Feedback.same_range
#print axioms Feedback.same_exact
#print axioms Feedback.skew_gap
#print axioms Feedback.side_min
#print axioms Feedback.side_max
#print axioms Feedback.seam_law
#print axioms Feedback.column_floor
#print axioms Feedback.third_local
#print axioms Feedback.third_route
#print axioms Feedback.third_key_cost
#print axioms Feedback.third_pair_chain
#print axioms Feedback.third_key_deploy
#print axioms Feedback.third_oracle

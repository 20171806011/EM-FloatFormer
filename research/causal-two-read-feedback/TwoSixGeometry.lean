import TwoQuartic

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section AngleLimits

variable {M K L : Type} [Fintype L] {D : SDevice M K L} {u v m : M}
    {x : ℝ} {e : Bool}

def shiftCost (x : ℝ) := intensity x-middle

def limitAt (D : SDevice M K L) (m : M) (x : ℝ) :=
  |balance D m|≤3/5 ∧
    shiftCost x^2+balance D m*shiftCost x+22/5*angleFee D m x≤
      3*tickGuard^2+tickGuard^4

theorem angle_limit (hl : Fintype.card L≤6) (h : atCorners D u v fineCost)
    (hx : unitPt x) (hm : gap x e (testRow D m)≤fineCost) :
    limitAt D m x := by
  have hp := correctly_keyed hx (hm.trans (by linarith only [fine_range]))
  have hc := collective_bill hp (big_loud hl h hp) hx e
  rw [charge_moved] at hc
  have hh := pressure_bill hl h tick_range.1.le tick_range.2.le hp
  unfold fineCost sixSlack at hm
  refine ⟨balance_bound hl h hp,?_⟩
  unfold shiftCost
  linarith only [hh,hc,hm]

omit [Fintype L] in
theorem universal_limit (h : limitAt D m x) :
    shiftCost x^2-3/5*|shiftCost x|+22/5*angleFee D m x≤3*tickGuard^2+tickGuard^4 := by
  have ha := (neg_le_abs (balance D m*shiftCost x)).trans
    (show |balance D m*shiftCost x|≤3/5*|shiftCost x| by
      rw [abs_mul];exact mul_le_mul_of_nonneg_right h.1 (abs_nonneg _))
  linarith only [ha,h.2]

theorem endpoint_limits (hl : Fintype.card L≤6)
    (hu : gap 0 e (testRow D u)≤fineCost) (hv : gap 1 e (testRow D v)≤fineCost) :
    atCorners D u v fineCost ∧ angleFee D u 0≤3/10^9 ∧ angleFee D v 1≤3/10^9 := by
  have hc : fineCost≤1 := by linarith only [fine_range]
  have h : atCorners D u v fineCost :=
    ⟨correctly_keyed atZero (hu.trans hc),correctly_keyed atOne (hv.trans hc),by
      unfold weak strong
      linarith only [hu,hv,radial_bill D u e atZero,radial_bill D v e atOne]⟩
  have ha := (collective_bill h.1 (big_loud hl h h.1) atZero e).trans hu
  have hb := (collective_bill h.2.1 (big_loud hl h h.2.1) atOne e).trans hv
  have he := bill_identity D u v
  have hh := Finset.sum_nonneg (s:=Finset.univ) (fun p _ => tax_positive D u v p)
  rw [two_changes hl h] at he
  push_cast at he
  unfold weak strong at he
  unfold fineCost sixSlack sixCost tickGuard at ha hb
  refine ⟨h,?_⟩
  constructor <;> linarith only [he,hh,ha,hb,angle_fee_nonneg D u 0,angle_fee_nonneg D v 1]

theorem tiny_slope (hx : unitPt x) {b : Direction} (hb : deficit x b≤3/10^9) :
    |intensity x*tilt b-scaleAt x|<2/10^4 := by
  rw [←sq_lt_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
  have he := mul_le_mul (intensity_range hx).2 hb (deficit_nonneg x b) (by norm_num)
  linarith only [he,angle_debt x b,sq_nonneg (intensity x*|b.x|-4)]

theorem weak_sector {b : Direction} (h : deficit 0 b≤3/10^9) : tilt b≤4474/10^4 := by
  have ht := tiny_slope atZero h
  change |weak*tilt b-scaleAt 0|<_ at ht
  rw [scale_line] at ht
  have he := mul_le_mul_of_nonneg_right weak_sharp.1 (show 0≤tilt b from abs_nonneg _)
  linarith only [abs_lt.mp ht,he]

theorem strong_sector {b : Direction} (h : deficit 1 b≤3/10^9) : 7070/10^4≤tilt b := by
  have ht := tiny_slope atOne h
  change |strong*tilt b-scaleAt 1|<_ at ht
  rw [scale_line] at ht
  have he := mul_le_mul_of_nonneg_right strong_sharp.2 (show 0≤tilt b from abs_nonneg _)
  linarith only [abs_lt.mp ht,he]

end AngleLimits

section GateSector

def leftGate := crossing-deltaGuard
def rightGate := crossing+deltaGuard

theorem leftGate_in : unitPt leftGate := by
  unfold leftGate deltaGuard
  constructor <;> linarith only [crossing_range]

theorem rightGate_in : unitPt rightGate := by
  unfold rightGate deltaGuard
  constructor <;> linarith only [crossing_range]

theorem gate_offsets :
    -2/10^8≤shiftCost leftGate ∧ shiftCost leftGate≤ -6/10^9 ∧
    6/10^9≤shiftCost rightGate ∧ shiftCost rightGate≤2/10^8 := by
  have hl := intensity_diff crossing_unit leftGate_in
    (show leftGate≤crossing by unfold leftGate deltaGuard;linarith)
  have hr := intensity_diff rightGate_in crossing_unit
    (show crossing≤rightGate by unfold rightGate deltaGuard;linarith)
  rw [crossing_value] at hl hr
  unfold shiftCost
  unfold leftGate rightGate deltaGuard at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hl,hr]

theorem gate_window (x : ℝ) (h : x=leftGate ∨ x=rightGate) :
    unitPt x ∧ |shiftCost x|≤2/10^8 ∧
    31063016/10^7≤scaleAt x ∧ scaleAt x≤31063020/10^7 := by
  have hl : scaleAt leftGate=scaleAt crossing-2/10^8 := by
    unfold leftGate deltaGuard
    rw [scale_line,scale_line]
    ring
  have hr : scaleAt rightGate=scaleAt crossing+2/10^8 := by
    unfold rightGate deltaGuard
    rw [scale_line,scale_line]
    ring
  rcases h with rfl|rfl
  · refine ⟨leftGate_in,abs_le.mpr ⟨?_,?_⟩,?_,?_⟩ <;>
      linarith only [gate_offsets,gate_sharp,hl]
  refine ⟨rightGate_in,abs_le.mpr ⟨?_,?_⟩,?_,?_⟩ <;>
    linarith only [gate_offsets,gate_sharp,hr]

variable {M K L : Type} {D : SDevice M K L} {x : ℝ} {m n : M}

theorem opposite_balance (hl : limitAt D m leftGate) (hr : limitAt D n rightGate) :
    balance D n<0 ∧ 0<balance D m := by
  have ha := hl.2
  have hb := hr.2
  unfold tickGuard at ha hb
  obtain ⟨_,hu,hv,_⟩ := gate_offsets
  constructor
  · by_contra! hh
    have hi := mul_nonneg hh (by linarith only [hv] : 0≤shiftCost rightGate)
    nlinarith only [hi,hb,hv,angle_fee_nonneg D n rightGate]
  by_contra! hh
  have hi := mul_nonneg_of_nonpos_of_nonpos hh
    (by linarith only [hu] : shiftCost leftGate≤0)
  nlinarith only [hi,ha,hu,angle_fee_nonneg D m leftGate]

theorem gate_sector (h : x=leftGate ∨ x=rightGate) (hm : limitAt D m x) (r : Bool) :
    6131/10^4≤tilt (laneBeam D m r) ∧ tilt (laneBeam D m r)≤6136/10^4 := by
  obtain ⟨hx,hs,hl,hu⟩ := gate_window x h
  have he := universal_limit hm
  unfold tickGuard at he
  have ht := tiny_slope hx (show deficit x (laneBeam D m r)≤3/10^9 by
    linarith only [hs,he,fee_one D m x r,sq_nonneg (shiftCost x)])
  have hh : 50644948/10^7≤ intensity x ∧ intensity x≤50644954/10^7 := by
    unfold shiftCost at hs
    constructor <;> linarith only [abs_le.mp hs,middle_sharp]
  have hv : 0≤tilt (laneBeam D m r) := abs_nonneg _
  constructor <;> linarith only [abs_lt.mp ht,hl,hu,mul_le_mul_of_nonneg_right hh.1 hv,
    mul_le_mul_of_nonneg_right hh.2 hv]

end GateSector

section SideSector

theorem tangent_left {b : Direction} {x q c : ℝ} (h : scaleAt q≤scaleAt x)
    (ht : tilt b≤c) :
    radialDot x b≤ intensity q+(scaleAt x-scaleAt q)*c := by
  have hh := deficit_nonneg q b
  unfold deficit radialDot at hh
  unfold radialDot
  linarith only [hh,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h)]

theorem tangent_right {b : Direction} {x q c : ℝ} (h : scaleAt x≤scaleAt q)
    (ht : c≤tilt b) :
    radialDot x b≤ intensity q+(scaleAt x-scaleAt q)*c := by
  have hh := deficit_nonneg q b
  unfold deficit radialDot at hh
  unfold radialDot
  linarith only [hh,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h)]

theorem left_outer {b : Direction}
    (h : tilt b≤4474/10^4 ∨ 6131/10^4≤tilt b) :
    radialDot nearLeft b≤470504/10^5 := by
  rcases h with hl|hr
  · have he := tangent_left (x:=nearLeft) (q:=0)
      (by rw [near_left.2,scale_line];norm_num) hl
    rw [near_left.2,scale_line] at he
    change _≤weak+_ at he
    linarith only [he,weak_sharp]
  have he := tangent_right (x:=nearLeft) (q:=crossing)
    (by linarith only [near_left.2,gate_sharp]) hr
  rw [near_left.2,crossing_value] at he
  linarith only [he,middle_sharp,gate_sharp]

theorem right_outer {b : Direction}
    (h : tilt b≤6136/10^4 ∨ 7070/10^4≤tilt b) :
    radialDot nearRight b≤5324565/10^6 := by
  rcases h with hl|hr
  · have he := tangent_left (x:=nearRight) (q:=crossing)
      (by linarith only [near_right.2,gate_sharp]) hl
    rw [near_right.2,crossing_value] at he
    linarith only [he,middle_sharp,gate_sharp]
  have he := tangent_right (x:=nearRight) (q:=1)
    (by rw [near_right.2,scale_line];norm_num) hr
  rw [near_right.2,scale_line] at he
  change _≤strong+_ at he
  linarith only [he,strong_sharp]

variable {M K L : Type} {D : SDevice M K L} {m : M}

theorem left_sector (h : limitAt D m nearLeft) (r : Bool) :
    4474/10^4<tilt (laneBeam D m r) ∧ tilt (laneBeam D m r)<6131/10^4 := by
  by_contra hn
  have hh := left_outer (b:=laneBeam D m r) (by
    by_cases hl : tilt (laneBeam D m r)≤4474/10^4
    · exact Or.inl hl
    exact Or.inr (le_of_not_gt (fun hr => hn ⟨lt_of_not_ge hl,hr⟩)))
  have ht := universal_limit h
  have he := fee_one D m nearLeft r
  unfold tickGuard shiftCost at ht
  unfold deficit at he
  rw [abs_of_nonpos (show intensity nearLeft-middle≤0 by
    linarith only [middle_sharp,left_sharp])] at ht
  linarith only [hh,he,ht,left_sharp,middle_sharp,
    sq_nonneg (intensity nearLeft-middle+337/1000)]

theorem right_sector (h : limitAt D m nearRight) :
    ∃ r,6136/10^4<tilt (laneBeam D m r) ∧ tilt (laneBeam D m r)<7070/10^4 := by
  by_contra hn
  have hh (r : Bool) := right_outer (b:=laneBeam D m r) (by
    by_cases hl : tilt (laneBeam D m r)≤6136/10^4
    · exact Or.inl hl
    exact Or.inr (le_of_not_gt (fun hr => hn ⟨r,lt_of_not_ge hl,hr⟩)))
  have ht := universal_limit h
  unfold tickGuard shiftCost angleFee deficit at ht
  rw [abs_of_nonneg (show 0≤ intensity nearRight-middle by
    linarith only [middle_sharp,right_sharp])] at ht
  linarith only [hh false,hh true,ht,right_sharp,middle_sharp,
    sq_nonneg (intensity nearRight-middle-27/100)]

end SideSector

section SixBands

def bandIndex (b : Direction) : ℕ :=
  if tilt b≤4474/10^4 then 0 else
  if tilt b<6131/10^4 then 1 else
  if tilt b≤6136/10^4 then 2 else
  if 7070/10^4≤tilt b then 3 else 4

variable {b : Direction}

theorem band_weak (h : deficit 0 b≤3/10^9) : bandIndex b=0 := by
  rw [bandIndex,ite_eq_left (weak_sector h)]

theorem band_low (h : 4474/10^4<tilt b ∧ tilt b<6131/10^4) : bandIndex b=1 := by
  rw [bandIndex,ite_eq_right (not_le.mpr h.1),ite_eq_left h.2]

theorem band_gate (h : 6131/10^4≤tilt b ∧ tilt b≤6136/10^4) : bandIndex b=2 := by
  rw [bandIndex,ite_eq_right (by linarith only [h]),ite_eq_right (not_lt.mpr h.1),
    ite_eq_left h.2]

theorem band_strong (h : deficit 1 b≤3/10^9) : bandIndex b=3 := by
  have he := strong_sector h
  unfold bandIndex
  split_ifs <;> first | rfl | linarith

theorem band_high (h : 6136/10^4<tilt b ∧ tilt b<7070/10^4) : bandIndex b=4 := by
  unfold bandIndex
  split_ifs <;> first | rfl | linarith

structure ForcedBands {M K L : Type} (I : Panel M) (D : SDevice M K L) (e : Bool) where
  base : Fin 4 → M
  other : M
  high : M
  active : ∀ i,I.active (base i) e
  activeOther : I.active other e
  activeHigh : I.active high e
  seen : ∀ i r,bandIndex (laneBeam D (base i) r)=i.val
  seenOther : ∀ r,bandIndex (laneBeam D other r)=2
  seenHigh : ∃ r,bandIndex (laneBeam D high r)=4
  switch : ∃ r,alignedSlot D other r≠alignedSlot D (base 2) r

theorem force_bands {M K L : Type} [Fintype L] {D : SDevice M K L}
    {s e : Bool} {I : Panel M} (hl : Fintype.card L≤6) (h : spans I s)
    (hp : rawPriced I D fineCost) (he : enabled s e) : Nonempty (ForcedBands I D e) := by
  obtain ⟨u,hu⟩ := h _ he _ atZero
  obtain ⟨v,hv⟩ := h _ he _ atOne
  obtain ⟨j,hj⟩ := h _ he _ near_left.1
  obtain ⟨m,hm⟩ := h _ he _ leftGate_in
  obtain ⟨n,hn⟩ := h _ he _ rightGate_in
  obtain ⟨l,hl'⟩ := h _ he _ near_right.1
  obtain ⟨hc,ha,hb⟩ := endpoint_limits hl (raw_cost hp hu) (raw_cost hp hv)
  have h₀ := angle_limit hl hc leftGate_in (raw_cost hp hm)
  have h₁ := angle_limit hl hc rightGate_in (raw_cost hp hn)
  obtain ⟨z,hz⟩ := right_sector (angle_limit hl hc near_right.1 (raw_cost hp hl'))
  refine ⟨⟨![u,j,m,v],n,l,?_,hn.1,hl'.1,?_,fun r =>
    band_gate (gate_sector (Or.inr rfl) h₁ r),⟨z,band_high hz⟩,?_⟩⟩
  · intro i
    fin_cases i
    · exact hu.1
    · exact hj.1
    · exact hm.1
    exact hv.1
  · intro i r
    fin_cases i
    · exact band_weak ((fee_one D u 0 r).trans ha)
    · exact band_low (left_sector (angle_limit hl hc near_left.1 (raw_cost hp hj)) r)
    · exact band_gate (gate_sector (Or.inl rfl) h₀ r)
    exact band_strong ((fee_one D v 1 r).trans hb)
  change ∃ r,alignedSlot D n r≠alignedSlot D m r
  by_contra! hf
  linarith only [opposite_balance h₀ h₁,balance_same hf]

end SixBands

section BandRows

theorem two_outside {A X : Type} [Fintype X] {S : Finset A} {a b : A} (f : X → A)
    (hf : Function.Injective f) (hs : ∀ i,f i∈S) (ha : a∈S) (hb : b∈S)
    (hne : a≠b) (hua : ∀ i,f i≠a) (hub : ∀ i,f i≠b) :
    Fintype.card X+2≤S.card := by
  classical
  let T := Finset.univ.image f
  have he : a∉T := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact hua i hi
  have hd : b∉insert a T := by
    intro h
    rcases Finset.mem_insert.mp h with ht|ht
    · exact hne ht.symm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht
    exact hub i hi
  have hh : insert b (insert a T)⊆S := by
    refine Finset.insert_subset hb (Finset.insert_subset ha ?_)
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact hs i
  have hu := Finset.card_le_card hh
  rw [Finset.card_insert_of_notMem hd,Finset.card_insert_of_notMem he] at hu
  unfold T at hu
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ] at hu
  exact hu

variable {M K L : Type} {I : Panel M} {D : SDevice M K L} {e : Bool}

theorem forced_rows [Fintype M] (B : ForcedBands I D e) : 6≤(rows I e).card := by
  obtain ⟨z,hz⟩ := B.seenHigh
  obtain ⟨r,hr⟩ := B.switch
  have hi (i : Fin 4) : B.base i≠B.high := by
    intro he
    have hh := B.seen i z
    rw [he,hz] at hh
    omega
  have hj (i : Fin 4) : B.base i≠B.other := by
    intro he
    have hh := B.seen i r
    rw [he,B.seenOther] at hh
    have ha : i=2 := Fin.ext hh.symm
    subst i
    exact hr (by rw [he])
  rw [show 6=Fintype.card (Fin 4)+2 by decide]
  refine two_outside B.base ?_ (fun i => in_row.mpr (B.active i))
    (in_row.mpr B.activeOther) (in_row.mpr B.activeHigh) ?_ hj hi
  · intro i j he
    have hh := B.seen i r
    rw [he,B.seen] at hh
    exact Fin.ext hh.symm
  intro he
  rw [←he,B.seenOther] at hz
  omega

end BandRows

section TenTags

variable {M K L : Type} [Fintype M] {I : Panel M} {D : SDevice M K L} {e : Bool} {C : ℝ}

theorem forced_tags (B : ForcedBands I D e) (hp : priced I (chartOf D) C) :
    10≤ticketsUsed I (chartOf D) e := by
  classical
  obtain ⟨r,hr⟩ := B.switch
  obtain ⟨z,hz⟩ := B.seenHigh
  let f (q : Fin 4 × Bool) := alignedSlot D (B.base q.1) q.2
  let S := entries I (chartOf D) e false ∪ entries I (chartOf D) e true
  have hg (m : M) (b : Bool) (hm : I.active m e) : alignedSlot D m b∈S := by
    have he : alignedSlot D m b∈entries I (chartOf D) e b :=
      entry_iff.mpr ⟨m,hm,rfl⟩
    cases b
    · exact Finset.mem_union_left _ he
    exact Finset.mem_union_right _ he
  let g (k : K) := bandIndex (D.next k)
  have hb (q) : g (f q)=q.1.val := B.seen _ _
  have ho : g (alignedSlot D B.other r)=2 := B.seenOther r
  have hh : g (alignedSlot D B.high z)=4 := hz
  rw [ticketsUsed,←Finset.card_union_of_disjoint (entries_apart hp Bool.false_ne_true e e),
    show 10=Fintype.card (Fin 4 × Bool)+2 by decide]
  refine two_outside f ?_ (fun q => hg _ q.2 (B.active q.1))
    (hg _ r B.activeOther) (hg _ z B.activeHigh) ?_ ?_ ?_
  · intro i j hij
    have he := hb i
    rw [hij,hb] at he
    exact Prod.ext (Fin.ext he.symm)
      (stamped_same (z:=i.2) (u:=j.2) hp (B.active i.1) (B.active j.1) hij).2
  · intro he
    rw [he,hh] at ho
    omega
  · rintro ⟨i,t⟩ he
    have ht : t=r := (stamped_same (z:=t) (u:=r) hp (B.active i) B.activeOther he).2
    subst t
    have hi : i=2 := Fin.ext ((hb (i,r)).symm.trans ((congrArg g he).trans ho))
    subst i
    exact hr he.symm
  intro q he
  have hf := hb q
  rw [he,hh] at hf
  omega

theorem imposed [Fintype K] [Fintype L] {s : Bool} (hl : Fintype.card L≤6)
    (h : spans I s) (hp : rawPriced I D fineCost) :
    copies s 6≤Fintype.card M ∧ copies s 10≤Fintype.card K ∧ Fintype.card L=6 := by
  have hv := raw_chart hp (by linarith only [fine_range])
  obtain ⟨u,v,hu⟩ := take_corners h hp (e:=true) (Or.inr rfl) (by linarith only [fine_range])
  have he := palette_bound hu.1 hu.2.1
  rw [two_changes hl hu] at he
  obtain ⟨B⟩ := force_bands hl h hp (e:=true) (Or.inr rfl)
  have hb := forced_rows B
  have hc := forced_tags B hv
  cases s
  · exact ⟨hb.trans (Finset.card_le_univ _),hc.trans (entries_over hv true),le_antisymm hl he⟩
  obtain ⟨A⟩ := force_bands hl h hp (e:=false) (Or.inl rfl)
  have ha := forced_rows A
  have hd := forced_tags A hv
  have hm := rows_exclusive hv
  have hk := entries_joint hv
  simp only [copies,ite_true]
  omega

omit [Fintype M] in
theorem six_budget {s online : Bool} {m k l : ℕ} (hl : l≤6) (hc : C≤fineCost)
    (h : affordable online s m k l C) :
    copies s 6≤m ∧ copies s 10≤k ∧ l=6 := by
  obtain ⟨M',K',L',_,_,_,D',hm,hk,hl',hd⟩ := lift_cost h le_rfl le_rfl le_rfl hc
  obtain ⟨I',hi,_,hp⟩ := raw_envelope hd
  have hh := imposed (hl'.trans hl) hi hp
  omega

end TenTags

end Feedback

#print axioms Feedback.angle_limit
#print axioms Feedback.universal_limit
#print axioms Feedback.endpoint_limits
#print axioms Feedback.tiny_slope
#print axioms Feedback.weak_sector
#print axioms Feedback.strong_sector
#print axioms Feedback.leftGate_in
#print axioms Feedback.rightGate_in
#print axioms Feedback.gate_offsets
#print axioms Feedback.gate_window
#print axioms Feedback.opposite_balance
#print axioms Feedback.gate_sector
#print axioms Feedback.tangent_left
#print axioms Feedback.tangent_right
#print axioms Feedback.left_outer
#print axioms Feedback.right_outer
#print axioms Feedback.left_sector
#print axioms Feedback.right_sector
#print axioms Feedback.band_weak
#print axioms Feedback.band_low
#print axioms Feedback.band_gate
#print axioms Feedback.band_strong
#print axioms Feedback.band_high
#print axioms Feedback.force_bands
#print axioms Feedback.two_outside
#print axioms Feedback.forced_rows
#print axioms Feedback.forced_tags
#print axioms Feedback.imposed
#print axioms Feedback.six_budget

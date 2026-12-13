import TwoDisplacedThirds

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section OuterSplit

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}

def outerBill (c L : ℝ) := ((1-L)^2+(L-c)^2)/2

def thirdBill (c d L R C : ℝ) :=
  outerBill c L≤C ∧ outerBill d R≤C ∧ lens (-L) R (-c)≤C ∧ lens (-L) R d≤C

def thirdPrice (c d C : ℝ) :=
  ∃ L∈Set.Icc (39/100:ℝ) (41/100),∃ R∈Set.Icc (39/100:ℝ) (41/100),
    thirdBill c d L R C

theorem erase_outer (hl : c≤L) (hu : L≤1)
    (h₁ : lens p L 1≤C) (h₂ : lens p L c≤C) : outerBill c L≤C := by
  unfold lens at h₁ h₂
  unfold outerBill
  rcases le_total p (1+c-L) with he|he
  · have hh := pow_le_pow_left₀ (sub_nonneg.mpr hl) (show L-c≤1-p by linarith only [he]) 2
    linarith only [hh,h₁]
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr hu) (show 1-L≤p-c by linarith only [he]) 2
  linarith only [hh,h₂]

theorem lens_sign (a b x : ℝ) : lens (-a) (-b) (-x)=lens a b x := by
  unfold lens;ring

theorem recover_outer (hc : c∈Set.Icc (19/100:ℝ) (21/100))
    (hd : d∈Set.Icc (19/100:ℝ) (21/100))
    (hl : L∈Set.Icc (39/100:ℝ) (41/100)) (hr : R∈Set.Icc (39/100:ℝ) (41/100))
    (h₀ : lens p (-L) (-1)≤C) (h₁ : lens p (-L) (-c)≤C)
    (h₂ : lens (-L) R (-c)≤C) (h₃ : lens (-L) R d≤C)
    (h₄ : lens R q d≤C) (h₅ : lens R q 1≤C) :
    thirdPrice c d C := by
  refine ⟨L,hl,R,hr,erase_outer (by linarith only [hc.2,hl.1])
    (by linarith only [hl.2]) (p:= -p) ?_ ?_,
    erase_outer (by linarith only [hd.2,hr.1]) (by linarith only [hr.2])
      ((lens_symm q R _).trans_le h₅) ((lens_symm q R _).trans_le h₄),h₂,h₃⟩
  · rw [←lens_sign,neg_neg]
    exact h₀
  rw [←lens_sign,neg_neg]
  exact h₁

def edgeA (t : ℝ) := 1/5-t
def edgeB (same : Bool) (t : ℝ) := 1/5+(if same then t else -t)

theorem edge_limits (ht : fineSkew t) (same : Bool) :
    edgeA t∈Set.Icc (19/100:ℝ) (21/100) ∧
    edgeB same t∈Set.Icc (19/100:ℝ) (21/100) := by
  unfold edgeA edgeB
  split <;> exact ⟨⟨by linarith only [ht.1,ht.2],by linarith only [ht.1,ht.2]⟩,
    ⟨by linarith only [ht.1,ht.2],by linarith only [ht.1,ht.2]⟩⟩

end OuterSplit

section ThirdEdges

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}

theorem third_limits (h : linedUp Q 3 σ) (hs : σ≤3/1000) :
    -Q 1∈Set.Icc (39/100:ℝ) (41/100) ∧ Q 2∈Set.Icc (39/100:ℝ) (41/100) := by
  have hh := abs_le.mp (h 1 (by decide))
  have hv := abs_le.mp (h 2 (by decide))
  norm_num [knot,midpointAt,halfShift,vertical,horizontal,swing,denom,stride] at hh hv
  exact ⟨⟨by linarith only [hs,hh],by linarith only [hs,hh]⟩,
    ⟨by linarith only [hs,hv],by linarith only [hs,hv]⟩⟩

theorem skew_guard (ht : fineSkew t) (hg : CutsIn G) (hr : routeDomain true G 3)
    (h : localRange 3 σ) (hq : linedUp Q 3 σ)
    (hz : cutChain (skewDial same t) G Q z 3 (nearFloor 3 σ)) :
    z 1=1/3 ∧ z 2=2/3 := by
  have hd := h.2.1.1
  have hs := h.2.2
  norm_num [stepSize,denom] at hs
  have hv := shape_needed h (skew_dial ht same) hq hz
  have hw : orderWalls G z 3 := ⟨hz.origin,hz.limit,hz.walls,hz.moves⟩
  rw [joint_test (by positivity),third_form hw] at hv
  have he : 2/3*(4*σ)+(4*σ)^2≤1/100 := by nlinarith only [hd,hs]
  exact ⟨skew_lock_left ht hg hr (hz.walls 1 (by decide)) (hv.1.trans he),
    skew_lock_right ht hg hr (hz.walls 2 (by decide)) (hv.2.1.trans he)⟩

theorem skew_price (ht : fineSkew t) (hg : CutsIn G) (hr : routeDomain true G 3)
    (h : localRange 3 σ) (hq : linedUp Q 3 σ)
    (hz : cutChain (skewDial same t) G Q z 3 (nearFloor 3 σ)) :
    thirdPrice (edgeA t) (edgeB same t) (nearFloor 3 σ) := by
  obtain ⟨h₁,h₂⟩ := skew_guard ht hg hr h hq hz
  have hs := h.2.2
  norm_num [stepSize,denom] at hs
  obtain ⟨hl,hu⟩ := third_limits hq (by linarith only [hs])
  obtain ⟨hc,hd⟩ := edge_limits ht same
  have hh := skew_dial ht same
  have ha : ripple (skewDial same t (1/3))= -edgeA t := by rw [skew_left,edgeA];ring
  have hb : ripple (skewDial same t (2/3))=edgeB same t := skew_right _ _
  have h₀ : ripple (skewDial same t (z 0))= -1 := by rw [hz.origin,hh.2.2.1];norm_num [ripple]
  have h₃ : ripple (skewDial same t (z 3))=1 := by rw [hz.limit,hh.2.2.2];norm_num [ripple]
  refine recover_outer (p:=Q 0) (q:=Q 3) hc hd hl hu ?_ ?_ ?_ ?_ ?_ ?_
  · rw [neg_neg,←h₀];exact hz.enters 0 (by decide)
  · rw [neg_neg,←ha,←h₁];exact hz.exits 0 (by decide)
  · rw [neg_neg,←ha,←h₁];exact hz.enters 1 (by decide)
  · rw [neg_neg,←hb,←h₂];exact hz.exits 1 (by decide)
  · rw [←hb,←h₂];exact hz.enters 2 (by decide)
  rw [←h₃];exact hz.exits 2 (by decide)

end ThirdEdges

section ThirdNeeds

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]

def skewTrial (ht : fineSkew t) (same : Bool) (a : Facing J) (b : I → Bool)
    (M K U : Type) (C : ℝ) :=
  fogFits true (litFog (skew_dial ht same) a ∘ axisAt b) M K U (9/64*C)

def thirdCeiling : ℝ := 1/5+3/10000000

theorem third_corridor (h : 1/5≤C) (hu : C≤thirdCeiling) :
    ∃ σ,localRange 3 σ ∧ C=nearFloor 3 σ := by
  let σ := √(30*(C-1/5))
  have hh : σ^2=30*(C-1/5) := sq_sqrt (by linarith only [h])
  unfold thirdCeiling at hu
  have ht : σ≤3/1000 := le_of_sq_le_sq (by linarith only [hh,hu]) (by norm_num)
  refine ⟨σ,⟨by decide,⟨Real.sqrt_nonneg _,by linarith only [ht]⟩,?_⟩,?_⟩
  · norm_num [stepSize,denom]
    linarith only [ht]
  norm_num [nearFloor,denom,floorCost]
  linarith only [hh]

theorem third_base {a : Facing J} {ht : fineSkew t}
    (hb : Function.Surjective b) (hm : Fintype.card M=3) (hk : Fintype.card K=4)
    (h : skewTrial ht same a b M K U C) : 1/5≤C := by
  have hi := skew_dial ht same
  have hw := light_linear hi a
  have hn : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have hh := all_rail_lower hw hb (by omega) h
  rw [hm,hk,thin_target _ (by decide : 0<3) rfl le_rfl,←dial_min _ (by decide : 0<3),
    dialPrice,light_span hi] at hh
  norm_num [floorCost,denom] at hh
  linarith only [hh]

theorem third_required {a : Facing J} {ht : fineSkew t}
    (hb : Function.Surjective b) (hm : Fintype.card M=3) (hk : Fintype.card K=4)
    (hu : C≤thirdCeiling) (h : skewTrial ht same a b M K U C) :
    thirdPrice (edgeA t) (edgeB same t) C := by
  obtain ⟨σ,hs,he⟩ := third_corridor (third_base hb hm hk h) hu
  have hi := skew_dial ht same
  have hv : 9/64*C=dialPrice (light (skewDial same t)) (nearFloor 3 σ) := by
    rw [he,dialPrice,light_span hi];ring
  unfold skewTrial at h
  rw [hv] at h
  obtain ⟨G,hg,hr,Q,z,hq,hz⟩ := chain_required (light_linear hi a) hb hs hk h
  rw [light_decode hi] at hz
  rw [hm] at hr
  rw [he]
  exact skew_price ht hg hr hs hq hz

end ThirdNeeds

section ThirdCodes

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]

def thirdSlots (c d L R : ℝ) : ℕ → ℝ
  | 0 => -1-c+L
  | 1 => -L
  | 2 => R
  | _ => 1+d-R

theorem bill_points (h : thirdBill c d L R C) :
    let Q := thirdSlots c d L R
    linkPay Q 0 (-1)≤C ∧ linkPay Q 0 (-c)≤C ∧
    linkPay Q 1 (-c)≤C ∧ linkPay Q 1 d≤C ∧
    linkPay Q 2 d≤C ∧ linkPay Q 2 1≤C := by
  refine ⟨le_trans ?_ h.1,le_trans ?_ h.1,h.2.2.1,h.2.2.2,
    le_trans ?_ h.2.1,le_trans ?_ h.2.1⟩ <;>
    norm_num [linkPay,lens,thirdSlots,outerBill] <;> exact le_of_eq (by ring)

theorem third_deploy (ht : fineSkew t) (a : Facing J) (b : I → Bool)
    (hm : 3≤Fintype.card M) (hk : 4≤Fintype.card K) (hu : 8≤Fintype.card U)
    (h : thirdBill (edgeA t) (edgeB same t) L R C) :
    skewTrial ht same a b M K U C := by
  let Q := thirdSlots (edgeA t) (edgeB same t) L R
  have hi := skew_dial ht same
  have h₀ : ripple (skewDial same t (thirdsWalk 0))= -1 := by
    rw [third_walls.1,hi.2.2.1];norm_num [ripple]
  have h₁ : ripple (skewDial same t (thirdsWalk 1))= -edgeA t := by
    rw [show thirdsWalk 1=1/3 by norm_num [thirdsWalk],skew_left,edgeA];ring
  have h₂ : ripple (skewDial same t (thirdsWalk 2))=edgeB same t := by
    rw [show thirdsWalk 2=2/3 by norm_num [thirdsWalk],skew_right];rfl
  have h₃ : ripple (skewDial same t (thirdsWalk 3))=1 := by
    rw [third_walls.2.1,hi.2.2.2];norm_num [ripple]
  obtain ⟨p₀,p₁,p₂,p₃,p₄,p₅⟩ := bill_points h
  have hc : cutChain (unitLine (light (skewDial same t))) thirds Q thirdsWalk 3 C := by
    rw [light_decode hi]
    refine ⟨third_walls.1,third_walls.2.1,third_walls.2.2.1,third_walls.2.2.2,
      fun i hi => ?_,fun i hi => ?_⟩
    · interval_cases i
      · rw [h₀];exact p₀
      · rw [h₁];exact p₂
      rw [h₂];exact p₄
    interval_cases i
    · rw [h₁];exact p₁
    · rw [h₂];exact p₃
    rw [h₃];exact p₅
  have he : 9/64*C=dialPrice (light (skewDial same t)) C := by
    rw [dialPrice,light_span hi];ring
  have hp : 0≤C := le_trans (by unfold outerBill;positivity) h.1
  have hd : routeDomain true thirds (Fintype.card M) :=
    ⟨thirds_valid.2.1.trans hm,thirds_valid.2.2⟩
  unfold skewTrial
  rw [he]
  exact chain_deploy (light_linear hi a) b thirds_valid.1 hc hp hd hk hu

end ThirdCodes

section AntiValue

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]

def antiCost (t : ℝ) := 1/5+5/4*t^2

theorem anti_slots (t : ℝ) :
    thirdBill (edgeA t) (edgeB false t) (2/5+t/2) (2/5+t/2) (antiCost t) := by
  unfold thirdBill outerBill edgeA edgeB lens antiCost
  rw [ite_eq_right Bool.false_ne_true]
  exact ⟨le_of_eq (by ring),le_of_eq (by ring),le_of_eq (by ring),le_of_eq (by ring)⟩

theorem anti_center (h : thirdBill c c L R C) :
    outerBill c ((L+R)/2)≤C ∧ c^2+((L+R)/2)^2≤C := by
  unfold thirdBill outerBill lens at h
  unfold outerBill
  constructor
  · linarith only [h.1,h.2.1,sq_nonneg (L-R)]
  linarith only [h.2.2.1,h.2.2.2,sq_nonneg (L-R)]

theorem anti_floor (ht : fineSkew t) (h : thirdPrice (edgeA t) (edgeB false t) C) :
    antiCost t≤C := by
  obtain ⟨L,_,R,_,hh⟩ := h
  rw [show edgeB false t=edgeA t by norm_num [edgeB,edgeA,sub_eq_add_neg]] at hh
  obtain ⟨h₁,h₂⟩ := anti_center hh
  unfold outerBill edgeA at h₁
  unfold edgeA at h₂
  unfold antiCost
  rcases le_total ((L+R)/2) (2/5+t/2) with hu|hu
  · have h₃ := mul_nonneg (sub_nonneg.mpr hu)
      (show 0≤1+((1:ℝ)/5-t)-(L+R)/2-(2/5+t/2) by linarith only [hu,ht.2])
    linarith only [h₁,h₃]
  linarith only [h₂,pow_le_pow_left₀ (by linarith only [ht.1] : 0≤2/5+t/2) hu 2]

theorem anti_exact {ht : fineSkew t} {a : Facing J}
    (hb : Function.Surjective b) (hm : Fintype.card M=3) (hk : Fintype.card K=4)
    (hu : 8≤Fintype.card U) :
    skewTrial ht false a b M K U C ↔ antiCost t≤C := by
  constructor
  · intro h
    rcases le_total C thirdCeiling with hh|hh
    · exact anti_floor ht (third_required hb hm hk hh h)
    apply le_trans _ hh
    unfold antiCost thirdCeiling
    nlinarith only [ht.1,ht.2]
  intro h
  exact raise_risk (third_deploy ht a b hm.ge hk.ge hu (anti_slots t))
    (mul_le_mul_of_nonneg_left h (by norm_num))

end AntiValue

end Feedback

#print axioms Feedback.erase_outer
#print axioms Feedback.lens_sign
#print axioms Feedback.recover_outer
#print axioms Feedback.edge_limits
#print axioms Feedback.third_limits
#print axioms Feedback.skew_guard
#print axioms Feedback.skew_price
#print axioms Feedback.third_corridor
#print axioms Feedback.third_base
#print axioms Feedback.third_required
#print axioms Feedback.bill_points
#print axioms Feedback.third_deploy
#print axioms Feedback.anti_slots
#print axioms Feedback.anti_center
#print axioms Feedback.anti_floor
#print axioms Feedback.anti_exact

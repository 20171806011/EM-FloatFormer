import PinParent

/-! A non-generic calibration line for two noisy feedback reads. -/

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback.Pin

def alpha : ℝ := 53687091 / 134217728
def beta : ℝ := 80530637 / 134217728
def tau : ℝ := 14757395258967641292800 / 58028440134135733192491
def drift : ℝ := 1 / 134217729
def offset : ℝ := (1 + drift) * tau
def line (t : ℝ) (i : Fin (3-1)) : ℝ :=
  if i.val = 0 then t else offset - drift*t

def f (t : ℝ) := perturbed 3 (line t)
def A (x : ℝ) := 1000*x*(x-3/5)*(x-1)
def B (x : ℝ) := 1000*x*(x-2/5)*(x-1)
def R (x : ℝ) := A x - drift*B x

variable {x y t v : ℝ} {k m : ℕ}
variable {J I M K U : Type} [Fintype J] [Fintype M] [Fintype K] [Fintype U]
variable {a : Facing J} {s : I → Bool}

theorem line_ok (ht : unitPt t) : inSettings (n:=3) (line t) := by
  intro i
  unfold line
  split
  · exact ht
  unfold unitPt offset drift tau
  constructor <;> linarith only [ht.1, ht.2]

theorem tau_ok : unitPt tau := by norm_num [unitPt,tau]

theorem diag : ∀ i, line tau i = tau := by
  intro i
  unfold line offset
  split <;> ring

theorem law (ht : unitPt t) : dial (f t) :=
  perturbed_dial (by decide : 2≤3) (line_ok ht)

theorem d3 : denom true 3 = 10 := by norm_num [denom]
theorem sc3 : seamScale 3 = 16000 := by norm_num [seamScale,seamPower,d3]
theorem mu3 : seamMu 3 = 1/8192000000 := by norm_num [seamMu,sc3]
theorem nu3 : seamNu 3 = 1/524288000000 := by norm_num [seamNu,mu3,stepSize,d3]
theorem narrow (k : ℕ) : traceWidth 3 k ≤ 1/524288000000 := by
  rw [traceWidth,nu3]
  exact mul_le_of_le_one_right (by norm_num) (pix_zero _)

theorem floor_left : bottom true 3 1 = -1/5 := by
  norm_num [bottom,midpointAt,halfWidth,stride,vertical,horizontal,swing,d3]
theorem floor_right : bottom true 3 2 = 1/5 := by
  norm_num [bottom,midpointAt,halfWidth,stride,vertical,horizontal,swing,d3]

theorem poly3 (u : Fin (3-1) → ℝ) (x : ℝ) :
    seamPolynomial 3 u x = u 0*A x + u 1*B x := by
  have h₀ : (Finset.range (3+1)).erase 1 = {0,2,3} := by decide
  have h₁ : (Finset.range (3+1)).erase 2 = {0,1,3} := by decide
  have h₂ : seamBasis 3 0 x = A x := by
    change coreProd 3 ((Finset.range (3+1)).erase 1) x = _
    rw [h₀]
    norm_num [coreProd,d3,reference_zero,reference_one (by decide : 0<3),
      seamLeft,bottom,midpointAt,halfWidth,stride,vertical,horizontal,swing,A]
    ring
  have h₃ : seamBasis 3 1 x = B x := by
    change coreProd 3 ((Finset.range (3+1)).erase 2) x = _
    rw [h₁]
    norm_num [coreProd,d3,seamLeft,bottom,midpointAt,halfWidth,stride,vertical,horizontal,swing,B]
    ring
  unfold seamPolynomial
  rw [Fin.sum_univ_two,h₂,h₃]

theorem formula (t x : ℝ) :
    f t x = x + (t*R x + offset*B x)/8192000000 := by
  rw [f,perturbed,mu3,poly3]
  change x + 1/8192000000 * (t * A x + (offset - drift*t) * B x) = _
  unfold R
  ring

theorem pin (t : ℝ) : f t beta = 3/5 := by
  rw [formula]
  norm_num [R,A,B,beta,offset,drift,tau]

theorem hit : f tau alpha = 2/5 := by
  rw [formula]
  norm_num [R,A,B,alpha,offset,drift,tau]

theorem R_lip (hx : unitPt x) (hy : unitPt y) : |R x-R y| ≤ 16000 * |x-y| := by
  let u : Fin (3-1) → ℝ := fun i => if i.val=0 then 1 else -drift
  have hu (i) : |u i| ≤ 1 := by
    unfold u
    split <;> norm_num [drift,abs_of_nonpos]
  have h (z : ℝ) : seamPolynomial 3 u z = R z := by
    rw [poly3]
    change 1 * A z + (-drift)*B z = _
    unfold R
    ring
  have hl := poly_slope (by decide : 2≤3) zero_le_one hu hx hy
  rwa [h,h,sc3,mul_one] at hl

theorem mu_bound (ht : unitPt t) (hx : unitPt x) :
    |f t x - x| ≤ 1/512000 := by
  have h := perturbed_shift (by decide : 2≤3) (line_ok ht) hx
  rw [mu3, sc3] at h
  exact h.trans (by norm_num)

theorem sandwich (ht : unitPt t) (hx : unitPt x) (hy : unitPt y) :
    31/32*|x-y| ≤ |f t x-f t y| ∧ |f t x-f t y| ≤ 33/32*|x-y| := by
  have h : |f t x-f t y-(x-y)| ≤ 1/32*|x-y| :=
    warped_error (by decide : 2≤3) (line_ok ht) hx hy
  have hh := abs_sub_abs_le_abs_sub (x-y) (f t x-f t y)
  rw [abs_sub_comm (x-y) (f t x-f t y)] at hh
  constructor
  · linarith only [hh,h]
  linarith only [abs_sub_abs_le_abs_sub (f t x-f t y) (x-y),h]

def eligible (k : ℕ) (t x y : ℝ) :=
  unitPt t ∧ unitPt x ∧ unitPt y ∧
  |f t x-2/5| ≤ traceWidth 3 k ∧ |f t y-3/5| ≤ traceWidth 3 k ∧
  |f t x+f t y-1| ≤ traceWidth 3 k ^ 2/96

theorem transverse (h : eligible k t x y) : 47 ≤ R x+R y := by
  obtain ⟨ht,hx,hy,hu,hv,_⟩ := h
  have h₁ := R_lip hx (show unitPt (2/5) by norm_num [unitPt])
  have h₂ := R_lip hy (show unitPt (3/5) by norm_num [unitPt])
  have r₁ : R (2/5) = 48 := by norm_num [R,A,B,drift]
  have r₂ : -1/10 ≤ R (3/5) := by norm_num [R,A,B,drift]
  have h₃ : |x-2/5| ≤ 1/400000 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (mu_bound ht hx),abs_le.mp hu,narrow k]
  have h₄ : |y-3/5| ≤ 1/400000 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (mu_bound ht hy),abs_le.mp hv,narrow k]
  linarith only [r₁,r₂,h₃,h₄,abs_le.mp h₁,abs_le.mp h₂]

theorem diameter (h : eligible k t x y) (h' : eligible k v x y) :
    |t-v| ≤ pix k ^ 2 / 75698798592000000 := by
  have hl := mul_le_mul_of_nonneg_left (transverse h) (abs_nonneg (t-v))
  have hh := h.2.2.2.2.2
  have hh' := h'.2.2.2.2.2
  have hp := abs_sub_le (f t x+f t y) 1 (f v x+f v y)
  rw [abs_sub_comm 1] at hp
  have hq := hp.trans (add_le_add hh hh')
  rw [show f t x+f t y-(f v x+f v y) = (t-v)*(R x+R y)/8192000000 by
    simp only [formula];ring,abs_div,abs_mul,abs_of_pos (show 0<R x+R y by
    linarith only [transverse h]),abs_of_pos (by norm_num : (0:ℝ)<8192000000),traceWidth,nu3] at hq
  linarith only [hl,hq]

/-- A sharp dual of the six endpoint tangent inequalities. -/
theorem dual {e u : ℕ→ℝ} {v : ℝ} (h : slopeLaw 3 e u v) : |e 1+e 2|≤2*v := by
  have h₀ := h.left 0 (by decide)
  have h₁ := h.right 0 (by decide)
  have h₂ := h.left 1 (by decide)
  have h₃ := h.right 1 (by decide)
  have h₄ := h.left 2 (by decide)
  have h₅ := h.right 2 (by decide)
  norm_num [leftSlope,rightSlope,swing,h.start,h.stop] at h₀ h₁ h₂ h₃ h₄ h₅
  apply abs_le.mpr
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄,h₅]

theorem necessary (hb : Function.Surjective s) (hk : Fintype.card K=4)
    (h : settingFits (n:=3) (by decide) a s M K U k (line t)) :
    ∃ G : Finset ℝ, CutsIn G ∧ Forward G ∧ G.card+1 ≤ Fintype.card M ∧
      ∃ x∈G, ∃ y∈G, eligible k t x y := by
  obtain ⟨hu,ht⟩ := h
  have hd := perturbed_dial (by decide : 2≤3) hu
  have hw := width_scale (by decide : 2≤3) k
  have hrange : localRange 3 (traceWidth 3 k/4) :=
    ⟨by decide,⟨by linarith only [hw.1.1],by linarith only [hw.1.2]⟩,by linarith only [hw.2.2]⟩
  have heq : tubeCost (light (perturbed 3 (line t))) 3 ((traceWidth 3 k)^2/(16*(3:ℕ)*denom true 3)) =
      dialPrice (light (perturbed 3 (line t))) (nearFloor 3 (traceWidth 3 k/4)) := by
    unfold tubeCost nearFloor
    congr 2
    ring
  rw [heq] at ht
  obtain ⟨G,hg,hr,q,z,hq,hc⟩ := chain_required (light_linear hd a) hb hrange hk ht
  rw [light_decode hd] at hc
  have hz : orderWalls G z 3 := ⟨hc.origin,hc.limit,hc.walls,hc.moves⟩
  have hs := shape_needed hrange hd hq hc
  rw [show 4*(traceWidth 3 k/4)=traceWidth 3 k by ring] at hs
  have hdual := dual (slope_required hd (by decide : 2≤3) hc)
  change |wallShift (f t) z 3 1 + wallShift (f t) z 3 2|≤_ at hdual
  norm_num [wallShift,ripple,floor_left,floor_right,margin] at hdual
  have hm := walls_member hz
  have h₁ : z 1 ∈ G := hm 0
  have h₂ : z 2 ∈ G := hm 1
  have h₀ : wallShift (f t) z 3 0=0 := by
    rw [wallShift,hz.1,show f t 0=0 from hd.2.2.1,ripple,start_bottom]; ring
  have h₃ : wallShift (f t) z 3 3=0 := by
    rw [wallShift,hz.2.1,show f t 1=1 from hd.2.2.2,ripple,end_bottom (by decide)]; ring
  have he := (joint_three h₀ h₃).mp ((joint_test hw.1.1.le).mp hs)
  simp only [wallShift,ripple,floor_left,floor_right] at he
  have hδ := mul_le_of_le_one_right hw.1.1.le hw.1.2
  refine ⟨G,hg,hr.2 rfl,hr.1,z 1,h₁,z 2,h₂,show unitPt t from hu 0,
    listed_unit hg (hz.2.2.1 _ (by decide : 1≤3)),listed_unit hg (hz.2.2.1 _ (by decide : 2≤3)),
    abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · constructor <;> linarith only [abs_le.mp he.1,hδ,hw.1.1]
  · constructor <;> linarith only [abs_le.mp he.2.1,hδ,hw.1.1]
  constructor <;> linarith only [abs_le.mp hdual]

end Feedback.Pin
end

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback.Pin

variable {x y t v d : ℝ} {k m j : ℕ} {G : Finset ℝ}
variable {J I M K U : Type} [Fintype J] [Fintype M] [Fintype K] [Fintype U]

def names (a : Facing J) (s : I → Bool) (K U : Type) (t : ℝ) (k : ℕ) :=
  settingNames (by decide : 2≤3) a s K U (line t) k

def gates (x : ℝ) (i : ℕ) : ℝ :=
  if i=0 then 0 else if i=1 then x else if i=2 then beta else 1

theorem order_ok (hx : x∈G) (hy : beta∈G) (hx' : 0<x) (hy' : x<beta) :
    orderWalls G (gates x) 3 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [gates,Listed,hx,hy]
  intro i hi
  interval_cases i <;> norm_num [gates,hx',hy',show beta<1 by norm_num [beta]]

theorem compile_pinned (a : Facing J) (s : I → Bool) (ht : unitPt t) (hd : unitPt d)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U)
    (hg : CutsIn G) (hf : Forward G) (hm : G.card+1 ≤ Fintype.card M)
    (hx : x∈G) (hy : beta∈G) (hy' : x<beta)
    (he : 2*|f t x-2/5| ≤ d^2) :
    fogFits true (litFog (law ht) a ∘ axisAt s) M K U (tubeCost (light (f t)) 3 (11*d^2)) := by
  refine corridor_compiler (light_linear (law ht) a) s (by decide : 0<3) hd hk hu
    ⟨G,hg,⟨hm,fun _ => hf⟩,gates x,order_ok hx hy (hg _ hx).1 hy',?_⟩
  rw [light_decode (law ht)]
  have h₀ : wallShift (f t) (gates x) 3 0=0 := by
    change ripple (f t 0)-bottom true 3 0=0
    rw [(law ht).2.2.1,ripple,start_bottom];ring
  have h₃ : wallShift (f t) (gates x) 3 3=0 := by
    change ripple (f t 1)-bottom true 3 3=0
    rw [(law ht).2.2.2,ripple,end_bottom (by decide)];ring
  rw [joint_test hd.1, joint_three h₀ h₃]
  have h₁ : wallShift (f t) (gates x) 3 1 = 2*(f t x-2/5) := by
    change ripple (f t x)-bottom true 3 1=_
    rw [floor_left,ripple]; ring
  have h₂ : wallShift (f t) (gates x) 3 2 = 0 := by
    change ripple (f t beta)-bottom true 3 2=_
    rw [floor_right,pin,ripple]; ring
  rw [h₁,h₂,add_zero,abs_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨by linarith only [he,hd.1],by linarith only [hd.1,sq_nonneg d],
    by linarith only [he,sq_nonneg d]⟩

theorem paid (a : Facing J) (s : I → Bool) (ht : unitPt t)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U)
    (hg : CutsIn G) (hf : Forward G) (hm : G.card+1 ≤ m)
    (hx : x∈G) (hy : beta∈G) (hy' : x<beta)
    (he : 2*|f t x-2/5| ≤ (traceWidth 3 k/128)^2) :
    names a s K U t k ≤ m := by
  have hd : unitPt (traceWidth 3 k / 128) := by
    have h := (width_scale (by decide : 2≤3) k).1
    constructor <;> linarith only [h.1,h.2]
  have hh := compile_pinned a s ht hd hk hu hg hf (hm.trans_eq (Fintype.card_fin m).symm) hx hy hy' he
  refine price_at (show settingFits (n:=3) (by decide) a s (Fin m) K U k (line t) from
    ⟨line_ok ht,raise_risk hh ?_⟩)
  rw [tubeCost,tubeCost,d3]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (by norm_num; linarith only [sq_nonneg (traceWidth 3 k)] :
    11*(traceWidth 3 k/128)^2 ≤ traceWidth 3 k^2/(16*(3:ℕ)*10:ℝ)) _) (by positivity)

theorem alpha_round : roundedGate alpha 27 = alpha := by
  have hh : ⌊(2:ℝ)^27*alpha⌋ = 53687091 := Int.floor_eq_iff.mpr (by norm_num [alpha])
  rw [roundedGate,hh];norm_num [alpha]

theorem beta_round : roundedGate beta 27 = beta := by
  have hh : ⌊(2:ℝ)^27*beta⌋ = 80530637 := Int.floor_eq_iff.mpr (by norm_num [beta])
  rw [roundedGate,hh];norm_num [beta]

theorem beta_in : beta ∈ cutOrbit beta 27 := by
  have h := rounded_included (x:=beta) (by norm_num [beta]) (by norm_num [beta]) 27
  rw [beta_round] at h
  exact (Finset.mem_insert.mp h).resolve_left (by norm_num [beta])

theorem alpha_in : alpha ∈ cutOrbit alpha 27 := by
  have h := rounded_included (x:=alpha) (by norm_num [alpha]) (by norm_num [alpha]) 27
  rw [alpha_round] at h
  exact (Finset.mem_insert.mp h).resolve_left (by norm_num [alpha])

theorem overlap : (cutOrbit alpha 27 ∪ cutOrbit beta 27).card+1 ≤ 54 := by
  have hl : (1/2:ℝ) ∈ cutOrbit alpha 27 := by
    have hh := orbit_included alpha (by decide : 26 ≤ 27)
    have hz : stripDigit (roundedGate alpha 27) 26=1/2 := by
      rw [alpha_round,stripDigit,show ⌊(2:ℝ)^26*alpha⌋ = 26843545 from
        Int.floor_eq_iff.mpr (by norm_num [alpha])]; norm_num [alpha]
    rw [hz] at hh
    exact (Finset.mem_insert.mp hh).resolve_left (by norm_num)
  have hr : (1/2:ℝ) ∈ cutOrbit beta 27 := by
    have hh := orbit_included beta (by decide : 26 ≤ 27)
    have hz : stripDigit (roundedGate beta 27) 26=1/2 := by
      rw [beta_round,stripDigit,show ⌊(2:ℝ)^26*beta⌋ = 40265318 from
        Int.floor_eq_iff.mpr (by norm_num [beta])]; norm_num [beta]
    rw [hz] at hh
    exact (Finset.mem_insert.mp hh).resolve_left (by norm_num)
  have h₀ := Finset.card_pos.mpr ⟨_,Finset.mem_inter.mpr ⟨hl,hr⟩⟩
  have h₁ := Finset.card_union_add_card_inter (cutOrbit alpha 27) (cutOrbit beta 27)
  have h₂ := orbit_capacity alpha 27
  have h₃ := orbit_capacity beta 27
  omega

theorem at_floor (a : Facing J) (s : I → Bool)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U) :
    fogFits true (litFog (law tau_ok) a ∘ axisAt s) (Fin 54) K U (9/320) := by
  have hh := compile_pinned a s tau_ok (show unitPt 0 by norm_num [unitPt]) hk hu
    (cuts_in_union (orbit_inside alpha 27) (orbit_inside beta 27))
    (forward_union (orbit_forward alpha 27) (orbit_forward beta 27))
    (overlap.trans_eq (Fintype.card_fin 54).symm) (Finset.mem_union_left _ alpha_in)
    (Finset.mem_union_right _ beta_in) (by norm_num [alpha,beta]) (by rw [hit];norm_num)
  norm_num [tubeCost,dialPrice,light_span (law tau_ok),floorCost,d3] at hh
  exact hh

theorem at_tau (a : Facing J) (s : I → Bool)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U) (k : ℕ) :
    names a s K U tau k ≤ 54 :=
  paid a s tau_ok hk hu (cuts_in_union (orbit_inside alpha 27) (orbit_inside beta 27))
    (forward_union (orbit_forward alpha 27) (orbit_forward beta 27))
    overlap (Finset.mem_union_left _ alpha_in) (Finset.mem_union_right _ beta_in)
    (by norm_num [alpha,beta]) (by rw [hit,sub_self,abs_zero,mul_zero];exact sq_nonneg _)

theorem precision (k : ℕ) :
    33/16*pix (2*k+93) ≤ (traceWidth 3 k/128)^2 := by
  rw [two_mul,pixel_product,pixel_product,traceWidth,nu3]
  norm_num [show pix 93=1/9903520314283042199192993792 by norm_num [pix]]
  linarith only [sq_nonneg (pix k)]

def root (t : ℝ) := pullMark (f t) (2/5)

theorem root_law (ht : unitPt t) :
    unitPt (root t) ∧ f t (root t) = 2/5 :=
  pullMark_in (law ht) (by norm_num [unitPt])

theorem round_paid (a : Facing J) (s : I → Bool)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U) (ht : unitPt t)
    (he : root t-roundedGate (root t) j ≤ pix (2*k+93)) :
    names a s K U t k ≤ j+28 := by
  obtain ⟨hx,hr⟩ := root_law ht
  have hl := abs_le.mp (mu_bound ht hx)
  have hh := rounded_distance (root t) j
  have hp := pix_le (by omega : 3≤2*k+93)
  have h₁ : 0<roundedGate (root t) j := by
    norm_num [show pix 3=1/8 by norm_num [pix]] at hp
    linarith only [hl,hr,hp,he]
  have h₂ : roundedGate (root t) j<beta := by
    unfold beta
    linarith only [hl,hr,hh.1]
  have h₃ : root t<1 := by linarith only [hl,hr]
  have ha := (Finset.mem_insert.mp (rounded_included hx.1 h₃ j)).resolve_left h₁.ne'
  have hq := (Finset.card_union_le (cutOrbit (root t) j) (cutOrbit beta 27)).trans
    (Nat.add_le_add (orbit_capacity _ _) (orbit_capacity _ _))
  refine paid a s ht hk hu (cuts_in_union (orbit_inside _ _) (orbit_inside _ _))
    (forward_union (orbit_forward _ _) (orbit_forward _ _))
    (Nat.succ_le_succ hq) (Finset.mem_union_left _ ha) (Finset.mem_union_right _ beta_in) h₂ ?_
  have hs := (sandwich ht hx (show unitPt (roundedGate (root t) j) from
    ⟨h₁.le,h₂.le.trans (by norm_num [beta])⟩)).2
  rw [hr,abs_of_nonneg hh.1,abs_sub_comm (2/5)] at hs
  linarith only [hs,he,precision k]

theorem upper (a : Facing J) (s : I → Bool)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U) (ht : unitPt t) (k : ℕ) :
    names a s K U t k ≤ 2*k+121 :=
  round_paid a s hk hu ht (rounded_distance (root t) (2*k+93)).2

end Feedback.Pin
end

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback.Pin

variable {x y r s t d : ℝ} {i j k m n : ℕ} {G : Finset ℝ}
variable {J I M K U : Type} [Fintype J] [Fintype M] [Fintype K] [Fintype U]

def sameFract (x r : ℝ) := ∃ p : ℤ, 5*x = p + r

theorem lift_mod (h : sameFract x r) (i : ℕ) :
    sameFract (stripDigit x i) (2^i*r) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨2^i*p - 5*⌊(2:ℝ)^i*x⌋,?_⟩
  unfold stripDigit
  push_cast
  linarith only [congrArg (fun v : ℝ => (2:ℝ)^i*v) hp]

theorem forbidden (h : sameFract x r) (g : sameFract y s)
    (hl : r<s) (hh : s-r<1) : x≠y := by
  rintro rfl
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  have h₁ : q < p := by exact_mod_cast (show (q:ℝ)<p by linarith only [hp,hq,hl])
  have h₂ : p < q+1 := by exact_mod_cast (show (p:ℝ)<q+1 by linarith only [hp,hq,hh])
  omega

theorem zero_mod : sameFract 0 0 := ⟨0,by norm_num⟩

theorem self_exclusion (h : sameFract x r) (hr : r≠0)
    (hb : ∀ a, a<n → |(2:ℝ)^a*r| < 1) :
    Set.InjOn (stripDigit x) ↑(Finset.range n) := by
  have h₁ (i j : ℕ) (hi : i<j) (hj : j<n) : stripDigit x i ≠ stripDigit x j := by
    have hp := pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) hi
    have he := abs_lt.mp (hb j hj)
    rcases hr.lt_or_gt with hl|hl
    · exact (forbidden (lift_mod h j) (lift_mod h i) (mul_lt_mul_of_neg_right hp hl)
        (by linarith only [he,mul_neg_of_pos_of_neg (show (0:ℝ)<2^i by positivity) hl])).symm
    exact forbidden (lift_mod h i) (lift_mod h j) (mul_lt_mul_of_pos_right hp hl)
      (by linarith only [he,mul_pos (show (0:ℝ)<2^i by positivity) hl])
  intro i hi j hj hq
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (h₁ _ _ h' (Finset.mem_range.mp hj) hq).elim
  · exact h'
  exact (h₁ _ _ h' (Finset.mem_range.mp hi) hq.symm).elim

def shadows (x : ℝ) (n : ℕ) := (Finset.range n).image (stripDigit x)

theorem shadow_count (h : sameFract x r) (hr : r≠0)
    (hb : ∀ a, a<n → |(2:ℝ)^a*r| < 1) : (shadows x n).card=n := by
  rw [shadows,Finset.card_image_of_injOn (self_exclusion h hr hb),Finset.card_range]

theorem shadow_subset (h : sameFract x r) (hr : r≠0)
    (hb : ∀ a, a<n → |(2:ℝ)^a*r| < 1)
    (hg : CutsIn G) (hf : Forward G) (hx : x∈G) :
    shadows x n ⊆ G := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  have he := abs_lt.mp (hb i (Finset.mem_range.mp hi))
  apply (Finset.mem_insert.mp (wall_orbit hg hf hx i)).resolve_left
  rcases hr.lt_or_gt with hl|hl
  · exact forbidden (lift_mod h i) zero_mod (mul_neg_of_pos_of_neg (by positivity) hl)
      (by linarith only [he])
  exact (forbidden zero_mod (lift_mod h i) (mul_pos (by positivity) hl)
    (by linarith only [he])).symm

def band (x y : ℝ) :=
  |x-alpha| ≤ 1/100000000000 ∧ |y-beta| ≤ 1/100000000000

theorem R_alpha : 47 ≤ R alpha ∧ R alpha ≤ 49 := by
  norm_num [R,A,B,alpha,drift]

theorem response (t : ℝ) :
    |f t alpha - 2/5| = |t-tau| * R alpha/8192000000 := by
  rw [←hit,formula,formula,show alpha+(t*R alpha+offset*B alpha)/8192000000-
    (alpha+(tau*R alpha+offset*B alpha)/8192000000)=(t-tau)*R alpha/8192000000 by ring,
    abs_div,abs_mul,abs_of_pos (show 0<R alpha by linarith only [R_alpha]),
    abs_of_pos (by norm_num : (0:ℝ)<8192000000)]

theorem close (h : eligible k t x y) (hv : |t-tau| ≤ 1/1000) : band x y := by
  obtain ⟨ht,h₁,h₂,he,hi,_⟩ := h
  have hx' := (sandwich ht h₁ (show unitPt alpha by norm_num [unitPt,alpha])).1
  have hy' := (sandwich ht h₂ (show unitPt beta by norm_num [unitPt,beta])).1
  have hh := abs_sub_le (f t x) (2/5) (f t alpha)
  rw [abs_sub_comm (2/5),response] at hh
  rw [pin] at hy'
  have hq := mul_le_mul hv R_alpha.2 (by linarith only [R_alpha]) (by norm_num)
  constructor
  · linarith only [hx',hh,he,narrow k,hq]
  linarith only [hy',hi,narrow k]

theorem band_bounds (h : band x y) :
    5*x-2 < 0 ∧ 0 < 5*y-3 ∧
    (∀ a : ℕ, a<27 → |(2:ℝ)^a*(5*x-2)| < 3/5) ∧
    (∀ a : ℕ, a<26 → |(2:ℝ)^a*(5*y-3)| < 3/10) := by
  have ha := abs_le.mp h.1
  have hb := abs_le.mp h.2
  unfold alpha at ha
  unfold beta at hb
  let r : ℝ := 5*x-2
  let s : ℝ := 5*y-3
  have hr : r<0 := by unfold r;linarith only [ha]
  have hs : 0<s := by unfold s;linarith only [hb]
  have hu (a : ℕ) (hi : a<27) : |(2:ℝ)^a*r| < 3/5 := by
    rw [abs_mul,abs_of_pos (show (0:ℝ)<2^a by positivity),abs_of_neg hr]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show a≤26 by omega)) (neg_nonneg.mpr hr.le)) ?_
    unfold r
    linarith only [ha]
  have hv (a : ℕ) (hi : a<26) : |(2:ℝ)^a*s| < 3/10 := by
    rw [abs_mul,abs_of_pos (show (0:ℝ)<2^a by positivity),abs_of_pos hs]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show a≤25 by omega)) hs.le) ?_
    unfold s
    linarith only [hb]
  exact ⟨hr,hs,hu,hv⟩

theorem filled (hg : CutsIn G) (hf : Forward G) (hx : x∈G) (hy : y∈G)
    (h : band x y) :
    53 ≤ G.card ∧ (G.card ≤ 53 → G=shadows x 27 ∪ shadows y 26) := by
  let r : ℝ := 5*x-2
  let s : ℝ := 5*y-3
  have hxr : sameFract x r := ⟨2,by unfold r;push_cast;ring⟩
  have hys : sameFract y s := ⟨3,by unfold s;push_cast;ring⟩
  obtain ⟨hr,hs,hu,hv⟩ := band_bounds h
  have hl (a : ℕ) (hi : a<27) : |(2:ℝ)^a*r| < 1 := (hu a hi).trans (by norm_num)
  have hh (a : ℕ) (hi : a<26) : |(2:ℝ)^a*s| < 1 := (hv a hi).trans (by norm_num)
  have hd : Disjoint (shadows x 27) (shadows y 26) := by
    rw [Finset.disjoint_left]
    intro a hxa hya
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hxa
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hya
    have ht₁ := mul_neg_of_pos_of_neg (show (0:ℝ)<2^i by positivity) hr
    have ht₂ := mul_pos (show (0:ℝ)<2^j by positivity) hs
    exact forbidden (lift_mod hxr i) (lift_mod hys j) (ht₁.trans ht₂)
      (by linarith only [abs_lt.mp (hu i (Finset.mem_range.mp hi)),
        abs_lt.mp (hv j (Finset.mem_range.mp hj))]) he.symm
  have ht' := Finset.union_subset
    (shadow_subset hxr hr.ne hl hg hf hx) (shadow_subset hys hs.ne' hh hg hf hy)
  have hx' : (shadows x 27 ∪ shadows y 26).card = 53 := by
    rw [Finset.card_union_of_disjoint hd,shadow_count hxr hr.ne hl,shadow_count hys hs.ne' hh]
  exact ⟨hx'.symm.trans_le (Finset.card_le_card ht'),fun h' =>
    (Finset.eq_of_subset_of_card_le ht' (h'.trans_eq hx'.symm)).symm⟩

theorem exact_54 (a : Facing J) {s : I → Bool} (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8 ≤ Fintype.card U) (k : ℕ) :
    names a s K U tau k = 54 := by
  apply Nat.le_antisymm (at_tau a s hk.ge hu k)
  obtain ⟨G,hg,hf,hm,x,hx,y,hy,h⟩ := necessary hb hk
    (price_attains (by decide : 2≤3) a s (line_ok tau_ok) hk.ge hu k)
  rw [Fintype.card_fin] at hm
  exact (Nat.succ_le_succ (filled hg hf hx hy (close h (by norm_num))).1).trans hm

end Feedback.Pin
end

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback.Pin

variable {x y r t : ℝ} {i j k m n : ℕ} {G : Finset ℝ}
variable {J I M K U : Type} [Fintype J] [Fintype M] [Fintype K] [Fintype U]

theorem integral_small {z : ℤ} (h : |(z:ℝ)|<1) : z=0 := by
  have hl := abs_lt.mp h
  have hp : -1<z := by exact_mod_cast hl.1
  have hq : z<1 := by exact_mod_cast hl.2
  omega

theorem far {b : ℕ} (hu : ¬5 ∣ b) (hv : |(2:ℝ)^i*(5*x-b)| < 3/5)
    (z : ℤ) : ¬ |stripDigit x i-z| < 1/20 := by
  intro h
  let w : ℤ := ⌊(2:ℝ)^i*x⌋+z
  have h' : |(2:ℝ)^i*x-w|<1/20 := by
    unfold w
    rw [Int.cast_add,←sub_sub]
    exact h
  have he : |((((2^i*b:ℕ):ℤ)-5*w:ℤ):ℝ)| < 1 := by
    push_cast
    exact abs_lt.mpr ⟨by linarith only [abs_lt.mp h',abs_lt.mp hv],
      by linarith only [abs_lt.mp h',abs_lt.mp hv]⟩
  have hd : (5:ℤ) ∣ ((2^i*b:ℕ):ℤ) := ⟨w,sub_eq_zero.mp (integral_small he)⟩
  have hd' : 5 ∣ 2^i*b := by exact_mod_cast hd
  have hp := Nat.prime_iff.mp (by decide : Nat.Prime 5)
  exact (by decide : ¬(5:ℕ) ∣ 2) (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd').resolve_right hu))

theorem terminates (hg : CutsIn G) (hf : Forward G) (hx : x∈G)
    (hw : ∀ v∈G,∀ z : ℤ,¬ |v-z|<1/20)
    (hr : |x-r| ≤ 1/100000000000) (q : ℤ) (hq : (2:ℝ)^27*r=q) : x=r := by
  let z : ℤ := q - ⌊(2:ℝ)^27*x⌋
  have h : |stripDigit x 27-z|<1/20 := by
    unfold stripDigit z
    rw [Int.cast_sub,←hq]
    exact abs_lt.mpr ⟨by linarith only [abs_le.mp hr],by linarith only [abs_le.mp hr]⟩
  have hh := (Finset.mem_insert.mp (wall_orbit hg hf hx 27)).resolve_right
    (fun hv => hw _ hv z h)
  rw [hh,zero_sub,abs_neg] at h
  have hz : q-⌊(2:ℝ)^27*x⌋=0 :=
    integral_small (z:=z) (h.trans (by norm_num))
  unfold stripDigit at hh
  rw [←sub_eq_zero.mp hz] at hh
  linarith only [hh,hq]

theorem locked (hg : CutsIn G) (hf : Forward G) (hx : x∈G) (hy : y∈G)
    (h : band x y) (hm : G.card ≤ 53) : x=alpha ∧ y=beta := by
  have hw (v : ℝ) (hv : v∈G) (z : ℤ) : ¬ |v-z| < 1/20 := by
    rw [(filled hg hf hx hy h).2 hm] at hv
    obtain ⟨_,_,hl,hr⟩ := band_bounds h
    rcases Finset.mem_union.mp hv with hh|hh
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
      apply far (b:=2) (by decide)
      simpa using hl i (Finset.mem_range.mp hi)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
    apply far (b:=3) (by decide)
    simpa using (hr i (Finset.mem_range.mp hi)).trans (by norm_num : (3:ℝ)/10<3/5)
  exact ⟨terminates hg hf hx hw h.1 53687091 (by norm_num [alpha]),
    terminates hg hf hy hw h.2 80530637 (by norm_num [beta])⟩

theorem pinned_lower (a : Facing J) {s : I → Bool} (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8 ≤ Fintype.card U) (ht : unitPt t)
    (hv : |t-tau| ≤ 1/1000) (k : ℕ) :
    54 ≤ names a s K U t k ∧
    (names a s K U t k ≤ 54 → |t-tau| * R alpha ≤ 8192000000*traceWidth 3 k^2/96) := by
  obtain ⟨G,hg,hf,hm,x,hx,y,hy,h⟩ := necessary hb hk
    (price_attains (by decide : 2≤3) a s (line_ok ht) hk.ge hu k)
  rw [Fintype.card_fin] at hm
  have hh := close h hv
  refine ⟨(Nat.succ_le_succ (filled hg hf hx hy hh).1).trans hm,?_⟩
  intro he
  obtain ⟨rfl,rfl⟩ := locked hg hf hx hy hh (Nat.le_of_succ_le_succ (hm.trans he))
  have hh' := h.2.2.2.2.2
  rw [pin,show f t alpha+3/5-1 = f t alpha-2/5 by ring,response] at hh'
  linarith only [hh']

theorem plateau (a : Facing J) {s : I → Bool} (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8 ≤ Fintype.card U) (ht : unitPt t)
    (hv : |t-tau| ≤ 4096*traceWidth 3 k^2) :
    names a s K U t k = 54 := by
  have hδ := (width_scale (by decide : 2≤3) k).1.1
  have he := pow_le_pow_left₀ hδ.le (narrow k) 2
  have hh : |t-tau| ≤ 1/1000 := by linarith only [hv,he]
  apply Nat.le_antisymm _ (pinned_lower a hb hk hu ht hh k).1
  refine paid a s ht hk.ge hu (cuts_in_union (orbit_inside alpha 27) (orbit_inside beta 27))
    (forward_union (orbit_forward alpha 27) (orbit_forward beta 27))
    overlap (Finset.mem_union_left _ alpha_in) (Finset.mem_union_right _ beta_in)
    (by norm_num [alpha,beta]) ?_
  rw [response]
  have hl := mul_le_mul hv R_alpha.2 (by linarith only [R_alpha]) (by positivity)
  linarith only [hl,sq_nonneg (traceWidth 3 k)]

end Feedback.Pin
end

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback.Pin

variable {x : ℝ} {i j k m n : ℕ} {G : Finset ℝ}
variable {J I M K U : Type} [Fintype J] [Fintype M] [Fintype K] [Fintype U]

def near : ℝ := tau + pix 80

theorem near_ok : unitPt near := by norm_num [unitPt,near,tau,pix]

def eps : ℝ := 2*(f near alpha - 2/5)
def qNear (i:ℕ) : ℝ :=
  if i=0 then -4/5+5*eps/4 else if i=1 then -2/5-eps/4 else if i=2 then 2/5-eps/4 else 4/5+eps/4
def grid : Finset ℝ := cutOrbit alpha 27 ∪ cutOrbit beta 27
def C11 := floorCost true 3 + traceWidth 3 11^2/(16*(3:ℕ)*denom true 3)

theorem pay11 : cutChain (f near) grid qNear (gates alpha) 3 C11 := by
  have hz : orderWalls grid (gates alpha) 3 :=
    order_ok (Finset.mem_union_left _ alpha_in) (Finset.mem_union_right _ beta_in)
      (by norm_num [alpha]) (by norm_num [alpha,beta])
  refine ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,?_,?_⟩ <;> intro i hi <;> interval_cases i <;>
    norm_num [linkPay,lens,qNear,gates,ripple,eps,C11,floorCost,traceWidth,pix,nu3,d3,
      formula,A,B,R,near,alpha,beta,tau,offset,drift]

theorem early (a : Facing J) {s : I → Bool} (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8 ≤ Fintype.card U) (h : k≤11) :
    names a s K U near k = 54 := by
  apply Nat.le_antisymm _ (pinned_lower a hb hk hu near_ok (by norm_num [near,pix]) k).1
  have ht : cutChain (unitLine (light (f near))) grid qNear (gates alpha) 3 C11 := by
    rw [light_decode (law near_ok)];exact pay11
  have hh := chain_deploy (light_linear (law near_ok) a) s
      (cuts_in_union (orbit_inside alpha 27) (orbit_inside beta 27)) ht
      (by unfold C11; rw [floorCost,d3];positivity)
      (show routeDomain true grid (Fintype.card (Fin 54)) from
        ⟨overlap.trans_eq (Fintype.card_fin _).symm,fun _ => forward_union (orbit_forward _ _) (orbit_forward _ _)⟩)
      hk.ge hu
  refine price_at (show settingFits (n:=3) (by decide) a s (Fin 54) K U k (line near) from
    ⟨line_ok near_ok,raise_risk hh ?_⟩)
  have hw := mul_le_mul_of_nonneg_left (pix_le h) (nu_scale (by decide:2≤3)).1.le
  have he := pow_le_pow_left₀ (width_scale (by decide:2≤3) 11).1.1.le hw 2
  unfold tubeCost C11 dialPrice
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (div_le_div_of_nonneg_right he (by rw [d3]; positivity)) _) (by positivity)

theorem late (a : Facing J) {s : I → Bool} (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8 ≤ Fintype.card U) (h : 12≤k) :
    55 ≤ names a s K U near k := by
  by_contra! hh
  have hv : |near-tau| ≤ 1/1000 := by norm_num [near,pix]
  have hp := (pinned_lower a hb hk hu near_ok hv k).2 (by omega)
  have hm := mul_le_mul_of_nonneg_left (pix_le h) (nu_scale (by decide : 2≤3)).1.le
  have he := pow_le_pow_left₀ (width_scale (by decide : 2≤3) k).1.1.le hm 2
  have hz := (mul_le_mul_of_nonneg_left R_alpha.1 (abs_nonneg _)).trans hp
  rw [traceWidth] at hz
  have hl := hz.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (by norm_num))
  norm_num [near,traceWidth,pix,nu3] at hl

def den : ℤ := 25711009250902683701670612225799683524977718917995373264896000
def a₀ : ℤ := -10284403700361073480668244890319873409991087567198149305958400
def a₁ : ℤ := 25711010049077450516186445562273155597704664197664552111581989
def a₂ : ℤ := -2394524300443547500009419896988480152866099471087053605
def a₃ : ℤ := 1596349533629031666672946424915753207586430292240367616

def H (p q : ℤ) := a₀*q^3 + a₁*p*q^2 + a₂*p^2*q + a₃*p^3

theorem clear_den {p : ℤ} {q : ℕ} (h : (q:ℝ)*x=p) :
    (den:ℝ)*q^3*(f near x-2/5) = (H p q:ℝ) := by
  rw [formula]
  unfold H den a₀ a₁ a₂ a₃ near pix R A B offset drift tau
  push_cast
  rw [←h]
  ring

theorem finite_mod : ∀ c d : Fin 7,
    (4*(d.val:ℤ)^3 + 0*(c.val:ℤ)*d.val^2 + 1*(c.val:ℤ)^2*d.val +
      3*(c.val:ℤ)^3)%7 = 0 → c.val=0 ∧ d.val=0 := by decide

theorem factors {p q : ℤ} (h : H p q=0) : 7 ∣ p ∧ 7 ∣ q := by
  let c : Fin 7 := ⟨(p%7).toNat,by omega⟩
  let d : Fin 7 := ⟨(q%7).toNat,by omega⟩
  have h₁ : (c.val:ℤ) = p%7 := by unfold c; simp [Int.toNat_of_nonneg (by omega : 0≤p%7)]
  have h₂ : (d.val:ℤ) = q%7 := by unfold d; simp [Int.toNat_of_nonneg (by omega : 0≤q%7)]
  have hp : (c.val:ℤ) ≡ p [ZMOD 7] := by rw [h₁];exact Int.emod_emod p 7
  have hq : (d.val:ℤ) ≡ q [ZMOD 7] := by rw [h₂];exact Int.emod_emod q 7
  have hh :=
    ((((show (4:ℤ) ≡ a₀ [ZMOD 7] by decide).mul (hq.pow 3)).add
      (((show (0:ℤ) ≡ a₁ [ZMOD 7] by decide).mul hp).mul (hq.pow 2))).add
      (((show (1:ℤ) ≡ a₂ [ZMOD 7] by decide).mul (hp.pow 2)).mul hq)).add
      ((show (3:ℤ) ≡ a₃ [ZMOD 7] by decide).mul (hp.pow 3))
  unfold H at h
  rw [h] at hh
  have hh' := finite_mod c d hh
  exact ⟨Int.dvd_of_emod_eq_zero (by rw [←h₁,hh'.1];norm_num),
    Int.dvd_of_emod_eq_zero (by rw [←h₂,hh'.2];norm_num)⟩

theorem no_root (p : ℤ) (q : ℕ) (hq : 0<q) : H p q ≠ 0 := by
  induction q using Nat.strong_induction_on generalizing p with
  | ind q ih =>
    intro h
    obtain ⟨hp,hd⟩ := factors h
    have hd' : (7:ℕ) ∣ q := by exact_mod_cast hd
    obtain ⟨v,rfl⟩ := hd'
    obtain ⟨u,rfl⟩ := hp
    apply ih v (by omega) u (by omega)
    have he : H (7*u) ((7*v:ℕ):ℤ)=343*H u v := by
      unfold H
      push_cast
      ring
    rw [he] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem arithmetic {p : ℤ} {q : ℕ} (hq : 0<q) (hb : q≤2^m)
    (hh : (q:ℝ)*x=p) (hi : |f near x-2/5| ≤ traceWidth 3 k) :
    k < 3*m+166 := by
  have hd : (0:ℝ)<den := by norm_num [den]
  have hp : (1:ℝ)≤ |(H p q:ℝ)| := by exact_mod_cast Int.one_le_abs (no_root p q hq)
  rw [←clear_den hh,abs_mul,abs_of_pos (by positivity : 0<(den:ℝ)*q^3)] at hp
  have hl : (q:ℝ) ≤ 2^m := by exact_mod_cast hb
  have hw := hp.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 3) hd.le) hi
    (abs_nonneg _) (by positivity))
  rw [←pow_mul,mul_comm m 3,traceWidth,nu3,pix,mul_one_div,←mul_div_assoc,le_div_iff₀
    (by positivity),one_mul] at hw
  by_contra! h
  have ht := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h).trans hw
  rw [pow_add] at ht
  norm_num [den] at ht
  linarith only [ht,show (0:ℝ)<2^(3*m) by positivity]

theorem grows (a : Facing J) {s : I → Bool} (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8 ≤ Fintype.card U) (k : ℕ) :
    k < 3*names a s K U near k+166 := by
  obtain ⟨G,hg,hf,hm,x,hx,y,hy,h⟩ := necessary hb hk
    (price_attains (by decide : 2≤3) a s (line_ok near_ok) hk.ge hu k)
  rw [Fintype.card_fin] at hm
  have hl := wall_grid hg ⟨hm,fun _ => hf⟩ hx
  obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp hj'
  obtain ⟨p,hp⟩ := lattice_scaled hi'
  have hv := pow_lt_pow_right₀ (by norm_num : (1:ℕ)<2) (Finset.mem_range.mp hi)
  exact arithmetic (Nat.sub_pos_of_lt hv)
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) hp h.2.2.2.1

theorem root_bilip {t v : ℝ} (ht : unitPt t) (hv : unitPt v) :
    |t-v|/200000000 ≤ |root t-root v| ∧ |root t-root v|≤|t-v|/150000000 := by
  obtain ⟨hx,hy⟩ := root_law hv
  have h₀ := mu_bound hv hx
  rw [hy,abs_sub_comm] at h₀
  have h₁ := R_lip hx (show unitPt (2/5) by norm_num [unitPt])
  rw [show R (2/5)=48 by norm_num [R,A,B,drift]] at h₁
  have h₂ : 47 ≤ R (root v) ∧ R (root v) ≤ 49 := by
    constructor <;> linarith only [abs_le.mp h₁,h₀]
  have h₃ := sandwich ht (root_law ht).1 hx
  rw [(root_law ht).2,←hy,formula,formula,show root v+(v*R (root v)+offset*B (root v))/8192000000-
    (root v+(t*R (root v)+offset*B (root v))/8192000000)=(v-t)*R (root v)/8192000000 by ring,
    abs_div,abs_mul,abs_sub_comm v,abs_of_pos (show 0<R (root v) by linarith only [h₂]),
    abs_of_pos (by norm_num : (0:ℝ)<8192000000)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₂.1 (abs_nonneg (t-v))
  have h₅ := mul_le_mul_of_nonneg_left h₂.2 (abs_nonneg (t-v))
  constructor <;> linarith only [h₃,h₄,h₅,abs_nonneg (t-v)]

theorem offline_three [Nonempty M] {t : ℝ} (a : Facing J) {s : I → Bool} (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8 ≤ Fintype.card U) (ht : unitPt t) :
    fogFits false (litFog (law ht) a ∘ axisAt s) M K U (9/320) ↔ 3≤Fintype.card M := by
  have hh := stage_balance (online:=false) (M:=M) (light_linear (law ht) a) hb
    (by decide : 0<3) hk (show 2*Fintype.card K≤Fintype.card U by omega)
  rw [←dial_min _ (by decide : 0<3)] at hh
  norm_num [firstBill,dialPrice,light_span (law ht),floorCost,d3] at hh
  exact hh

theorem threshold (a : Facing J) {s : I → Bool} (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8 ≤ Fintype.card U) (k : ℕ) :
    names a s K U near k ≤ 54 ↔ k ≤ 11 := by
  constructor
  · intro h
    by_contra! he
    have hh := late a hb hk hu he
    omega
  exact fun h => (early a hb hk hu h).le

end Feedback.Pin
end

open scoped InnerProductSpace Topology
open Real Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Feedback.Pin

variable {x y t v : ℝ} {k m n : ℕ} {G : Finset ℝ}
variable {J I M K U : Type} [Fintype J] [Fintype M] [Fintype K] [Fintype U]
variable {s : I → Bool} {a : Facing J}

def candidate (k m : ℕ) (t : ℝ) :=
  ∃ z : Fin 2 → ℝ, jointTrace z m ∧ eligible k t (z 0) (z 1)

theorem candidate_up (h : candidate k m t) (hh : m≤n) : candidate k n t := by
  obtain ⟨z,⟨G,hg,hf,hm,he⟩,hu⟩ := h
  exact ⟨z,⟨G,hg,hf,hm.trans hh,he⟩,hu⟩

theorem seen (hb : Function.Surjective s) (hk : Fintype.card K=4) (hu : 8≤Fintype.card U)
    (ht : unitPt t) (hm : names a s K U t k ≤ m+1) : candidate k m t := by
  obtain ⟨G,hg,hf,hl,x,hx,y,hy,h⟩ := necessary hb hk
    (price_attains (by decide : 2≤3) a s (line_ok ht) hk.ge hu k)
  rw [Fintype.card_fin] at hl
  have hh := Nat.le_of_succ_le_succ (hl.trans hm)
  let z : Fin 2 → ℝ := fun i => if i.val=0 then x else y
  exact ⟨z,⟨G,hg,hf,hh,by intro i; unfold z; split <;> assumption⟩,h⟩

def sleeve (k : ℕ) (t : ℝ) :=
  Set.Icc (t - pix k^2 / 75698798592000000) (t + pix k^2 / 75698798592000000)
def sheets (k : ℕ) (S : Finset ℝ) := ⋃ t∈S,sleeve k t

theorem cover (k m : ℕ) :
    ∃ S : Finset ℝ, S.card ≤ traceAllowance 2 m ∧
      ∀ t,candidate k m t → t∈sheets k S := by
  classical
  obtain ⟨T,hs,he⟩ := trace_cover 2 m
  have hh (z : Fin 2 → ℝ) : ∃ v : ℝ,∀ t,eligible k t (z 0) (z 1) → t∈sleeve k v := by
    by_cases h : ∃ t,eligible k t (z 0) (z 1)
    · obtain ⟨v,hv⟩ := h
      refine ⟨v,fun t h' => ?_⟩
      have hw := abs_le.mp (diameter h' hv)
      exact ⟨by linarith only [hw],by linarith only [hw]⟩
    exact ⟨0, fun t ht => (h ⟨t,ht⟩).elim⟩
  choose v hv using hh
  refine ⟨T.image v,Finset.card_image_le.trans hs,?_⟩
  rintro t ⟨z,hz,ht⟩
  exact Set.mem_iUnion.mpr ⟨v z,Set.mem_iUnion.mpr
    ⟨Finset.mem_image.mpr ⟨z,he z hz,rfl⟩,hv z t ht⟩⟩

theorem finite_bound (k m : ℕ) :
    ∃ S : Finset ℝ, S.card ≤ (m+1)^4*2^m ∧
      ∀ (a : Facing J) (s : I → Bool) (K U : Type) [Fintype K] [Fintype U],
      Function.Surjective s → Fintype.card K=4 → 8≤Fintype.card U →
      ∀ t,unitPt t → names a s K U t k ≤ m+1 → t∈sheets k S := by
  obtain ⟨S,hs,h⟩ := cover k m
  exact ⟨S,hs,fun _ _ _ _ _ _ hb hk hu _ ht hm => h _ (seen hb hk hu ht hm)⟩

theorem count_tolled (h : m+streamLoss 3 k≤2*k) :
    traceAllowance 2 m * packWeight k ≤ meshCount k := by
  have ha : m+1≤2^(Nat.log2 (3*k+1)+1) :=
    (show m+1≤3*k+1 by omega).trans (Nat.lt_log2_self (n:=3*k+1)).le
  apply le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul_right (2^m) (Nat.pow_le_pow_left ha (2*2))) (pack_limit k))
  rw [←pow_mul,←pow_add,←pow_add,meshCount]
  apply Nat.pow_le_pow_right (by norm_num)
  change m+((Nat.log2 (3*k+1)+1)*4+2+2*(Nat.log2 (k+2)+1))≤_ at h
  omega

theorem small_cover (k : ℕ) :
    ∃ S : Finset ℝ,S.card*packWeight k ≤ meshCount k ∧
      ∀ t m,candidate k m t → m+streamLoss 3 k≤2*k → t∈sheets k S := by
  by_cases h : streamLoss 3 k≤2*k
  · obtain ⟨S,hs,he⟩ := cover k (2*k-streamLoss 3 k)
    exact ⟨S,(Nat.mul_le_mul_right _ hs).trans (count_tolled (by omega)),
      fun _ _ ht hm => he _ (candidate_up ht (by omega))⟩
  exact ⟨∅,by simp,fun _ _ _ hm => by omega⟩

theorem volume_bound {S : Finset ℝ} (h : S.card*packWeight k ≤ meshCount k) :
    volume (sheets k S) ≤ ENNReal.ofReal (1/(packWeight k:ℝ)) := by
  have hs (t : ℝ) : volume (sleeve k t) ≤ ENNReal.ofReal (pix k ^ 2) := by
    rw [sleeve,Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith only [sq_nonneg (pix k)])
  unfold sheets
  apply (measure_biUnion_finset_le _ _).trans
  refine le_trans (Finset.sum_le_sum (fun t _ => hs t)) ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),Finset.sum_const,nsmul_eq_mul]
  have hp : 0<(packWeight k:ℝ) := by unfold packWeight;positivity
  have hh : (S.card:ℝ)*packWeight k≤meshCount k := by exact_mod_cast h
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hp,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (mesh_unit k)

theorem all_volume {S : ℕ → Finset ℝ} (h : ∀ k,(S k).card*packWeight k ≤ meshCount k) :
    ∑' k,volume (sheets k (S k)) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  rintro (_|N)
  · simp
  refine le_trans (Finset.sum_le_sum (fun k _ => volume_bound (h k))) ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (fraction_sum _ zero_lt_one N).le

def hard (t : ℝ) := ∀ᶠ k : ℕ in atTop,∀ m,candidate k m t → 2*k<m+streamLoss 3 k

theorem typical : ∀ᵐ t : ℝ ∂volume, hard t := by
  choose S hs he using small_cover
  exact (ae_eventually_notMem ((all_volume hs).trans_lt ENNReal.one_lt_top).ne).mono
    (fun t ht => ht.mono (fun k hk m h => lt_of_not_ge (fun hm => hk (he k t m h hm))))

theorem slope_two (a : Facing J) (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8≤Fintype.card U) (ht : unitPt t) (hh : hard t) :
    Tendsto (perUnit (names a s K U t) id) atTop (𝓝 2) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    let w : ℕ → ℕ := fun k => names a s K U t k + k
    have hh' : ∀ᶠ k : ℕ in atTop,streamSlope 3*k < w k +streamLoss 3 k := by
      refine hh.mono (fun k hp => ?_)
      have ht' := hp _ (seen hb hk hu ht (Nat.le_succ (names a s K U t k)))
      change 3*k < names a s K U t k + k + streamLoss 3 k
      omega
    have hr' : r+1 < (streamSlope 3:ℝ) := by
      norm_num [streamSlope,freeCount]
      linarith only [hr]
    refine ((eventual_lower hr' hh').and (eventually_gt_atTop 0)).mono (fun k hp => ?_)
    have he : perUnit w id k = perUnit (names a s K U t) id k + 1 := by
      simp only [perUnit,w,id,Nat.cast_add,add_div,div_self (by exact_mod_cast hp.2.ne' : (k:ℝ)≠0)]
    rw [he] at hp
    exact (add_lt_add_iff_right 1).mp hp.1
  intro r hr
  exact rate_from_above (q:=2) (J:=121) terminal_grows (by decide : 0<1)
    (by simpa using hr) (by simpa using upper a s hk.ge hu ht)

theorem ae_two :
    ∀ᵐ t : ℝ ∂volume, unitPt t → ∀ (a : Facing J) (s : I → Bool)
      (K U : Type) [Fintype K] [Fintype U], Function.Surjective s →
      Fintype.card K=4 → 8≤Fintype.card U →
      Tendsto (perUnit (names a s K U t) id) atTop (𝓝 2) :=
  typical.mono (fun _ hh ht a _ _ _ _ _ hb hk hu => slope_two a hb hk hu ht hh)

end Feedback.Pin
end

#print axioms Feedback.Pin.line_ok
#print axioms Feedback.Pin.tau_ok
#print axioms Feedback.Pin.diag
#print axioms Feedback.Pin.law
#print axioms Feedback.Pin.d3
#print axioms Feedback.Pin.sc3
#print axioms Feedback.Pin.mu3
#print axioms Feedback.Pin.nu3
#print axioms Feedback.Pin.narrow
#print axioms Feedback.Pin.floor_left
#print axioms Feedback.Pin.floor_right
#print axioms Feedback.Pin.poly3
#print axioms Feedback.Pin.formula
#print axioms Feedback.Pin.pin
#print axioms Feedback.Pin.hit
#print axioms Feedback.Pin.R_lip
#print axioms Feedback.Pin.mu_bound
#print axioms Feedback.Pin.sandwich
#print axioms Feedback.Pin.transverse
#print axioms Feedback.Pin.diameter
#print axioms Feedback.Pin.dual
#print axioms Feedback.Pin.necessary
#print axioms Feedback.Pin.order_ok
#print axioms Feedback.Pin.compile_pinned
#print axioms Feedback.Pin.paid
#print axioms Feedback.Pin.alpha_round
#print axioms Feedback.Pin.beta_round
#print axioms Feedback.Pin.beta_in
#print axioms Feedback.Pin.alpha_in
#print axioms Feedback.Pin.overlap
#print axioms Feedback.Pin.at_floor
#print axioms Feedback.Pin.at_tau
#print axioms Feedback.Pin.precision
#print axioms Feedback.Pin.root_law
#print axioms Feedback.Pin.round_paid
#print axioms Feedback.Pin.upper
#print axioms Feedback.Pin.lift_mod
#print axioms Feedback.Pin.forbidden
#print axioms Feedback.Pin.zero_mod
#print axioms Feedback.Pin.self_exclusion
#print axioms Feedback.Pin.shadow_count
#print axioms Feedback.Pin.shadow_subset
#print axioms Feedback.Pin.R_alpha
#print axioms Feedback.Pin.response
#print axioms Feedback.Pin.close
#print axioms Feedback.Pin.band_bounds
#print axioms Feedback.Pin.filled
#print axioms Feedback.Pin.exact_54
#print axioms Feedback.Pin.integral_small
#print axioms Feedback.Pin.far
#print axioms Feedback.Pin.terminates
#print axioms Feedback.Pin.locked
#print axioms Feedback.Pin.pinned_lower
#print axioms Feedback.Pin.plateau
#print axioms Feedback.Pin.near_ok
#print axioms Feedback.Pin.pay11
#print axioms Feedback.Pin.early
#print axioms Feedback.Pin.late
#print axioms Feedback.Pin.clear_den
#print axioms Feedback.Pin.finite_mod
#print axioms Feedback.Pin.factors
#print axioms Feedback.Pin.no_root
#print axioms Feedback.Pin.arithmetic
#print axioms Feedback.Pin.grows
#print axioms Feedback.Pin.root_bilip
#print axioms Feedback.Pin.offline_three
#print axioms Feedback.Pin.threshold
#print axioms Feedback.Pin.candidate_up
#print axioms Feedback.Pin.seen
#print axioms Feedback.Pin.cover
#print axioms Feedback.Pin.finite_bound
#print axioms Feedback.Pin.count_tolled
#print axioms Feedback.Pin.small_cover
#print axioms Feedback.Pin.volume_bound
#print axioms Feedback.Pin.all_volume
#print axioms Feedback.Pin.typical
#print axioms Feedback.Pin.slope_two
#print axioms Feedback.Pin.ae_two

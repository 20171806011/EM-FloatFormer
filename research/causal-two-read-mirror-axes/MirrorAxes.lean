import ImportAxes
import Mathlib.MeasureTheory.Group.Prod

/-! Parallel calibrations in the two-receipt model. -/

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback.Mirror


def line (t : ℝ) : Fin (3-1) → ℝ := fun _ => t
def f (t : ℝ) := perturbed 3 (line t)
def A (x : ℝ) := 1000*x*(x-3/5)*(x-1)
def B (x : ℝ) := 1000*x*(x-2/5)*(x-1)
def R (x : ℝ) := A x+B x

variable {x y t v : ℝ} {k m j : ℕ}
variable {J I M K U : Type} [Fintype J] [Fintype M] [Fintype K] [Fintype U]
variable {a : Facing J} {s : I → Bool}

def names (a : Facing J) (s : I → Bool) (K U : Type) (t : ℝ) (k : ℕ) :=
  settingNames (by decide : 2≤3) a s K U (line t) k

theorem line_ok (ht : unitPt t) : inSettings (n:=3) (line t) := fun _ => ht

theorem law (ht : unitPt t) : dial (f t) :=
  perturbed_dial (by decide : 2≤3) (line_ok ht)

-- Arithmetic specializations shared with the earlier pinned slice.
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


theorem formula (t x : ℝ) :
    f t x = x+t*R x/8192000000 := by
  rw [f,perturbed,mu3,poly3]
  unfold line R
  ring

theorem reflect (t x : ℝ) : f t (1-x)=1-f t x := by
  rw [formula,formula]
  unfold R A B
  ring

def root (t : ℝ) := pullMark (f t) (2/5)

theorem root_law (ht : unitPt t) :
    unitPt (root t) ∧ f t (root t) = 2/5 :=
  pullMark_in (law ht) (by norm_num [unitPt])

theorem root_position (ht : unitPt t) :
    39/100 < root t ∧ root t<41/100 ∧ f t (1-root t)=3/5 := by
  obtain ⟨hx,hr⟩ := root_law ht
  have hl := abs_le.mp (mu_bound ht hx)
  rw [reflect,hr]
  exact ⟨by linarith only [hl,hr],by linarith only [hl,hr],by norm_num⟩

theorem slope (ht : unitPt t) : 47 ≤ R (root t) ∧ R (root t) ≤ 49 := by
  obtain ⟨hx,hr⟩ := root_law ht
  have h := mu_bound ht hx
  rw [hr,abs_sub_comm] at h
  let u : Fin (3-1) → ℝ := fun _ => 1
  have hh := poly_slope (by decide : 2≤3) zero_le_one
    (show ∀ i,|u i|≤1 by simp [u]) hx (show unitPt (2/5) by norm_num [unitPt])
  have he (z : ℝ) : seamPolynomial 3 u z=R z := by rw [poly3];simp [R,u]
  rw [he,he,sc3,mul_one,show R (2/5)=48 by norm_num [R,A,B]] at hh
  constructor <;> linarith only [abs_le.mp hh,h]

theorem root_bilip (ht : unitPt t) (hv : unitPt v) :
    |t-v|/200000000 ≤ |root t-root v| ∧ |root t-root v|≤|t-v|/150000000 := by
  obtain ⟨hx,hy⟩ := root_law hv
  have h₂ := slope hv
  have h₃ := sandwich ht (root_law ht).1 hx
  rw [(root_law ht).2,←hy,formula,formula,show root v+v*R (root v)/8192000000-
    (root v+t*R (root v)/8192000000)=(v-t)*R (root v)/8192000000 by ring,
    abs_div,abs_mul,abs_sub_comm v,abs_of_pos (show 0<R (root v) by linarith only [h₂]),
    abs_of_pos (by norm_num : (0:ℝ)<8192000000)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₂.1 (abs_nonneg (t-v))
  have h₅ := mul_le_mul_of_nonneg_left h₂.2 (abs_nonneg (t-v))
  constructor <;> linarith only [h₃,h₄,h₅,abs_nonneg (t-v)]

theorem necessary (hb : Function.Surjective s) (hk : Fintype.card K=4)
    (ht : unitPt t)
    (h : settingFits (n:=3) (by decide) a s M K U k (line t)) :
    ∃ G : Finset ℝ, CutsIn G ∧ Forward G ∧ G.card+1 ≤ Fintype.card M ∧
      ∃ x∈G, ∃ y∈G, |x-root t|≤2*traceWidth 3 k ∧ |(1-y)-root t|≤2*traceWidth 3 k := by
  obtain ⟨hu,htab⟩ := h
  have hd := perturbed_dial (by decide : 2≤3) hu
  have hw := width_scale (by decide : 2≤3) k
  have h := schedule_needed (light_linear hd a) hb (by decide : 2≤3) hk
    ⟨hw.1.1.le,hw.1.2⟩ hw.2.2 htab
  obtain ⟨G,hg,hr,z,hz,hs⟩ := (joint_schedule hw.1.1.le).mpr h
  rw [light_decode hd] at hs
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
  obtain ⟨hx,hroot⟩ := root_law ht
  have hu₁ := listed_unit hg (hz.2.2.1 _ (by decide : 1≤3))
  have hu₂ := listed_unit hg (hz.2.2.1 _ (by decide : 2≤3))
  have hp := (sandwich ht hu₁ hx).1
  have hq := (sandwich ht (show unitPt (1-z 2) by constructor <;> linarith only [hu₂.1,hu₂.2]) hx).1
  rw [hroot] at hp
  rw [reflect,hroot] at hq
  refine ⟨G,hg,hr.2 rfl,hr.1,z 1,h₁,z 2,h₂,?_,?_⟩
  · linarith only [hp,abs_le.mpr (show -(traceWidth 3 k) ≤ f t (z 1)-2/5 ∧
       f t (z 1)-2/5 ≤ traceWidth 3 k by constructor <;> linarith only [abs_le.mp he.1,hδ,hw.1.1]),hw.1.1]
  linarith only [hq,abs_le.mpr (show -(traceWidth 3 k) ≤ 1-f t (z 2)-2/5 ∧
       1-f t (z 2)-2/5 ≤ traceWidth 3 k by constructor <;> linarith only [abs_le.mp he.2.1,hδ,hw.1.1]),hw.1.1]

end Feedback.Mirror
end

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback.Mirror

variable {x y t d : ℝ} {k j : ℕ} {G : Finset ℝ}
variable {J I M K U : Type} [Fintype J] [Fintype M] [Fintype K] [Fintype U]

def walls (x : ℝ) (i : ℕ) : ℝ :=
  if i=0 then 0 else if i=1 then x else if i=2 then 1-x else 1

theorem ordered (hx : x∈G) (hy : 1-x∈G) (hx' : 0<x) (hy' : x<1/2) :
    orderWalls G (walls x) 3 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [walls,Listed,hx,hy]
  intro i hi
  interval_cases i <;> norm_num [walls,hx']; linarith only [hx',hy']

theorem reflect_cut (x : ℝ) (j : ℕ) :
    roundedGate (1-roundedGate x j) j = 1-roundedGate x j := by
  let r : ℤ := (2:ℤ)^j-⌊(2:ℝ)^j*x⌋
  have hr : (2:ℝ)^j*(1-roundedGate x j)=r := by
    unfold roundedGate r
    push_cast
    field_simp
  rw [roundedGate,hr,Int.floor_intCast,←hr,mul_div_cancel_left₀ _ (by positivity)]

theorem mirror_compiler (a : Facing J) (s : I → Bool) (ht : unitPt t) (hd : unitPt d)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U)
    (hg : CutsIn G) (hf : Forward G) (hm : G.card+1 ≤ Fintype.card M)
    (hx : x∈G) (hy : 1-x∈G) (hy' : x<1/2)
    (he : 3*|f t x-2/5| ≤ d) :
    fogFits true (litFog (law ht) a ∘ axisAt s) M K U (tubeCost (light (f t)) 3 (11*d^2)) := by
  refine corridor_compiler (light_linear (law ht) a) s (by decide : 0<3) hd hk hu
    ⟨G,hg,⟨hm,fun _ => hf⟩,walls x,ordered hx hy (hg _ hx).1 hy',?_⟩
  rw [light_decode (law ht)]
  have h₀ : wallShift (f t) (walls x) 3 0=0 := by
    change ripple (f t 0)-bottom true 3 0=0
    rw [(law ht).2.2.1,ripple,start_bottom];ring
  have h₃ : wallShift (f t) (walls x) 3 3=0 := by
    change ripple (f t 1)-bottom true 3 3=0
    rw [(law ht).2.2.2,ripple,end_bottom (by decide)];ring
  rw [joint_test hd.1, joint_three h₀ h₃]
  have h₁ : wallShift (f t) (walls x) 3 1 = 2*(f t x-2/5) := by
    change ripple (f t x)-bottom true 3 1=_
    rw [floor_left,ripple]; ring
  have h₂ : wallShift (f t) (walls x) 3 2 = -(2*(f t x-2/5)) := by
    change ripple (f t (1-x))-bottom true 3 2=_
    rw [reflect,floor_right,ripple]; ring
  rw [h₁,h₂,add_neg_cancel,abs_zero,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨by linarith only [he,sq_nonneg d],by linarith only [he,sq_nonneg d],by positivity⟩

theorem round_paid (a : Facing J) (s : I → Bool)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U) (ht : unitPt t)
    (he : root t-roundedGate (root t) j ≤ pix (k+48)) :
    names a s K U t k ≤ 2*j+1 := by
  let x := roundedGate (root t) j
  obtain ⟨hx,hr⟩ := root_law ht
  have hp := root_position ht
  have hh := rounded_distance (root t) j
  have hl := pix_le (by omega : 3≤k+48)
  rw [show pix 3=1/8 by norm_num [pix]] at hl
  have h₁ : 0<x := by unfold x; linarith only [hp.1,he,hl]
  have h₂ : x<1/2 := by unfold x;linarith only [hp.2.1,hh.1]
  have ha := (Finset.mem_insert.mp (rounded_included hx.1 (by linarith only [hp.2.1]) j)).resolve_left h₁.ne'
  have h₃ : 0<1-x := by linarith only [h₂]
  have h₄ : 1-x<1 := by linarith only [h₁]
  have hb := rounded_included h₃.le h₄ j
  rw [show roundedGate (1-x) j=1-x from reflect_cut (root t) j] at hb
  have hc := (Finset.mem_insert.mp hb).resolve_left h₃.ne'
  have hq := (Finset.card_union_le (cutOrbit (root t) j) (cutOrbit (1-x) j)).trans
    (Nat.add_le_add (orbit_capacity _ _) (orbit_capacity _ _))
  rw [←two_mul] at hq
  have hd : unitPt (traceWidth 3 k / 128) := by
    have h := (width_scale (by decide : 2≤3) k).1
    constructor <;> linarith only [h.1,h.2]
  have hs := (sandwich ht hx (show unitPt x from
    ⟨h₁.le,by linarith only [h₂]⟩)).2
  rw [hr,abs_of_nonneg hh.1,abs_sub_comm (2/5)] at hs
  have hsmall : 3*|f t x-2/5| ≤ traceWidth 3 k/128 := by
    rw [pixel_product,show pix 48=1/281474976710656 by norm_num [pix]] at he
    rw [traceWidth,nu3]
    change root t-x ≤ _ at he
    linarith only [he,hs,pix_pos k]
  have htable := mirror_compiler a s ht hd hk hu (cuts_in_union (orbit_inside _ _) (orbit_inside _ _))
    (forward_union (orbit_forward _ _) (orbit_forward _ _))
    ((Nat.succ_le_succ hq).trans_eq (Fintype.card_fin (2*j+1)).symm)
    (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hc) h₂ hsmall
  refine price_at (show settingFits (n:=3) (by decide) a s (Fin (2*j+1)) K U k (line t) from
    ⟨line_ok ht,raise_risk htable ?_⟩)
  rw [tubeCost,tubeCost,d3]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (by norm_num; linarith only [sq_nonneg (traceWidth 3 k)] :
    11*(traceWidth 3 k/128)^2 ≤ traceWidth 3 k^2/(16*(3:ℕ)*10:ℝ)) _) (by positivity)

theorem upper (a : Facing J) (s : I → Bool)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U) (ht : unitPt t) (k : ℕ) :
    names a s K U t k ≤ 2*k+97 := by
  have h := round_paid a s hk hu ht (rounded_distance (root t) (k+48)).2
  omega

end Feedback.Mirror
end

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback.Mirror

variable {x y t d w : ℝ} {k i j r : ℕ} {G : Finset ℝ}
variable {J I M K U : Type} [Fintype J] [Fintype M] [Fintype K] [Fintype U]

/-- Collision denominators only, not the full Farey list. -/
def denoms (r : ℕ) : Finset ℕ :=
  ((Finset.range r) ×ˢ (Finset.range r)).biUnion fun z =>
    {2^z.1-2^z.2, 2^z.1+2^z.2}

def mesh (r : ℕ) : Finset ℝ :=
  (denoms r).biUnion fun D => (Finset.range (2^r+1)).image (fun a : ℕ => (a:ℝ)/D)

theorem count (r : ℕ) : (mesh r).card ≤ r*r*2*(2^r+1) := by
  have h : (denoms r).card ≤ r*r*2 := by
    rw [show r*r=((Finset.range r) ×ˢ (Finset.range r)).card by simp]
    unfold denoms
    apply path_card_union
    intro z _
    exact (Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_singleton])
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  apply path_card_union
  intro z _
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

def hits (r : ℕ) (w d : ℝ) := ∃ v∈mesh r, |v-w| ≤ d

theorem exact_mesh {z : ℝ} {D : ℕ} {p : ℤ}
    (hd : D∈denoms r) (hu : D≤2^r) (hpos : 0<D)
    (hz : unitPt z) (hp : (D:ℝ)*z=p) (he : |z-w|≤d) : hits r w d := by
  have h : (0:ℝ)<D := by exact_mod_cast hpos
  have h₀ : (0:ℝ) ≤ p := hp ▸ mul_nonneg h.le hz.1
  have h₁ : (p:ℝ)≤D := by rw [←hp];exact mul_le_of_le_one_right h.le hz.2
  have h₂ : (p.toNat:ℝ)=p := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast h₀)]
  have h₃ : p.toNat≤D := by exact_mod_cast (show (p.toNat:ℝ)≤D from h₂.trans_le h₁)
  refine ⟨z, Finset.mem_biUnion.mpr ⟨D,hd,Finset.mem_image.mpr
    ⟨p.toNat,Finset.mem_range.mpr (Nat.lt_succ_of_le (h₃.trans hu)),?_⟩⟩, he⟩
  rw [h₂,←hp,mul_div_cancel_left₀ _ h.ne']

theorem self_hit (hi : i<r) (hj : j < i) (hx : unitPt x)
    (he : |x-w| ≤ d) (hc : stripDigit x i=stripDigit x j) :
    hits r w d := by
  have hf : (2:ℕ)^j<2^i := pow_lt_pow_right₀ (by norm_num) hj
  have hl : 2^i-2^j∈denoms r := Finset.mem_biUnion.mpr
    ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr (hj.trans hi)⟩,
      Finset.mem_insert_self _ _⟩
  refine exact_mesh (p:=⌊(2:ℝ)^i*x⌋-⌊(2:ℝ)^j*x⌋) hl
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hi.le)) (Nat.sub_pos_of_lt hf) hx ?_ he
  rw [Nat.cast_sub hf.le]
  push_cast
  unfold stripDigit at hc
  linarith only [hc]

theorem self_reflected (hi : i<r) (hj : j < i) (hy : unitPt y)
    (he : |(1-y)-w| ≤ d) (hc : stripDigit y i=stripDigit y j) :
    hits r w d := by
  have hf : (2:ℕ)^j<2^i := pow_lt_pow_right₀ (by norm_num) hj
  have hl : 2^i-2^j∈denoms r := Finset.mem_biUnion.mpr
    ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr (hj.trans hi)⟩,
      Finset.mem_insert_self _ _⟩
  have hz : unitPt (1-y) := by constructor <;> linarith only [hy.1,hy.2]
  refine exact_mesh (p:=(2:ℤ)^i-2^j-⌊(2:ℝ)^i*y⌋+⌊(2:ℝ)^j*y⌋) hl
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hi.le)) (Nat.sub_pos_of_lt hf) hz ?_ he
  rw [Nat.cast_sub hf.le]
  push_cast
  unfold stripDigit at hc
  linarith only [hc]

theorem cross_hit (hi : i<r) (hj : j<r) (hx : unitPt x) (hy : unitPt y)
    (he : |x-w| ≤ d) (hg : |(1-y)-w| ≤ d) (hc : stripDigit x i=stripDigit y j) :
    hits r w d := by
  let z := ((2:ℝ)^i*x+2^j*(1-y))/(2^i+2^j)
  have hp : (0:ℝ)<2^i+2^j := by positivity
  have hz : unitPt z := by
    have hy' : 0≤1-y := sub_nonneg.mpr hy.2
    have hx' := hx.1
    refine ⟨by unfold z; positivity, (div_le_iff₀ hp).mpr ?_⟩
    linarith only [mul_le_of_le_one_right (show (0:ℝ)≤2^i by positivity) hx.2,
      mul_le_of_le_one_right (show (0:ℝ)≤2^j by positivity) (sub_le_self 1 hy.1)]
  have he' : |z-w| ≤ d := by
    have h₁ := abs_le.mp he
    have h₂ := abs_le.mp hg
    have h₃ {a b : ℝ} (h : a ≤ b) (i : ℕ) :
        (2:ℝ)^i * a ≤ (2:ℝ)^i * b := mul_le_mul_of_nonneg_left h (by positivity)
    unfold z
    apply abs_le.mpr
    rw [le_sub_iff_add_le,le_div_iff₀ hp,sub_le_iff_le_add,div_le_iff₀ hp]
    constructor <;> linarith only [h₃ h₁.1 i,h₃ h₁.2 i,h₃ h₂.1 j,h₃ h₂.2 j]
  have hl : 2^i+2^j∈denoms r := Finset.mem_biUnion.mpr
    ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hu : 2^i+2^j ≤ (2:ℕ)^r := by
    have h₁ : (2:ℕ)^(i+1)≤2^r := Nat.pow_le_pow_right (by decide) hi
    have h₂ : (2:ℕ)^(j+1)≤2^r := Nat.pow_le_pow_right (by decide) hj
    rw [pow_succ] at h₁ h₂
    omega
  refine exact_mesh (p:=⌊(2:ℝ)^i*x⌋-⌊(2:ℝ)^j*y⌋+(2:ℤ)^j) hl hu (by positivity) hz ?_ he'
  unfold z
  push_cast
  rw [mul_div_cancel₀ _ hp.ne']
  unfold stripDigit at hc
  linarith only [hc]

theorem collision (hg : CutsIn G) (hf : Forward G) (hx : x∈G) (hy : y∈G)
    (he : |x-w| ≤ d) (hh : |(1-y)-w| ≤ d) (hm : G.card+1<2*r) : hits r w d := by
  let F : Bool × Fin r → ℝ := fun z => stripDigit (if z.1 then x else y) z.2.val
  have h₀ : Set.MapsTo F ↑(Finset.univ : Finset (Bool × Fin r)) ↑(insert 0 G : Finset ℝ) := by
    intro z _
    exact wall_orbit hg hf (show (if z.1 then x else y)∈G by split <;> assumption) z.2.val
  have hc : (insert 0 G : Finset ℝ).card < (Finset.univ : Finset (Bool × Fin r)).card := by
    simpa using lt_of_le_of_lt (Finset.card_insert_le 0 G) hm
  obtain ⟨⟨b,i⟩,_,⟨c,j⟩,_,hn,h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc h₀
  have ux : unitPt x := ⟨(hg _ hx).1.le,(hg _ hx).2.le⟩
  have uy : unitPt y := ⟨(hg _ hy).1.le,(hg _ hy).2.le⟩
  cases b <;> cases c <;> simp only [F] at h
  · have hn' : i≠j := by intro hi;exact hn (hi ▸ rfl)
    rcases lt_or_gt_of_ne hn' with h'|h'
    · exact self_reflected j.isLt h' uy hh h.symm
    exact self_reflected i.isLt h' uy hh h
  · exact cross_hit j.isLt i.isLt ux uy he hh h.symm
  · exact cross_hit i.isLt j.isLt ux uy he hh h
  have hn' : i≠j := by intro hi;exact hn (hi ▸ rfl)
  rcases lt_or_gt_of_ne hn' with h'|h'
  · exact self_hit j.isLt h' ux he h.symm
  exact self_hit i.isLt h' ux he h

theorem low_cost (a : Facing J) {s : I → Bool} (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8≤Fintype.card U) (ht : unitPt t)
    (hm : names a s K U t k<2*r) : hits r (root t) (2*traceWidth 3 k) := by
  obtain ⟨G,hg,hf,hl,x,hx,y,hy,h₁,h₂⟩ := necessary hb hk ht
    (price_attains (by decide : 2≤3) a s (line_ok ht) hk.ge hu k)
  rw [Fintype.card_fin] at hl
  exact collision hg hf hx hy h₁ h₂ (lt_of_le_of_lt hl hm)

end Feedback.Mirror
end

open scoped InnerProductSpace Topology
open Real Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Feedback.Mirror

variable {x y t v : ℝ} {k m n r : ℕ} {G : Finset ℝ}
variable {J I K U : Type} [Fintype J] [Fintype K] [Fintype U]
variable {s : I → Bool} {a : Facing J}

def short (k r : ℕ) (t : ℝ) := unitPt t ∧ hits r (root t) (2*traceWidth 3 k)
def sleeve (k : ℕ) (t : ℝ) := Set.Icc (t-pix k/2) (t+pix k/2)
def sheets (k : ℕ) (S : Finset ℝ) := ⋃ t∈S,sleeve k t

theorem slice_diameter (ht : unitPt t) (hv : unitPt v)
    (he : |x-root t| ≤ 2*traceWidth 3 k) (hh : |x-root v| ≤ 2*traceWidth 3 k) :
    |t-v| ≤ pix k/2 := by
  have hp := abs_sub_le (root t) x (root v)
  rw [abs_sub_comm (root t) x] at hp
  rw [traceWidth,nu3] at he hh
  linarith only [hp,he,hh,(root_bilip ht hv).1,pix_pos k]

theorem cover (k r : ℕ) :
    ∃ S : Finset ℝ,S.card ≤ r*r*2*(2^r+1) ∧ ∀ t,short k r t → t∈sheets k S := by
  classical
  have hh (x : ℝ) : ∃ v : ℝ,∀ t,unitPt t → |x-root t|≤2*traceWidth 3 k → t∈sleeve k v := by
    by_cases h : ∃ t,unitPt t ∧ |x-root t|≤2*traceWidth 3 k
    · obtain ⟨v,hv,hx⟩ := h
      refine ⟨v,fun t ht h' => ?_⟩
      have hw := abs_le.mp (slice_diameter ht hv h' hx)
      exact ⟨by linarith only [hw],by linarith only [hw]⟩
    exact ⟨0,fun t ht hx => (h ⟨t,ht,hx⟩).elim⟩
  choose v hv using hh
  refine ⟨(mesh r).image v,Finset.card_image_le.trans (count r),?_⟩
  rintro t ⟨ht,x,hx,he⟩
  exact Set.mem_iUnion.mpr ⟨v x,Set.mem_iUnion.mpr
    ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,hv x t ht he⟩⟩

theorem finite_bound (k r : ℕ) :
    ∃ S : Finset ℝ,S.card ≤ r*r*2*(2^r+1) ∧
      ∀ (a : Facing J) (s : I → Bool) (K U : Type) [Fintype K] [Fintype U],
      Function.Surjective s → Fintype.card K=4 → 8≤Fintype.card U →
      ∀ t,unitPt t → names a s K U t k < 2*r → t∈sheets k S := by
  obtain ⟨S,hs,h⟩ := cover k r
  exact ⟨S,hs,fun a _ _ _ _ _ hb hk hu _ ht hm => h _ ⟨ht,low_cost a hb hk hu ht hm⟩⟩

def toll (k : ℕ) := 4*(Nat.log2 (k+2)+1)+2
def active (k : ℕ) := k-toll k

theorem count_tolled (k : ℕ) :
    active k*active k*2*(2^active k+1)*packWeight k ≤ 2^k := by
  by_cases h : k≤toll k
  · simp [active,Nat.sub_eq_zero_of_le h]
  let l := Nat.log2 (k+2)+1
  have hh : k+2 ≤ 2^l := (Nat.lt_log2_self (n:=k+2)).le
  have ha : active k ≤ 2^l := (Nat.sub_le _ _).trans (by omega)
  have hb : 2^active k+1 ≤ (2:ℕ)^active k*2 := by
    have : 0 < (2:ℕ)^active k := by positivity
    omega
  have hc : packWeight k ≤ 2^l*2^l := Nat.mul_le_mul (by omega : k+1≤2^l) hh
  refine le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha ha)) hb) hc) ?_
  have he : active k+l+l+1+1+l+l=k := by unfold active toll l at *; omega
  calc
    _ = (2:ℕ)^(active k+l+l+1+1+l+l) := by simp only [pow_add,pow_one];ring
    _ ≤ _ := by rw [he]

theorem small_cover (k : ℕ) :
    ∃ S : Finset ℝ,S.card*packWeight k ≤ 2^k ∧
      ∀ t,short k (active k) t → t∈sheets k S := by
  obtain ⟨S,hs,he⟩ := cover k (active k)
  exact ⟨S,(Nat.mul_le_mul_right _ hs).trans (count_tolled k),he⟩

theorem volume_bound {S : Finset ℝ} (h : S.card*packWeight k ≤ 2^k) :
    volume (sheets k S) ≤ ENNReal.ofReal (1/(packWeight k:ℝ)) := by
  have hs (t : ℝ) : volume (sleeve k t) ≤ ENNReal.ofReal (pix k) := by
    rw [sleeve,Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith only)
  unfold sheets
  apply (measure_biUnion_finset_le _ _).trans
  refine le_trans (Finset.sum_le_sum (fun t _ => hs t)) ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => (pix_pos k).le),Finset.sum_const,nsmul_eq_mul]
  have hp : 0<(packWeight k:ℝ) := by unfold packWeight;positivity
  have hh : (S.card:ℝ)*packWeight k≤2^k := by exact_mod_cast h
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hp,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hh (pix_pos k).le).trans_eq (pix_mul k)

theorem all_volume {S : ℕ → Finset ℝ} (h : ∀ k,(S k).card*packWeight k ≤ 2^k) :
    ∑' k,volume (sheets k (S k)) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  rintro (_|N)
  · simp
  refine le_trans (Finset.sum_le_sum (fun k _ => volume_bound (h k))) ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (fraction_sum _ zero_lt_one N).le

def hard (t : ℝ) := ∀ᶠ k : ℕ in atTop,¬ short k (active k) t

theorem typical : ∀ᵐ t : ℝ ∂volume, hard t := by
  choose S hs he using small_cover
  exact (ae_eventually_notMem ((all_volume hs).trans_lt ENNReal.one_lt_top).ne).mono
    (fun t ht => ht.mono (fun k hk h => hk (he k t h)))

theorem eventually_lower (a : Facing J) (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8≤Fintype.card U) (ht : unitPt t) (hh : hard t) :
    ∀ᶠ k : ℕ in atTop, 2*(k-toll k) ≤ names a s K U t k := by
  exact hh.mono (fun _ hp => le_of_not_gt (fun hm => hp ⟨ht,low_cost a hb hk hu ht hm⟩))

theorem slope_two (a : Facing J) (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8≤Fintype.card U) (ht : unitPt t) (hh : hard t) :
    Tendsto (perUnit (names a s K U t) id) atTop (𝓝 2) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    let w : ℕ → ℕ := fun k => names a s K U t k + 5*k
    have hh' : ∀ᶠ k : ℕ in atTop,streamSlope 5*k < w k +streamLoss 5 k := by
      refine ((eventually_lower a hb hk hu ht hh).and (eventually_gt_atTop 0)).mono (fun k hp => ?_)
      have hlog : Nat.log2 (k+2)≤Nat.log2 (7*k+1) := by
        rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
        exact Nat.log_mono_right (by omega)
      have hmin := (Nat.le_log2 (show k+2≠0 by omega)).mpr (show 2^1≤k+2 by omega)
      have ht' := hp.1
      unfold toll at ht'
      change 7*k < names a s K U t k + 5*k +
        ((Nat.log2 (7*k+1)+1)*8+2+2*(Nat.log2 (k+2)+1))
      omega
    have hr' : r+5 < (streamSlope 5:ℝ) := by
      norm_num [streamSlope,freeCount]
      linarith only [hr]
    refine ((eventual_lower hr' hh').and (eventually_gt_atTop 0)).mono (fun k hp => ?_)
    have he : perUnit w id k = perUnit (names a s K U t) id k + 5 := by
      simp only [perUnit,w,id,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,
        mul_div_cancel_right₀ _ (by exact_mod_cast hp.2.ne' : (k:ℝ)≠0)]
    rw [he] at hp
    exact (add_lt_add_iff_right 5).mp hp.1
  intro r hr
  exact rate_from_above (q:=2) (J:=97) terminal_grows (by decide : 0<1)
    (by simpa using hr) (by simpa using upper a s hk.ge hu ht)

theorem ae_two :
    ∀ᵐ t : ℝ ∂volume, unitPt t → ∀ (a : Facing J) (s : I → Bool)
      (K U : Type) [Fintype K] [Fintype U], Function.Surjective s →
      Fintype.card K=4 → 8≤Fintype.card U →
      Tendsto (perUnit (names a s K U t) id) atTop (𝓝 2) :=
  typical.mono (fun _ hh ht a _ _ _ _ _ hb hk hu => slope_two a hb hk hu ht hh)

end Feedback.Mirror
end

open scoped InnerProductSpace Topology
open Real Filter MeasureTheory
noncomputable section
namespace Feedback.Mirror

variable {x y t v c : ℝ}
variable {J I K U : Type} [Fintype J] [Fintype K] [Fintype U]

def offset (c t : ℝ) : Fin (3-1) → ℝ := MeasurableEquiv.finTwoArrow.symm (t,t+c)
def valid (c t : ℝ) := unitPt t ∧ unitPt (t+c)
def g (c t : ℝ) := perturbed 3 (offset c t)
def leftRoot (c t : ℝ) := pullMark (g c t) (2/5)
def rightRoot (c t : ℝ) := 1-leftRoot (-c) (t+c)

theorem axis_zero (t : ℝ) : offset 0 t=line t := by
  funext i
  fin_cases i
  · rfl
  change t+0=t
  exact add_zero _

theorem axis_ok (h : valid c t) : inSettings (n:=3) (offset c t) := by
  intro i
  fin_cases i
  · exact h.1
  exact h.2

theorem reverse_ok (h : valid c t) : valid (-c) (t+c) :=
  ⟨h.2,by simpa using h.1⟩

theorem shifted_formula (c t x : ℝ) :
    g c t x = x+(t*R x+c*B x)/8192000000 := by
  rw [g,perturbed,mu3,poly3]
  change x + 1/8192000000*(t*A x+(t+c)*B x)=_
  unfold R
  ring

theorem shifted_reflect (c t x : ℝ) :
    g c t (1-x)=1-g (-c) (t+c) x := by
  rw [shifted_formula,shifted_formula]
  unfold R A B
  ring

theorem shifted_law (ht : valid c t) : dial (g c t) :=
  perturbed_dial (by decide : 2≤3) (axis_ok ht)

theorem left_root (h : valid c t) : unitPt (leftRoot c t) ∧ g c t (leftRoot c t)=2/5 :=
  pullMark_in (shifted_law h) (by norm_num [unitPt])

theorem right_root (h : valid c t) : unitPt (rightRoot c t) ∧ g c t (rightRoot c t)=3/5 := by
  obtain ⟨hh,hv⟩ := left_root (reverse_ok h)
  rw [rightRoot,shifted_reflect,hv]
  exact ⟨⟨by linarith only [hh.1,hh.2],by linarith only [hh.1,hh.2]⟩,by norm_num⟩

theorem left_bilip (ht : valid c t) (hv : valid c v) :
    |t-v|/200000000 ≤ |leftRoot c t-leftRoot c v| ∧
    |leftRoot c t-leftRoot c v|≤|t-v|/150000000 := by
  obtain ⟨hx,hy⟩ := left_root hv
  obtain ⟨hx',hy'⟩ := left_root ht
  have h₀ := perturbed_shift (by decide : 2≤3) (axis_ok hv) hx
  change |g c v (leftRoot c v)-leftRoot c v|≤_ at h₀
  rw [mu3,sc3,hy,abs_sub_comm] at h₀
  let u : Fin (3-1) → ℝ := fun _ => 1
  have hh := poly_slope (by decide : 2≤3) zero_le_one
    (show ∀ i,|u i|≤1 by simp [u]) hx (show unitPt (2/5) by norm_num [unitPt])
  have he (z : ℝ) : seamPolynomial 3 u z=R z := by rw [poly3];simp [R,u]
  rw [he,he,sc3,mul_one,show R (2/5)=48 by norm_num [R,A,B]] at hh
  have h₂ : 47 ≤ R (leftRoot c v) ∧ R (leftRoot c v) ≤ 49 := by
    constructor <;> linarith only [abs_le.mp hh,h₀]
  have hd : |g c t (leftRoot c t)-g c t (leftRoot c v)-(leftRoot c t-leftRoot c v)| ≤
      1/32*|leftRoot c t-leftRoot c v| := warped_error (by decide : 2≤3) (axis_ok ht) hx' hx
  rw [hy',←hy,shifted_formula,shifted_formula] at hd
  have h₃ : |(v-t)*R (leftRoot c v)/8192000000-(leftRoot c t-leftRoot c v)| ≤
      1/32*|leftRoot c t-leftRoot c v| := by
    convert hd using 2
    ring
  let a := (v-t)*R (leftRoot c v)/8192000000
  let b := leftRoot c t-leftRoot c v
  have hl : 31/32*|b|≤|a| ∧ |a|≤33/32*|b| := by
    have hu := abs_sub_abs_le_abs_sub b a
    rw [abs_sub_comm b a] at hu
    change |a-b|≤1/32*|b| at h₃
    constructor <;> linarith only [hu,abs_sub_abs_le_abs_sub a b,h₃]
  unfold a b at hl
  rw [abs_div,abs_mul,abs_sub_comm v,abs_of_pos (show 0<R (leftRoot c v) by linarith only [h₂]),
    abs_of_pos (by norm_num : (0:ℝ)<8192000000)] at hl
  have h₄ := mul_le_mul_of_nonneg_left h₂.1 (abs_nonneg (t-v))
  have h₅ := mul_le_mul_of_nonneg_left h₂.2 (abs_nonneg (t-v))
  constructor <;> linarith only [hl,h₄,h₅,abs_nonneg (t-v)]

theorem right_bilip (ht : valid c t) (hv : valid c v) :
    |t-v|/200000000 ≤ |rightRoot c t-rightRoot c v| ∧
    |rightRoot c t-rightRoot c v|≤|t-v|/150000000 := by
  have h := left_bilip (reverse_ok ht) (reverse_ok hv)
  rw [add_sub_add_right_eq_sub] at h
  rw [rightRoot,rightRoot,sub_sub_sub_cancel_left,abs_sub_comm]
  simpa only [abs_sub_comm] using h

theorem offset_ae :
    ∀ᵐ c : ℝ ∂volume,∀ᵐ t : ℝ ∂volume,valid c t → ∀ (a : Facing J) (s : I → Bool)
      (K U : Type) [Fintype K] [Fintype U], Function.Surjective s →
      Fintype.card K=4 → 8≤Fintype.card U →
      Tendsto (perUnit (settingNames (by decide : 2≤3) a s K U (offset c t)) id) atTop (𝓝 3) := by
  have h := (volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow
  rw [Measure.volume_eq_prod ℝ ℝ] at h
  have hp := h.comp (measurePreserving_prod_add_swap volume volume)
  have hz := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae
    (typical_bound (by decide : 2≤3)))
  refine hz.mono (fun c hc => hc.mono (fun t ht hv a s K U _ _ hb hk hu => ?_))
  have he := typical_limit (by decide : 2≤3) a hb (axis_ok hv) ht hk hu
  simpa only [show streamSlope 3=3 by decide,Nat.cast_ofNat] using he

end Feedback.Mirror
end

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback.Mirror

variable {x y t v c d e r s w : ℝ} {k j : ℕ} {G : Finset ℝ}
variable {J I K U : Type} [Fintype J] [Fintype K] [Fintype U]

def slots (e : ℝ) (i : ℕ) : ℝ :=
  if i=0 then -4/5+3*e/2 else if i=1 then -2/5-e/2
  else if i=2 then 2/5+e/2 else 4/5-3*e/2

def cap (d : ℝ) := 1/5+d^2/480

theorem slack (hd : unitPt d) (he : |e|≤d/128) (hr : |r|≤d^2/4000)
    (hw : |w|≤1) :
    1/5+5*e^2/4+w*r+r^2≤cap d := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h₁
  have h₂ : |r|≤1 := by linarith only [hr,pow_le_pow_left₀ hd.1 hd.2 2]
  have h₃ : w*r≤|r| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hw
  have h₄ : r^2≤|r| := by
    rw [← sq_abs,pow_two]
    exact mul_le_of_le_one_left (abs_nonneg _) h₂
  unfold cap
  linarith only [h₁,h₃,h₄,hr,sq_nonneg d]

theorem six (hd : unitPt d) (he : |e|≤d/128) (hr : |r|≤d^2/4000)
    (hs : |s|≤d^2/4000) :
    linkPay (slots e) 0 (-1) ≤ cap d ∧
    linkPay (slots e) 0 (-1/5+e+r) ≤ cap d ∧
    linkPay (slots e) 1 (-1/5+e+r) ≤ cap d ∧
    linkPay (slots e) 1 (1/5-e+s) ≤ cap d ∧
    linkPay (slots e) 2 (1/5-e+s) ≤ cap d ∧
    linkPay (slots e) 2 1 ≤ cap d := by
  have h₀ : 1/5+5*e^2/4 ≤ cap d := by
    simpa using slack hd he (show |(0:ℝ)|≤d^2/4000 by rw [abs_zero];positivity)
      (show |(0:ℝ)|≤1 by norm_num)
  have h₁ := slack hd he hr (show |4/5+e|≤1 by
    apply abs_le.mpr; constructor <;> linarith only [abs_le.mp he,hd.2])
  have h₂ := slack hd he hr (show |-2/5+2*e|≤1 by
    apply abs_le.mpr; constructor <;> linarith only [abs_le.mp he,hd.2])
  have h₃ := slack hd he hs (show |2/5-2*e|≤1 by
    apply abs_le.mpr; constructor <;> linarith only [abs_le.mp he,hd.2])
  have h₄ := slack hd he hs (show |-4/5-e|≤1 by
    apply abs_le.mpr; constructor <;> linarith only [abs_le.mp he,hd.2])
  norm_num [linkPay,slots,lens]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h₀,h₁,h₂,h₃,h₄]

theorem motion (hx : unitPt x) (hc : |c| ≤ 1024*d^2) (t : ℝ) :
    |2*(g c t x-f t x)| ≤ d^2/4000 := by
  have h₁ : |x|≤1 := by rw [abs_of_nonneg hx.1];exact hx.2
  have h₂ : |x-2/5|≤1 := by apply abs_le.mpr;constructor <;> linarith only [hx.1,hx.2]
  have h₃ : |x-1|≤1 := by apply abs_le.mpr;constructor <;> linarith only [hx.1,hx.2]
  have h₄ : |B x|≤1000 := by
    rw [B,abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<1000 by norm_num)]
    exact (mul_le_of_le_one_right (by positivity) h₃).trans
      ((mul_le_of_le_one_right (by positivity) h₂).trans
        (mul_le_of_le_one_right (by norm_num) h₁))
  have h₅ := mul_le_mul hc h₄ (abs_nonneg _) (by positivity)
  rw [shifted_formula,formula,show 2*(x+(t*R x+c*B x)/8192000000-(x+t*R x/8192000000))
      = c*B x/4096000000 by ring,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4096000000)]
  linarith only [h₅,sq_nonneg d]

theorem table_shared (ht : valid c t) (hd : unitPt d) (hc : |c| ≤ 1024*d^2)
    (hx : x∈G) (hy : 1-x∈G) (hx' : 0<x) (hy' : x<1/2)
    (he : |2*(f t x-2/5)| ≤ d/128) :
    cutChain (unitLine (light (g c t))) G (slots (2*(f t x-2/5))) (walls x) 3 (cap d) := by
  rw [light_decode (shifted_law ht)]
  have hz := ordered hx hy hx' hy'
  have h₀ : ripple (g c t 0)= -1 := by rw [ripple,(shifted_law ht).2.2.1];ring
  have h₁ : ripple (g c t 1)=1 := by rw [ripple,(shifted_law ht).2.2.2];ring
  have ha : ripple (g c t x)=-1/5+2*(f t x-2/5)+2*(g c t x-f t x) := by unfold ripple;ring
  have hb : ripple (g c t (1-x))=1/5-2*(f t x-2/5)+2*(g c t (1-x)-f t (1-x)) := by
    rw [reflect];unfold ripple;ring
  obtain ⟨p₀,p₁,p₂,p₃,p₄,p₅⟩ := six hd he
    (motion (show unitPt x by constructor <;> linarith only [hx',hy']) hc t)
    (motion (show unitPt (1-x) by constructor <;> linarith only [hx',hy']) hc t)
  refine ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,?_,?_⟩
  · intro i hi
    interval_cases i
    · rw [show walls x 0=0 from rfl,h₀];exact p₀
    · rw [show walls x 1=x from rfl,ha];exact p₂
    rw [show walls x 2=1-x from rfl,hb];exact p₄
  intro i hi
  interval_cases i
  · rw [show walls x (0+1)=x from rfl,ha];exact p₁
  · rw [show walls x (1+1)=1-x from rfl,hb];exact p₃
  rw [show walls x (2+1)=1 from rfl,h₁];exact p₅

theorem near_upper (a : Facing J) (s : I → Bool)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U)
    (ht : valid c t) (hc : |c| ≤ 1024*traceWidth 3 k^2) :
    settingNames (by decide : 2≤3) a s K U (offset c t) k ≤ 2*k+97 := by
  let j := k+48
  let x := roundedGate (root t) j
  obtain ⟨hx,hr⟩ := root_law ht.1
  have hp := root_position ht.1
  have hh := rounded_distance (root t) j
  have hl := pix_le (by unfold j;omega : 3≤j)
  rw [show pix 3=1/8 by norm_num [pix]] at hl
  have h₁ : 0<x := by unfold x; linarith only [hp.1,hh.2,hl]
  have h₂ : x<1/2 := by unfold x;linarith only [hp.2.1,hh.1]
  have ha := (Finset.mem_insert.mp (rounded_included hx.1 (by linarith only [hp.2.1]) j)).resolve_left h₁.ne'
  have h₃ : 0<1-x := by linarith only [h₂]
  have h₄ : 1-x<1 := by linarith only [h₁]
  have hb := rounded_included h₃.le h₄ j
  rw [show roundedGate (1-x) j=1-x from reflect_cut (root t) j] at hb
  have hmem := (Finset.mem_insert.mp hb).resolve_left h₃.ne'
  have hq := (Finset.card_union_le (cutOrbit (root t) j) (cutOrbit (1-x) j)).trans
    (Nat.add_le_add (orbit_capacity _ _) (orbit_capacity _ _))
  have hd : unitPt (traceWidth 3 k) := by
    have h := (width_scale (by decide : 2≤3) k).1
    exact ⟨h.1.le,h.2⟩
  have hs := (sandwich ht.1 hx (show unitPt x from
    ⟨h₁.le,by linarith only [h₂]⟩)).2
  rw [hr,abs_of_nonneg hh.1,abs_sub_comm (2/5)] at hs
  have hsmall : |2*(f t x-2/5)| ≤ traceWidth 3 k/128 := by
    have he : root t-x ≤ pix (k+48) := hh.2
    rw [pixel_product,show pix 48=1/281474976710656 by norm_num [pix]] at he
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),traceWidth,nu3]
    linarith only [he,hs,pix_pos k]
  have hh' := table_shared ht hd hc (Finset.mem_union_left _ ha)
    (Finset.mem_union_right _ hmem) h₁ h₂ hsmall
  have hu' := chain_deploy (light_linear (shifted_law ht) a) s
    (cuts_in_union (orbit_inside _ _) (orbit_inside _ _)) hh'
    (by unfold cap;positivity)
    (show routeDomain true _ (Fintype.card (Fin (2*k+97))) from
      ⟨by rw [Fintype.card_fin];unfold j at *;omega,
        fun _ => forward_union (orbit_forward _ _) (orbit_forward _ _)⟩)
    hk hu
  refine price_at (show settingFits (n:=3) (by decide) a s (Fin (2*k+97)) K U k (offset c t) from
    ⟨axis_ok ht,?_⟩)
  have hn : cap (traceWidth 3 k)=floorCost true 3+traceWidth 3 k^2/(16*(3:ℕ)*denom true 3) := by
    norm_num [cap,floorCost,d3]
  rw [hn] at hu'
  exact hu'

end Feedback.Mirror
end

#print axioms Feedback.Mirror.line_ok
#print axioms Feedback.Mirror.law
#print axioms Feedback.Mirror.d3
#print axioms Feedback.Mirror.sc3
#print axioms Feedback.Mirror.mu3
#print axioms Feedback.Mirror.nu3
#print axioms Feedback.Mirror.narrow
#print axioms Feedback.Mirror.floor_left
#print axioms Feedback.Mirror.floor_right
#print axioms Feedback.Mirror.poly3
#print axioms Feedback.Mirror.mu_bound
#print axioms Feedback.Mirror.sandwich
#print axioms Feedback.Mirror.formula
#print axioms Feedback.Mirror.reflect
#print axioms Feedback.Mirror.root_law
#print axioms Feedback.Mirror.root_position
#print axioms Feedback.Mirror.slope
#print axioms Feedback.Mirror.root_bilip
#print axioms Feedback.Mirror.necessary
#print axioms Feedback.Mirror.ordered
#print axioms Feedback.Mirror.reflect_cut
#print axioms Feedback.Mirror.mirror_compiler
#print axioms Feedback.Mirror.round_paid
#print axioms Feedback.Mirror.upper
#print axioms Feedback.Mirror.count
#print axioms Feedback.Mirror.exact_mesh
#print axioms Feedback.Mirror.self_hit
#print axioms Feedback.Mirror.self_reflected
#print axioms Feedback.Mirror.cross_hit
#print axioms Feedback.Mirror.collision
#print axioms Feedback.Mirror.low_cost
#print axioms Feedback.Mirror.slice_diameter
#print axioms Feedback.Mirror.cover
#print axioms Feedback.Mirror.finite_bound
#print axioms Feedback.Mirror.count_tolled
#print axioms Feedback.Mirror.small_cover
#print axioms Feedback.Mirror.volume_bound
#print axioms Feedback.Mirror.all_volume
#print axioms Feedback.Mirror.typical
#print axioms Feedback.Mirror.eventually_lower
#print axioms Feedback.Mirror.slope_two
#print axioms Feedback.Mirror.ae_two
#print axioms Feedback.Mirror.axis_zero
#print axioms Feedback.Mirror.axis_ok
#print axioms Feedback.Mirror.reverse_ok
#print axioms Feedback.Mirror.shifted_formula
#print axioms Feedback.Mirror.shifted_reflect
#print axioms Feedback.Mirror.shifted_law
#print axioms Feedback.Mirror.left_root
#print axioms Feedback.Mirror.right_root
#print axioms Feedback.Mirror.left_bilip
#print axioms Feedback.Mirror.right_bilip
#print axioms Feedback.Mirror.offset_ae
#print axioms Feedback.Mirror.slack
#print axioms Feedback.Mirror.six
#print axioms Feedback.Mirror.motion
#print axioms Feedback.Mirror.table_shared
#print axioms Feedback.Mirror.near_upper

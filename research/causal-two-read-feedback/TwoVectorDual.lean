import TwoFreeWindows
import TwoBallCover

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RiskSeparation

open scoped Pointwise

variable {S : Type} [Fintype S] {X : Type} [TopologicalSpace X]

/-- Compare the entire risk vector to a constant using one finite
distribution. Compactness prevents losing the exact boundary. -/
def aboveImage (C : Set X) (g : X → S → ℝ) : Set (S → ℝ) :=
  {y | ∃ x∈C,∀ i,g x i≤y i}

omit [Fintype S] in
theorem above_closed {C : Set X} {g : X → S → ℝ}
    (hc : IsCompact C) (hg : Continuous g) : IsClosed (aboveImage C g) := by
  have he : aboveImage C g=g '' C+Set.Ici (0 : S → ℝ) := by
    ext y
    constructor
    · rintro ⟨x,hx,ha⟩
      exact Set.mem_add.mpr ⟨_,⟨x,hx,rfl⟩,y-g x,sub_nonneg.mpr (Pi.le_def.mpr ha),
        add_sub_cancel _ _⟩
    intro h
    obtain ⟨_,⟨x,hx,rfl⟩,z,hz,rfl⟩ := Set.mem_add.mp h
    exact ⟨x,hx,Pi.le_def.mp (le_add_of_nonneg_right hz)⟩
  rw [he]
  exact isClosed_Ici.add_left_of_isCompact (hc.image hg)

omit [TopologicalSpace X] [Fintype S] in
theorem above_convex [AddCommGroup X] [Module ℝ X] {C : Set X} {g : X → S → ℝ} (hc : Convex ℝ C)
    (hg : ∀ x∈C,∀ y∈C,∀ a b : ℝ,0≤a → 0≤b → a+b=1 →
      ∀ i,g (a • x+b • y) i≤a*g x i+b*g y i) : Convex ℝ (aboveImage C g) := by
  rintro _ ⟨x,hx,ux⟩ _ ⟨y,hy,uy⟩ a b ha hb he
  exact ⟨_,hc hx hy ha hb he,fun i => (hg x hx y hy a b ha hb he i).trans
    (add_le_add (mul_le_mul_of_nonneg_left (ux i) ha) (mul_le_mul_of_nonneg_left (uy i) hb))⟩

theorem strict_prices [DecidableEq S] (f : (S → ℝ) →L[ℝ] ℝ) (x : S → ℝ)
    (E : ℝ) (hx : f (fun _ => E)<f x)
    (hn : ∀ i : S,∀ u : ℝ,0≤u → f (fun _ => E)<f (x+u • flag i)) :
    0<f 1 ∧ ∀ i,0≤f (flag i) := by
  have hp (i : S) : 0≤f (flag i) := by
    by_contra! hl
    have hh := hn i ((f (fun _ => E)-f x)/f (flag i))
      (div_nonneg_of_nonpos (sub_nonpos.mpr hx.le) hl.le)
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hl.ne] at hh
    linarith only [hh]
  refine ⟨?_,hp⟩
  have he := flag_read f 1
  simp only [Pi.one_apply,mul_one] at he
  rw [←he]
  apply Finset.sum_pos' (fun i _ => hp i)
  by_contra! ha
  have hz (y : S → ℝ) : f y=0 := by
    rw [←flag_read]
    exact Finset.sum_eq_zero fun i hi => by rw [le_antisymm (ha i hi) (hp i),zero_mul]
  rw [hz,hz] at hx
  exact lt_irrefl _ hx

theorem price_test {C : Set X} {g : X → S → ℝ} (E : ℝ) (hc : IsCompact C)
    (hne : C.Nonempty) (hg : Continuous g) (hv : Convex ℝ (aboveImage C g))
    (h : ∀ w : S → ℝ,distribution w → ∃ x∈C,(∑ i,w i*g x i)≤E) :
    ∃ x∈C,∀ i,g x i≤E := by
  classical
  change (fun _ => E)∈aboveImage C g
  by_contra hn
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_point_closed hv (above_closed hc hg) hn
  obtain ⟨x,hx⟩ := hne
  have hp : 0<f 1 ∧ ∀ i,0≤f (flag i) := by
    refine strict_prices f (g x) E (hf.trans (hu _ ⟨x,hx,fun _ => le_rfl⟩)) ?_
    intro i t ht
    refine hf.trans (hu _ ⟨x,hx,fun j => ?_⟩)
    change g x j≤g x j+t*flag i j
    exact le_add_of_nonneg_right (mul_nonneg ht (by unfold flag;split <;> norm_num))
  obtain ⟨y,hy,he⟩ := h _ (pmf_normalize f hp.1 hp.2)
  simp only [div_mul_eq_mul_div,←Finset.sum_div,flag_read] at he
  have ht := hf.trans (hu (g y) ⟨y,hy,fun _ => le_rfl⟩)
  rw [show (fun _ : S => E)=E • (1 : S → ℝ) by ext;simp,map_smul,smul_eq_mul] at ht
  exact (not_lt.mpr ((div_le_iff₀ hp.1).mp he)) ht

end RiskSeparation

section AllPrice

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

theorem all_price_tests {A : Type} {C : Set X} (g : X → A → ℝ) (E : ℝ)
    (hc : IsCompact C) (hn : C.Nonempty) (hv : Convex ℝ C)
    (hg : ∀ i,Continuous (fun x => g x i))
    (hm : ∀ x∈C,∀ y∈C,∀ a b : ℝ,0≤a → 0≤b → a+b=1 →
      ∀ i,g (a • x+b • y) i≤a*g x i+b*g y i)
    (h : ∀ s : Finset A,∀ w : (↥s) → ℝ,distribution w →
       ∃ x∈C,(∑ i : ↥s,w i*g x i.val)≤E) :
    ∃ x∈C,∀ i,g x i≤E := by
  let F (i : A) := {x : X | g x i≤E}
  have hF (i : A) : IsClosed (F i) := isClosed_le (hg i) continuous_const
  have hs (s : Finset A) : (C ∩ ⋂ i ∈ s,F i).Nonempty := by
    let u (x : X) (i : ↥s) := g x i.val
    have he : Convex ℝ (aboveImage C u) := above_convex hv
      (fun x hx y hy a b ha hb hab i => hm x hx y hy a b ha hb hab i.val)
    obtain ⟨x,hx,ht⟩ := price_test (g:=u) E hc hn (continuous_pi fun i => hg i.val) he (h s)
    exact ⟨x,hx,Set.mem_iInter₂.mpr fun i hi => ht ⟨i,hi⟩⟩
  obtain ⟨x,hx,ht⟩ := hc.inter_iInter_nonempty F hF hs
  exact ⟨x,hx,Set.mem_iInter.mp ht⟩

end AllPrice

section LiftPlane

variable {J : Type} [Fintype J]

def liftPlane (u : ℝ) (x : Plane J) : Plane (Option J) :=
  WithLp.toLp 2 fun | none => u | some i => x i

def restPlane (v : Plane (Option J)) : Plane J :=
  WithLp.toLp 2 fun i => v (some i)

theorem lift_rest (v : Plane (Option J)) : liftPlane (v none) (restPlane v)=v := by
  apply PiLp.ext
  rintro (_|i) <;> rfl

theorem lift_inner (u v : ℝ) (x y : Plane J) :
    ⟪liftPlane u x,liftPlane v y⟫_ℝ=u*v+⟪x,y⟫_ℝ := by
  rw [plane_product,Fintype.sum_option,plane_product]
  rfl

theorem lift_sq (u : ℝ) (x : Plane J) : ‖liftPlane u x‖^2=u^2+‖x‖^2 := by
  rw [←real_inner_self_eq_norm_sq,lift_inner,real_inner_self_eq_norm_sq,sq u]

theorem rest_sq (v : Plane (Option J)) :
    v none^2+‖restPlane v‖^2=‖v‖^2 := by rw [←lift_sq,lift_rest]

def targetPlane (t : Facing J) := liftPlane 4 ((3:ℝ) • t.v)

theorem target_sq (t : Facing J) : ‖targetPlane t‖^2=25 := by
  rw [targetPlane,lift_sq,norm_smul,Real.norm_eq_abs,t.norm]
  norm_num

theorem target_plane_norm (t : Facing J) : ‖targetPlane t‖=5 := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (by norm_num),target_sq]
  norm_num

theorem target_inner (t : Facing J) (x : Plane (Option J)) :
    ⟪targetPlane t,x⟫_ℝ=4*x none+3*⟪t.v,restPlane x⟫_ℝ := by
  rw [←real_inner_smul_left,←lift_inner,lift_rest]
  rfl

end LiftPlane

section Routing

structure Wiring (M K L : Type) where
  pick : M → Bool → K
  tag : K → Bool
  last : K → Bool → L
  key : L → Bool × Bool

abbrev Yard (J : Type) [Fintype J] (K L : Type) :=
  (K → Plane (Option J)) × (L → ℝ)

variable {J : Type} [Fintype J]
variable {I M K L : Type}

def keyed (D : Wiring M K L) (m : M) :=
  ∀ r,D.tag (D.pick m r)=r ∧ ∀ y,D.key (D.last (D.pick m r) y)=(r,y)

def capAvg (D : Wiring M K L) (p : L → ℝ) (j : K) :=
  fair fun y => p (D.last j y)

def cones (D : Wiring M K L) (X : Yard J K L) :=
  (∀ j,‖X.1 j‖≤capAvg D X.2 j) ∧ ∀ l,0≤X.2 l

def pocket (J : Type) [Fintype J] (D : Wiring M K L) : Set (Yard J K L) :=
  {X | cones D X ∧ ∀ l,X.2 l≤5}

def variableCharge (D : Wiring M K L) (X : Yard J K L) (t : Facing J) (j : K) :=
  capAvg D (fun l => X.2 l^2) j-2*⟪targetPlane t,X.1 j⟫_ℝ

def coneCost (D : Wiring M K L) (X : Yard J K L) (t : Facing J) (m : M) :=
  25+fair fun r => variableCharge D X t (D.pick m r)

theorem pocket_point (J : Type) [Fintype J] (D : Wiring M K L) :
    (pocket J D).Nonempty := by
  refine ⟨(0,0),⟨fun j => ?_,fun _ => le_rfl⟩,fun _ => ?_⟩
  · simp [capAvg,fair]
  norm_num

theorem cap_hom (D : Wiring M K L) (p q : L → ℝ) (j : K) (a b : ℝ) :
    capAvg D (a • p+b • q) j=a*capAvg D p j+b*capAvg D q j := by
  simp only [capAvg,fair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem pocket_convex (J : Type) [Fintype J] (D : Wiring M K L) :
    Convex ℝ (pocket J D) := by
  rintro X ⟨⟨hx,hx₀⟩,hx₁⟩ Y ⟨⟨hy,hy₀⟩,hy₁⟩ a b ha hb hab
  refine ⟨⟨fun j => ?_,fun l => ?_⟩,fun l => ?_⟩
  · change ‖a • X.1 j+b • Y.1 j‖≤capAvg D (a • X.2+b • Y.2) j
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
      abs_of_nonneg hb,cap_hom]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx j) ha) (mul_le_mul_of_nonneg_left (hy j) hb)
  · exact add_nonneg (mul_nonneg ha (hx₀ l)) (mul_nonneg hb (hy₀ l))
  change a*X.2 l+b*Y.2 l≤5
  linarith only [hab,mul_le_mul_of_nonneg_left (hx₁ l) ha,mul_le_mul_of_nonneg_left (hy₁ l) hb]

theorem cap_continuous (J : Type) [Fintype J] (D : Wiring M K L) (j : K) :
    Continuous fun X : Yard J K L => capAvg D X.2 j := by
  unfold capAvg fair
  fun_prop

theorem cone_continuous (D : Wiring M K L) (t : Facing J) (m : M) :
    Continuous fun X : Yard J K L => coneCost D X t m := by
  unfold coneCost variableCharge capAvg fair
  fun_prop

end Routing

section PocketCompact

variable {J : Type} [Fintype J]
variable {I M K L : Type}

theorem pocket_closed (J : Type) [Fintype J] (D : Wiring M K L) :
    IsClosed (pocket J D) := by
  have he : pocket J D=
      (⋂ j : K,{X : Yard J K L | ‖X.1 j‖≤capAvg D X.2 j}) ∩
      (⋂ l : L,{X : Yard J K L | 0≤X.2 l}) ∩ ⋂ l : L,{X : Yard J K L | X.2 l≤5} := by
    ext X
    simp only [pocket,cones,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [he]
  refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun j => ?_)
    (isClosed_iInter fun l => ?_)) (isClosed_iInter fun l => ?_)
  · exact isClosed_le (by fun_prop) (cap_continuous J D j)
  · exact isClosed_le continuous_const ((continuous_apply l).comp continuous_snd)
  exact isClosed_le ((continuous_apply l).comp continuous_snd) continuous_const

theorem pocket_compact (J : Type) [Fintype J] (D : Wiring M K L) :
    IsCompact (pocket J D) := by
  have hu : IsCompact {v : K → Plane (Option J) | ∀ j,v j∈Metric.closedBall 0 5} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hv : IsCompact {p : L → ℝ | ∀ l,p l∈Set.Icc 0 5} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine (hu.prod hv).of_isClosed_subset (pocket_closed J D) ?_
  rintro X ⟨⟨ha,hb⟩,hc⟩
  refine ⟨fun j => ?_,fun l => ⟨hb l,hc l⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (ha j).trans (fair_le fun _ => hc _)

theorem cost_jensen (D : Wiring M K L) (t : Facing J) (m : M)
    (X Y : Yard J K L) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (he : a+b=1) :
    coneCost D (a • X+b • Y) t m≤a*coneCost D X t m+b*coneCost D Y t m := by
  have he' (x y : ℝ) : (a*x+b*y)^2≤a*x^2+b*y^2 := by
    rw [show a=1-b by linarith only [he]]
    linarith only [mul_nonneg (mul_nonneg (show 0≤1-b by linarith only [ha,he]) hb)
      (sq_nonneg (x-y))]
  have hv (j : K) : variableCharge D (a • X+b • Y) t j≤
      a*variableCharge D X t j+b*variableCharge D Y t j := by
    change capAvg D (fun l => (a*X.2 l+b*Y.2 l)^2) j-
      2*⟪targetPlane t,a • X.1 j+b • Y.1 j⟫_ℝ≤_
    simp only [variableCharge,capAvg,fair,inner_add_right,real_inner_smul_right]
    linarith only [he' (X.2 (D.last j true)) (Y.2 (D.last j true)),
      he' (X.2 (D.last j false)) (Y.2 (D.last j false))]
  unfold coneCost fair
  linarith only [he,hv (D.pick m true),hv (D.pick m false)]

end PocketCompact

section PriceCone

variable {J : Type} [Fintype J]
variable {I M K L : Type}

def toWiring (B : BallTables J M K L) : Wiring M K L where
  pick := B.pick
  tag j := (B.slot j).sign
  last := B.last
  key l := ((B.book l).1,(B.book l).2.1)

def tipPrice (B : BallTables J M K L) (l : L) := max 0 (B.book l).2.2

def conePoint (s : Socket J) := liftPlane s.a ((3:ℝ) • s.x)

theorem cone_norm (s : Socket J) : ‖conePoint s‖=radialMean s.p := by
  rw [←sq_eq_sq₀ (norm_nonneg _) s.positive.le,conePoint,lift_sq,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,←s.joins]
  ring

theorem cone_charge (s : Socket J) (t : Facing J) :
    25+fair (fun y => s.p y^2)-2*⟪targetPlane t,conePoint s⟫_ℝ=socketBill t s := by
  rw [sq_mean,targetPlane,conePoint,lift_inner,real_inner_smul_left,real_inner_smul_right,
    socketBill,norm_sub_sq_real,t.norm]
  linarith only [s.joins]

def toYard (B : BallTables J M K L) : Yard J K L :=
  (fun j => if ∀ y,tipPrice B (B.last j y)=(B.slot j).p y then
    conePoint (B.slot j) else 0,tipPrice B)

theorem to_cones (B : BallTables J M K L) : cones (toWiring B) (toYard B) := by
  refine ⟨fun j => ?_,fun _ => le_max_left _ _⟩
  change ‖if ∀ y,tipPrice B (B.last j y)=(B.slot j).p y then
    conePoint (B.slot j) else 0‖≤fair (fun y => tipPrice B (B.last j y))
  split
  · next he => simp only [he,cone_norm,radialMean,le_refl]
  rw [norm_zero]
  exact le_fair fun y => le_max_left _ _

theorem to_keyed {B : BallTables J M K L} {m : M} (h : ballWired B m) :
    keyed (toWiring B) m := by
  intro r
  refine ⟨(h r).1,fun y => ?_⟩
  simp only [toWiring,(h r).2 y]

theorem tip_price_used {B : BallTables J M K L} {m : M} (h : ballWired B m) (r y : Bool) :
    tipPrice B (B.last (B.pick m r) y)=(B.slot (B.pick m r)).p y := by
  rw [tipPrice,(h r).2 y]
  exact max_eq_right ((laneSlot B m r).radial y)

theorem cone_to_cost {B : BallTables J M K L} {m : M} (h : ballWired B m)
    (t : Facing J) : coneCost (toWiring B) (toYard B) t m=ballBill t B m := by
  have he (r : Bool) : variableCharge (toWiring B) (toYard B) t (B.pick m r)=
      socketBill t (laneSlot B m r)-25 := by
    have hk := tip_price_used h r
    simp only [variableCharge,capAvg,toWiring,toYard,hk,implies_true,ite_true,laneSlot]
    linarith only [cone_charge (B.slot (B.pick m r)) t]
  change 25+fair (fun r => variableCharge _ _ t (B.pick m r))=_
  simp only [he,ballBill,fair]
  ring

end PriceCone

section DeployCone

variable {J : Type} [Fintype J]
variable {I M K L : Type}

def scaledCmd (x : Plane (Option J)) (r : Bool) (hx : ‖x‖≤1) : PanelCmd J where
  c := √(1-‖restPlane x‖^2)
  v := sg r • restPlane x
  unit := by
    have he := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx
    rw [norm_smul,Real.norm_eq_abs,sg_abs,one_mul,sq_sqrt]
    · ring
    linarith only [rest_sq x,sq_nonneg (x none),he]

theorem scaled_hit (x : Plane (Option J)) (r : Bool) (hx : ‖x‖≤1) (t : Facing J) :
    ⟪targetPlane t,x⟫_ℝ≤response t (sg r) (scaledCmd x r hx) none := by
  have he := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx
  have hu : x none≤√(1-‖restPlane x‖^2) :=
    (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp (by
      rw [sq_abs,sq_sqrt] <;> linarith only [rest_sq x,sq_nonneg (x none),he]))
  rw [target_inner,response_zero]
  simp only [scaledCmd,real_inner_smul_right]
  linarith only [hu,congrArg (fun u => u*⟪t.v,restPlane x⟫_ℝ) (sg_sq r)]

theorem norm_unit_scale {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {x : A} {q : ℝ} (hx : ‖x‖≤q) :
    ‖q⁻¹ • x‖≤1 ∧ q • q⁻¹ • x=x := by
  rcases (norm_nonneg x).trans hx |>.eq_or_lt with he|he
  · have hz := norm_eq_zero.mp (le_antisymm (hx.trans_eq he.symm) (norm_nonneg _))
    simp [hz]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),smul_smul,
    mul_inv_cancel₀ he.ne',one_smul]
  exact ⟨(inv_mul_le_iff₀ he).mpr (by simpa using hx),rfl⟩

variable {D : Wiring M K L} {X : Yard J K L}

def radialCommand (h : cones D X) (j : K) : PanelCmd J :=
  scaledCmd _ (D.tag j) (norm_unit_scale (h.1 j)).1

theorem radial_hit (h : cones D X) (j : K) (t : Facing J) :
    ⟪targetPlane t,X.1 j⟫_ℝ≤
      capAvg D X.2 j*response t (sg (D.tag j)) (radialCommand h j) none := by
  obtain ⟨hu,he⟩ := norm_unit_scale (h.1 j)
  have hp := mul_le_mul_of_nonneg_left (scaled_hit _ (D.tag j) hu t)
    ((norm_nonneg _).trans (h.1 j))
  rw [←real_inner_smul_right,he] at hp
  exact hp

end DeployCone

section ConeTables

variable {J : Type} [Fintype J]
variable {I M K L : Type}

variable {D : Wiring M K L} {X : Yard J K L}

def coneTables (h : cones D X) : VectorTables J M K L where
  first _ := axis
  hand := D.pick
  second := radialCommand h
  save := D.last
  decode l := socketReply J (D.key l).1 (D.key l).2 (X.2 l)

theorem cone_tables_sound (h : cones D X) (t : Facing J) {m : M} (hm : keyed D m) :
    bladeCost t (vectorRow (coneTables h) m)≤coneCost D X t m := by
  have he (r : Bool) : bladeSlice t (vectorRow (coneTables h) m) r ≤
      25+variableCharge D X t (D.pick m r) := by
    have hy : vectorPair (coneTables h) (D.pick m r)=
        fun y => socketReply J r y (X.2 (D.last (D.pick m r) y)) := by
      funext y
      simp only [vectorPair,coneTables,(hm r).2 y]
    change bladeLane t (sg r*1) (radialCommand h (D.pick m r))
      (vectorPair (coneTables h) (D.pick m r))≤_
    rw [hy,mul_one,vector_radial_bill]
    have hh := radial_hit h (D.pick m r) t
    rw [(hm r).1] at hh
    rw [variableCharge,capAvg,sq_mean]
    unfold radialMean
    unfold capAvg at hh
    linarith only [hh]
  rw [blade_decomposition,coneCost]
  unfold fair
  linarith only [he false,he true]

def coneFits (online : Bool) (W : List I → Facing J) (M K L : Type) (E : ℝ) :=
  ∃ (f : List I → M) (D : Wiring M K L) (X : Yard J K L),
    writes online f ∧ (∀ w,keyed D (f w)) ∧ cones D X ∧
    ∀ w,coneCost D X (W w) (f w)≤E

theorem cones_suffice {online : Bool} {W : List I → Facing J} {E : ℝ}
    (h : coneFits online W M K L E) : bladeFits online W M K L E := by
  obtain ⟨f,D,X,hf,hd,hx,hc⟩ := h
  exact ⟨f,coneTables hx,hf,fun w => (cone_tables_sound hx _ (hd w)).trans (hc w)⟩

theorem vector_cones (online : Bool) (W : List I → Facing J)
    (M K L : Type) {E : ℝ} (hE : E≤1/4) :
    bladeFits online W M K L E ↔ coneFits online W M K L E := by
  refine ⟨?_,cones_suffice⟩
  intro h
  obtain ⟨f,B,hf,hb⟩ := (exact_vector_budgets _ _ _ _ _ hE).mp h
  exact ⟨f,toWiring B,toYard B,hf,fun w => to_keyed (hb w).1,to_cones B,fun w =>
    (cone_to_cost (hb w).1 (W w)).trans_le (hb w).2⟩

end ConeTables

end Feedback

#print axioms Feedback.above_closed
#print axioms Feedback.above_convex
#print axioms Feedback.strict_prices
#print axioms Feedback.price_test
#print axioms Feedback.all_price_tests
#print axioms Feedback.lift_rest
#print axioms Feedback.lift_inner
#print axioms Feedback.lift_sq
#print axioms Feedback.rest_sq
#print axioms Feedback.target_sq
#print axioms Feedback.target_plane_norm
#print axioms Feedback.target_inner
#print axioms Feedback.pocket_point
#print axioms Feedback.cap_hom
#print axioms Feedback.pocket_convex
#print axioms Feedback.cap_continuous
#print axioms Feedback.cone_continuous
#print axioms Feedback.pocket_closed
#print axioms Feedback.pocket_compact
#print axioms Feedback.cost_jensen
#print axioms Feedback.cone_norm
#print axioms Feedback.cone_charge
#print axioms Feedback.to_cones
#print axioms Feedback.to_keyed
#print axioms Feedback.tip_price_used
#print axioms Feedback.cone_to_cost
#print axioms Feedback.scaled_hit
#print axioms Feedback.norm_unit_scale
#print axioms Feedback.radial_hit
#print axioms Feedback.cone_tables_sound
#print axioms Feedback.cones_suffice
#print axioms Feedback.vector_cones

import TwoTraining
import TwoRationalCommands

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section ArmChart

variable {J : Type} [Fintype J]

def armVec (b : PanelCmd J) := liftPlane b.c b.v

def chartArm (x : Plane J) : PanelCmd J where
  c := (1-‖x‖^2)/(1+‖x‖^2)
  v := (2/(1+‖x‖^2)) • x
  unit := by
    rw [←lift_sq]
    change ‖(sphereChart x).v‖^2=1
    rw [(sphereChart x).norm]
    norm_num

def chartInput (b : PanelCmd J) := (1+b.c)⁻¹ • b.v

theorem arm_unit (b : PanelCmd J) : ‖armVec b‖=1 := by
  rw [←sq_eq_sq₀ (norm_nonneg _) zero_le_one,armVec,lift_sq,b.unit]
  norm_num

theorem input_size {b : PanelCmd J} (hb : 0≤b.c) : ‖chartInput b‖≤1 := by
  have hp : 0<1+b.c := by positivity
  rw [chartInput,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hp]
  linarith only [(cmd_bounds b).2,hb]

theorem chart_restore {b : PanelCmd J} (hb : 0≤b.c) :
    armVec b=(sphereChart (chartInput b)).v := by
  have hp : 0<1+b.c := by positivity
  have hh : ‖chartInput b‖^2=(1-b.c)/(1+b.c) := by
    rw [chartInput,norm_smul,Real.norm_eq_abs,mul_pow (|_|),sq_abs,inv_pow,
      inv_mul_eq_div,div_eq_div_iff (by positivity) hp.ne']
    linarith only [b.unit,congrArg (fun y => y*b.c) b.unit]
  have he : 1+‖chartInput b‖^2=2/(1+b.c) := by
    rw [hh]
    field_simp
    ring
  change liftPlane _ _=liftPlane _ _
  congr 1
  · rw [he,hh]
    field_simp
    ring
  rw [he,show 2/(2/(1+b.c))=1+b.c by field_simp,chartInput,smul_smul,
    mul_inv_cancel₀ hp.ne',one_smul]

def precision (J : Type) [Fintype J] (k : ℕ) := k+(Nat.log 2 (Fintype.card J)+1)

def roundPlane (k : ℕ) (u : Plane J) : Plane J :=
  WithLp.toLp 2 fun i => (rationalAt (precision J k) (u i):ℝ)

def roundPanel (k : ℕ) (b : PanelCmd J) := chartArm (roundPlane k (chartInput b))

theorem round_plane (k : ℕ) (u : Plane J) :
    ‖u-roundPlane k u‖≤pix k := by
  let n := Nat.log 2 (Fintype.card J)+1
  have hc : (Fintype.card J:ℝ)≤(2:ℝ)^n := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) (Fintype.card J)).le
  have he (i : J) : ((u-roundPlane k u) i)^2≤pix (k+n)^2 := by
    have ht := (sq_le_sq₀ (abs_nonneg _) (pix_pos _).le).mpr (rounded_real (k+n) (u i))
    rw [sq_abs] at ht
    exact ht
  rw [←sq_le_sq₀ (norm_nonneg _) (pix_pos _).le,EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hg : (2:ℝ)^n≤((2:ℝ)^n)^2 := by
    have hp : 1≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
    exact le_self_pow₀ hp (by norm_num)
  refine (mul_le_mul_of_nonneg_right (hc.trans hg) (sq_nonneg _)).trans_eq ?_
  rw [←mul_pow,add_comm k n,pix_shift]

theorem arm_round (k : ℕ) {b : PanelCmd J} (hb : 0≤b.c) :
    ‖armVec b-armVec (roundPanel k b)‖≤2*pix k := by
  rw [chart_restore hb]
  change ‖_- (sphereChart (roundPlane k (chartInput b))).v‖≤_
  have hp := pix_pos k
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity)]
  refine (chart_upper _ _).trans ?_
  linarith only [(sq_le_sq₀ (norm_nonneg _) hp.le).mpr (round_plane k (chartInput b))]

end ArmChart

section PanelCode

def codeInt (k : ℕ) (a : ℝ) := ⌊(2:ℝ)^k*a⌋

def codeReal (k : ℕ) (i : ℤ) := (i:ℝ)/(2:ℝ)^k

theorem code_value (k : ℕ) (a : ℝ) : codeReal k (codeInt k a)=(rationalAt k a:ℝ) := by
  unfold codeReal codeInt rationalAt
  push_cast
  rfl

theorem code_bounded (k : ℕ) {m : ℕ} {x : ℝ} (hm : |x|≤m) :
    |codeInt k x|≤(2:ℤ)^k*m := by
  rw [abs_le] at hm ⊢
  constructor
  · rw [codeInt,Int.le_floor]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hm.1 (by positivity : 0≤(2:ℝ)^k)]
  have he := (Int.floor_le ((2:ℝ)^k*x)).trans
    (mul_le_mul_of_nonneg_left hm.2 (by positivity : 0≤(2:ℝ)^k))
  unfold codeInt
  exact_mod_cast he

theorem output_cap (k : ℕ) {x : ℝ} (h : |x|≤5) :
    |(rationalAt k x:ℝ)|≤5 := by
  rw [←code_value,codeReal,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^k),
    div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast code_bounded k (m:=5) (by exact_mod_cast h : |x|≤(5:ℕ))

variable {J : Type} [Fintype J]

def panelBits (k : ℕ) (b : PanelCmd J) (j : J) :=
  codeInt (precision J k) (chartInput b j)

def bitsPanel (k : ℕ) (f : J → ℤ) : PanelCmd J :=
  chartArm (WithLp.toLp 2 fun i => codeReal (precision J k) (f i))

theorem panel_reconstruct (k : ℕ) (b : PanelCmd J) :
    bitsPanel k (panelBits k b)=roundPanel k b := by
  unfold bitsPanel roundPanel panelBits roundPlane
  simp only [code_value]

theorem panel_bounds (k : ℕ) {b : PanelCmd J} (hb : 0≤b.c) (i : J) :
    |panelBits k b i|≤(2:ℤ)^(precision J k) := by
  simpa only [panelBits,Nat.cast_one,mul_one] using code_bounded (precision J k) (m:=1)
    ((plane_bound _ i).trans ((input_size hb).trans_eq (Nat.cast_one.symm)))

end PanelCode

section PanelSignal

variable {J : Type} [Fintype J]

def aimed (t : Facing J) (d : ℝ) := liftPlane 4 ((3*d) • t.v)

theorem aimed_norm (t : Facing J) {d : ℝ} (hd : |d|≤1) : ‖aimed t d‖≤5 := by
  rw [←sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤5),
    aimed,lift_sq,norm_smul,Real.norm_eq_abs,t.norm,mul_one,sq_abs]
  linarith only [sq_le_sq.mpr (hd.trans (le_abs_self 1))]

theorem aimed_response (t : Facing J) (d : ℝ) (b : PanelCmd J) :
    response t d b none=⟪aimed t d,armVec b⟫_ℝ := by
  rw [response_zero,aimed,armVec,lift_inner,real_inner_smul_left]

theorem signal_cap (t : Facing J) {d : ℝ} (hd : |d|≤1) (b : PanelCmd J) :
    |response t d b none|≤5 := by
  rw [aimed_response]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (arm_unit b).le (norm_nonneg _)).trans
      ((mul_one _).trans_le (aimed_norm t hd)))

theorem signal_dist (k : ℕ) (t : Facing J) {d : ℝ} (hd : |d|≤1) {b : PanelCmd J}
    (hb : 0≤b.c) :
    |response t d b none-response t d (roundPanel k b) none|≤10*pix k := by
  rw [aimed_response,aimed_response,←inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (aimed_norm t hd) (arm_round k hb) (norm_nonneg _) (by norm_num)).trans_eq
      (by ring))

theorem round_scalar_charge (k : ℕ) (y : Bool) {p a b : ℝ}
    (hp : |p|≤5) (ha : |a|≤5) (he : |a-b|≤10*pix k) :
    (rationalAt k p:ℝ)^2-2*sg y*((rationalAt k p:ℝ)*b)≤
      p^2-2*sg y*(p*a)+120*pix k := by
  let q : ℝ := rationalAt k p
  have hq : |q|≤5 := output_cap k hp
  have hh : |q+p-2*sg y*a|≤20 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,sg_abs,mul_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le q p,hq,hp,ha]
  have h₁ : (q-p)*(q+p-2*sg y*a)≤pix k*20 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_sub_comm q p]
    exact mul_le_mul (rounded_real k p) hh (abs_nonneg _) (pix_pos _).le
  have h₂ : 2*sg y*q*(a-b)≤10*(10*pix k) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,sg_abs,mul_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (by linarith only [hq]) he (abs_nonneg _) (by norm_num)
  change q^2-2*sg y*(q*b)≤_
  linarith only [h₁,h₂]

end PanelSignal

section CompactTables

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def answerU : Option Bool → ℝ
  | none => 0
  | some r => 8*sg r

def cleanReply (p : VectorReply J) :=
  (∃ r,p.u=answerU r) ∧ p.w=ray J (p.w none) ∧ |p.w none|≤5

def cleanTables (D : VectorTables J M K L) :=
  (∀ m,D.first m=axis) ∧ (∀ j,0≤(D.second j).c) ∧ ∀ l,cleanReply (D.decode l)

def compactReply (k : ℕ) (p : VectorReply J) : VectorReply J :=
  ⟨p.u,ray J (rationalAt k (p.w none))⟩

def compactTables (k : ℕ) (D : VectorTables J M K L) : VectorTables J M K L :=
  {D with
    second := fun j => roundPanel k (D.second j)
    decode := fun l => compactReply k (D.decode l)}

theorem plain_socket (r y : Bool) {p : ℝ} (hp : 0≤p) (he : p≤5) :
    cleanReply (socketReply J r y p) := by
  refine ⟨⟨some r,rfl⟩,rfl,?_⟩
  change |sg y*p|≤5
  rwa [abs_mul,sg_abs,one_mul,abs_of_nonneg hp]

theorem clean_cone {D : Wiring M K L} {X : Yard J K L} (h : X∈pocket J D) :
    cleanTables (coneTables h.1) :=
  ⟨fun _ => rfl,fun _ => sqrt_nonneg _,fun l => plain_socket _ _ (h.1.2 l) (h.2 l)⟩

theorem clean_short {j : M → K} {X : Yard J K Unit} (h : X∈pocket J (oneWire j))
    (a : K) (k : Option Bool ↪ L) : cleanTables (shortTables h.1 a k) := by
  refine ⟨fun _ => rfl,fun _ => sqrt_nonneg _,fun l => ?_⟩
  change cleanReply (shortBook J _ (Function.invFun k l))
  cases Function.invFun k l
  · exact plain_socket _ _ le_rfl (by norm_num)
  exact plain_socket _ _ (h.1.2 _) (h.2 _)

theorem snapped_miss (k : ℕ) (t : Facing J) {d : ℝ} (hd : |d|≤1) {b : PanelCmd J}
    (hb : 0≤b.c) (y : Bool) {p : VectorReply J} (hp : cleanReply p) :
    bladeMiss t d (roundPanel k b) y (compactReply k p)-‖response t d (roundPanel k b)‖^2≤
      bladeMiss t d b y p-‖response t d b‖^2+120*pix k := by
  have he : ‖p.w‖^2=(p.w none)^2 :=
    (congrArg (fun w => ‖w‖^2) hp.2.1).trans (ray_sq _ _)
  have hh : ⟪p.w,response t d b⟫_ℝ=p.w none*response t d b none :=
    (congrArg (fun w => ⟪w,response t d b⟫_ℝ) hp.2.1).trans (ray_inner _ _)
  rw [blade_miss_expanded,blade_miss_expanded,he,hh]
  simp only [compactReply,ray_sq,ray_inner]
  linarith only [round_scalar_charge k y hp.2.2 (signal_cap t hd b) (signal_dist k t hd hb)]

theorem snapped_lane (k : ℕ) (t : Facing J) {d : ℝ} (hd : |d|≤1) {b : PanelCmd J}
    (hb : 0≤b.c) {f : Bool → VectorReply J} (hf : ∀ y,cleanReply (f y)) :
    bladeLane t d (roundPanel k b) (fun y => compactReply k (f y))≤
      bladeLane t d b f+120*pix k := by
  rw [bladeLane,bladeLane,fair,fair]
  linarith only [snapped_miss k t hd hb true (hf true),snapped_miss k t hd hb false (hf false)]

theorem snapped_fog (k : ℕ) (F : Fog J H) {D : VectorTables J M K L}
    (hd : cleanTables D) (m : M) :
    fogCost F (vectorRow (compactTables k D) m)≤fogCost F (vectorRow D m)+120*pix k := by
  have hl (i : H) (z : Bool) :
      bladeSlice (F.pole i) (vectorRow (compactTables k D) m) z≤
        bladeSlice (F.pole i) (vectorRow D m) z+120*pix k :=
    snapped_lane k (F.pole i) (field_bound (D.first m) z) (hd.2.1 (D.hand m z))
      (f:=vectorPair D (D.hand m z)) (fun _ => hd.2.2 _)
  have hh (i : H) :
      bladeCost (F.pole i) (vectorRow (compactTables k D) m)≤
        bladeCost (F.pole i) (vectorRow D m)+120*pix k := by
    rw [blade_decomposition,blade_decomposition,fair,fair]
    linarith only [hl i false,hl i true]
  have he := fog_mono F hh
  rw [fog_add,fog_const] at he
  rw [fog_cost_formula,fog_cost_formula]
  linarith only [he]

end CompactTables

section PanelDigits

structure PanelDigits (J M K L : Type) where
  hand : M → Bool → K
  direction : K → J → ℤ
  save : K → Bool → L
  firstAnswer : L → Option Bool
  secondAnswer : L → ℤ

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def finitePanel (k : ℕ) (P : PanelDigits J M K L) :=
  (∀ j i,|P.direction j i|≤(2:ℤ)^(precision J k)) ∧
    ∀ l,|P.secondAnswer l|≤(2:ℤ)^k*5

def readPanel (k : ℕ) (P : PanelDigits J M K L) : VectorTables J M K L where
  first _ := axis
  hand := P.hand
  second j := bitsPanel k (P.direction j)
  save := P.save
  decode l := ⟨answerU (P.firstAnswer l),ray J (codeReal k (P.secondAnswer l))⟩

theorem to_digits (k : ℕ) {D : VectorTables J M K L} (h : cleanTables D) :
    ∃ P : PanelDigits J M K L,finitePanel k P ∧ readPanel k P=compactTables k D := by
  choose r hr using fun l => (h.2.2 l).1
  let P : PanelDigits J M K L := ⟨D.hand,fun j => panelBits k (D.second j),D.save,
    r,fun l => codeInt k ((D.decode l).w none)⟩
  refine ⟨P,⟨fun j => panel_bounds _ (h.2.1 j),fun l => ?_⟩,?_⟩
  · have hq := (h.2.2 l).2.2
    change |codeInt k ((D.decode l).w none)|≤(2:ℤ)^k*5
    simpa using code_bounded k (m:=5) (x:=(D.decode l).w none) (by exact_mod_cast hq)
  have hf : D.first=fun _ => axis := funext h.1
  simp only [readPanel,P,compactTables,hf,panel_reconstruct,compactReply,hr,code_value]

theorem simple_range {D : VectorTables J M K L} (h : cleanTables D) (l : L) :
    ‖(D.decode l).w‖≤5 := by
  rw [(h.2.2 l).2.1,ray_norm]
  exact (h.2.2 l).2.2

theorem clean_change (F G : Fog J H) {D : VectorTables J M K L} (h : cleanTables D)
    (m : M) :
    fogCost F (vectorRow D m)≤fogCost G (vectorRow D m)+48*‖fogMean F-fogMean G‖ := by
  have he (z : Bool) :
      fogSlice F (vectorRow D m) z≤
        fogSlice G (vectorRow D m) z+48*‖fogMean F-fogMean G‖ :=
    lane_lipschitz _ _ (field_bound _ _) _ (f:=vectorPair D (D.hand m z))
      (fun _ => simple_range h _)
  rw [fog_decomposition,fog_decomposition,fair,fair]
  linarith only [he true,he false]

end PanelDigits

section Issue

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype M] {online : Bool} {W : List I → Fog J H} {n : ℕ} {E δ : ℝ}

def codedAt (online : Bool) (W : List I → Fog J H) (M K L : Type)
    (k : ℕ) (E : ℝ) :=
  ∃ (g : List I → M) (P : PanelDigits J M K L),writes online g ∧ finitePanel k P ∧
    ∀ w,fogCost (W w) (vectorRow (readPanel k P) (g w))≤E

omit [Fintype M] in
theorem code_suffices {k : ℕ} (h : codedAt online W M K L k E) :
    fogFits online W M K L E := by
  obtain ⟨g,P,hg,_,he⟩ := h
  exact ⟨g,readPanel k P,hg,he⟩

theorem issue_cut (k : ℕ) (hd : 0≤δ) (hw : fades W n δ)
    {f : CutWord I (horizon online M n) → M} {D : VectorTables J M K L}
    (hf : consistentCut online f) (hc : cleanTables D)
    (hg : ∀ u,fogCost (W u.val) (vectorRow D (f u))≤E) :
    codedAt online W M K L k (E+48*δ+120*pix k) := by
  obtain ⟨g,hg',he⟩ := cut_extend hf
  obtain ⟨p,hp,hs⟩ := writer_project hg' n
  obtain ⟨P,ht,hq⟩ := to_digits k hc
  refine ⟨_,P,hs,ht,fun w => ?_⟩
  rw [hq]
  refine (snapped_fog k (W w) hc _).trans (add_le_add ?_ le_rfl)
  refine (clean_change (W w) (W (p w)) hc (g (p w))).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (recent_cost hp hd hw w) (by norm_num)))
  let v : CutWord I (horizon online M n) := ⟨p w,(hp w).1⟩
  have ha : g (p w)=f v := he v
  rw [ha]
  exact hg v

end Issue

end Feedback

#print axioms Feedback.arm_unit
#print axioms Feedback.input_size
#print axioms Feedback.chart_restore
#print axioms Feedback.round_plane
#print axioms Feedback.arm_round
#print axioms Feedback.code_value
#print axioms Feedback.code_bounded
#print axioms Feedback.output_cap
#print axioms Feedback.panel_reconstruct
#print axioms Feedback.panel_bounds
#print axioms Feedback.aimed_norm
#print axioms Feedback.aimed_response
#print axioms Feedback.signal_cap
#print axioms Feedback.signal_dist
#print axioms Feedback.round_scalar_charge
#print axioms Feedback.plain_socket
#print axioms Feedback.clean_cone
#print axioms Feedback.clean_short
#print axioms Feedback.snapped_miss
#print axioms Feedback.snapped_lane
#print axioms Feedback.snapped_fog
#print axioms Feedback.to_digits
#print axioms Feedback.simple_range
#print axioms Feedback.clean_change
#print axioms Feedback.code_suffices
#print axioms Feedback.issue_cut

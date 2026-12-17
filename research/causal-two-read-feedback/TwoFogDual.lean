import TwoMixtures

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section FogWeights

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {S : Type} [Fintype S] (D : Wiring M K L) (u : S → M) (F : S → Fog J H)
    (w : S → ℝ)

def disintegrate (q : S × H) := w q.1*(F q.1).law q.2
def actualPole (q : S × H) := (F q.1).pole q.2
def hiddenAllowance := ∑ i,w i*fogOffset (F i)

theorem joint_weights (hw : distribution w) : distribution (disintegrate F w) := by
  refine ⟨fun q => mul_nonneg (hw.1 q.1) ((F q.1).pmf.1 q.2),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [disintegrate,←Finset.mul_sum,show ∀ i,(∑ h,(F i).law h)=1 from
    fun i => (F i).pmf.2,mul_one,hw.2]

theorem joint_display (X : Yard J K L) :
    (∑ i,w i*fogCone D X (F i) (u i))=
      weightedRisk D (fun q : S × H => u q.1) (actualPole F) (disintegrate F w) X-
        hiddenAllowance F w := by
  rw [weightedRisk,Fintype.sum_prod_type]
  simp only [fogCone,fogAvg,mul_sub,Finset.sum_sub_distrib,hiddenAllowance,
    disintegrate,actualPole,mul_assoc,Finset.mul_sum]

variable [Fintype K] [Fintype L]

def fogValue :=
  dualValue D (fun q : S × H => u q.1) (actualPole F) (disintegrate F w)-
    hiddenAllowance F w

theorem fog_value_floor (hw : distribution w) {X : Yard J K L} (hx : cones D X) :
    fogValue D u F w≤∑ i,w i*fogCone D X (F i) (u i) := by
  rw [joint_display,fogValue]
  exact sub_le_sub (value_lower _ _ _ _ (joint_weights F w hw) hx) le_rfl

theorem fog_value_exact (hw : distribution w) :
    ∃ X∈pocket J D,(∑ i,w i*fogCone D X (F i) (u i))=fogValue D u F w := by
  let m := fun q : S × H => u q.1
  have hp := joint_weights F w hw
  refine ⟨_,priced_pocket D m (actualPole F) _ hp,?_⟩
  rw [joint_display,least_yard_value _ _ _ _ hp,fogValue]

end FogWeights

section FogPrices

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {A : Type} [Fintype K] [Fintype L]

def fogPrices (D : Wiring M K L) (u : A → M) (F : A → Fog J H) (E : ℝ) :=
  ∀ s : Finset A,∀ w : (↥s) → ℝ,distribution w →
    fogValue D (fun i => u i.val) (fun i => F i.val) w≤E

theorem fog_cone_prices {D : Wiring M K L} {u : A → M} {F : A → Fog J H}
    {X : Yard J K L} {E : ℝ} (hx : cones D X)
    (h : ∀ i,fogCone D X (F i) (u i)≤E) : fogPrices D u F E := by
  intro s w hw
  refine (fog_value_floor D _ _ w hw hx).trans ?_
  have he : (∑ i,w i*E)=E := by rw [←Finset.sum_mul,hw.2,one_mul]
  exact (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i.val) (hw.1 i)).trans_eq he

theorem fog_from_prices {D : Wiring M K L} {u : A → M} {F : A → Fog J H}
    {E : ℝ} (h : fogPrices D u F E) :
    ∃ X∈pocket J D,∀ i,fogCone D X (F i) (u i)≤E := by
  refine all_price_tests (fun X i => fogCone D X (F i) (u i)) E
    (pocket_compact J D) (pocket_point J D) (pocket_convex J D)
    (fun i => fog_cone_continuous _ _ _)
    (fun X _ Y _ _ _ ha hb he i => fog_cone_jensen _ _ _ X Y ha hb he) ?_
  intro s w hw
  obtain ⟨X,hx,he⟩ := fog_value_exact D (fun i : ↥s => u i.val)
    (fun i => F i.val) w hw
  exact ⟨X,hx,he.trans_le (h s w hw)⟩

theorem fog_prices_iff (online : Bool) (W : List I → Fog J H)
    (M K L : Type) [Fintype K] [Fintype L] {E : ℝ} (hE : E≤1/4) :
    fogFits online W M K L E ↔
      ∃ (f : List I → M) (D : Wiring M K L),writes online f ∧
        (∀ w,keyed D (f w)) ∧ fogPrices D f W E := by
  constructor
  · intro h
    obtain ⟨f,B,hf,hb⟩ := (fog_budgets _ _ _ _ _ hE).mp h
    refine ⟨f,toWiring B,hf,fun w => to_keyed (hb w).1,fog_cone_prices (to_cones B) ?_⟩
    intro w
    rw [fog_cone_debit (hb w).1]
    exact (hb w).2
  rintro ⟨f,D,hf,hd,hp⟩
  obtain ⟨X,hx,hc⟩ := fog_from_prices hp
  exact ⟨f,coneTables hx.1,hf,fun w => (fog_slack hx.1 _ (hd w)).trans (hc w)⟩

end FogPrices

section FogSparse

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {S : Type} [Fintype S] (D : Wiring M K L) (u : S → M) (F : S → Fog J H)
    (w : S → ℝ)

def pairMap (F : S → Fog J H) : (S → ℝ) →ₗ[ℝ] (S × H → ℝ) where
  toFun := disintegrate F
  map_add' v w := by funext i;simp only [disintegrate,Pi.add_apply,add_mul]
  map_smul' a v := by
    funext i
    simp only [disintegrate,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]

def fogMatrix : (S → ℝ) →ₗ[ℝ] (K × Option J → ℝ) :=
  (gateMap D (fun q : S × H => u q.1) (actualPole F)).comp (pairMap F)

def fogGuard : (S → ℝ) →ₗ[ℝ] (Option (K × Option J) → ℝ) where
  toFun v := fun
    | none => hiddenAllowance F v
    | some i => fogMatrix D u F v i
  map_add' v w := by
    funext i
    cases i <;> simp only [hiddenAllowance,Pi.add_apply,add_mul,Finset.sum_add_distrib,map_add]
  map_smul' a v := by
    funext i
    cases i <;> simp only [hiddenAllowance,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_assoc,←Finset.mul_sum,map_smul]

theorem joint_unit :
    (∑ q,disintegrate F w q)=∑ i,w i := by
  rw [Fintype.sum_prod_type]
  simp only [disintegrate,←Finset.mul_sum,show ∀ i,(∑ h,(F i).law h)=1 from
    fun i => (F i).pmf.2,mul_one]

theorem fog_sparse [Fintype K] [Fintype L] (hw : distribution w) :
    ∃ v : S → ℝ,distribution v ∧ liveCount v≤Fintype.card K*(Fintype.card J+1)+1 ∧
      fogValue D u F v=fogValue D u F w := by
  obtain ⟨v,hv,he,hl⟩ := live_reduce (fogGuard D u F) hw.1
  have hm : hiddenAllowance F v=hiddenAllowance F w := congrFun he none
  have hh : fogMatrix D u F v=fogMatrix D u F w := funext fun i => congrFun he (some i)
  obtain ⟨ha,hb⟩ := gate_equiv D (fun q : S × H => u q.1) (actualPole F)
    (v:=disintegrate F v) (w:=disintegrate F w) hh
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_option] at hl
  refine ⟨v,⟨hv,?_⟩,hl,?_⟩
  · have hg := congrArg (fun q : K → ℝ => ∑ j,q j) hb
    simp only [gateWeight,share_total,joint_unit] at hg
    exact hg.trans hw.2
  simp only [fogValue,dualValue,nameWeight,nameSignal,ha,hb,hm]

theorem thin_fog_iff {A : Type} [Fintype K] [Fintype L] (v : A → M) (G : A → Fog J H) (E : ℝ) :
    fogPrices D v G E ↔ ∀ s : Finset A,∀ p : (↥s) → ℝ,
      distribution p → liveCount p≤Fintype.card K*(Fintype.card J+1)+1 →
      fogValue D (fun i => v i.val) (fun i => G i.val) p≤E := by
  refine ⟨fun h s p hp _ => h s p hp,?_⟩
  intro h s p hp
  obtain ⟨q,hq,hl,he⟩ := fog_sparse D (fun i : ↥s => v i.val) (fun i => G i.val) p hp
  exact he.symm.trans_le (h s q hq hl)

end FogSparse

section FogScore

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]

def fogResponse (F : Fog J H) (d : ℝ) (b : PanelCmd J) :=
  ray J (4*b.c)+(3*d) • fan (fogMean F) b.v

theorem mean_response (F : Fog J H) (w : Blade J) (d : ℝ) (b : PanelCmd J) :
    fogAvg F (fun i => ⟪w,response (F.pole i) d b⟫_ℝ)=⟪w,fogResponse F d b⟫_ℝ := by
  simp only [response,fogResponse,inner_add_right,real_inner_smul_right,
    ←adj_eval,fog_add,fog_const,fog_scale,fog_dual]

theorem mean_response_sq (F : Fog J H) (d : ℝ) (b : PanelCmd J) :
    ‖fogResponse F d b‖^2=
      16*b.c^2+9*d^2*‖fogMean F‖^2*‖b.v‖^2+24*d*b.c*⟪fogMean F,b.v⟫_ℝ := by
  rw [fogResponse,norm_add_sq_real,ray_sq,real_inner_smul_right,ray_inner,
    norm_smul,Real.norm_eq_abs,mul_pow (|3*d|),sq_abs,fan_sq]
  change _+2*(3*d*(4*b.c*⟪fogMean F,b.v⟫_ℝ))+_=_
  ring

def fogAnswer (F : Fog J H) (a : Direction) (b : PanelCmd J)
    (z y : Bool) : VectorReply J := ⟨8*(sg z*a.x),sg y • fogResponse F (sg z*a.x) b⟩

def fogScore (F : Fog J H) (a : Direction) (b : PanelCmd J) (q : Bool) :=
  if q then channels J^2-(16*b.c^2+9*a.x^2*‖fogMean F‖^2*‖b.v‖^2)/4096
  else 1-64*a.x^2/4096

def fogReceipt (F : Fog J H) (a : Direction) (b : PanelCmd J)
    (z y : Bool) (p : VectorReply J) (q : Bool) :=
  fogAvg F (fun i => bladeCharge (F.pole i) a b z y p q)

theorem receipt_U (F : Fog J H) (a : Direction) (b : PanelCmd J)
    (z y : Bool) (p : VectorReply J) :
    fogReceipt F a b z y p false=
      ((1-64*a.x^2/4096)+(p.u-8*(sg z*a.x))^2/4096)/4 := by
  simp only [fogReceipt,best_U_charge,fog_const]

theorem receipt_W (F : Fog J H) (a : Direction) (b : PanelCmd J)
    (z y : Bool) (p : VectorReply J) :
    fogReceipt F a b z y p true=
      ((channels J^2-‖fogResponse F (sg z*a.x) b‖^2/4096)+
      ‖p.w-sg y • fogResponse F (sg z*a.x) b‖^2/4096)/4 := by
  have he (f : H → ℝ) (c : ℝ) :
      fogAvg F (fun i => f i/c)=fogAvg F f/c := by
    simp only [fogAvg,←mul_div_assoc,←Finset.sum_div]
  simp only [fogReceipt,charge_W,he,fog_add,fog_sub,fog_const,fog_scale,mean_response]
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,sg_abs,one_mul]
  ring

theorem fog_receipts (F : Fog J H) (a : Direction) (b : PanelCmd J)
    (f : Bool → Bool → VectorReply J) (q : Bool) :
    fogAvg F (fun i => bladeRiskQ (F.pole i) (fixedVector a b f) q)=
      ∑ z,∑ y,fogReceipt F a b z y (f z y) q := by
  simp only [bladeRiskQ,fixedVector,fogReceipt,Fintype.sum_bool,fog_add]

end FogScore

section FogFollow

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]

theorem fog_score_exact (F : Fog J H) (a : Direction) (b : PanelCmd J) (q : Bool) :
    fogAvg F (fun i => bladeRiskQ (F.pole i) (fixedVector a b (fogAnswer F a b)) q)=
      fogScore F a b q := by
  rw [fog_receipts]
  cases q
  · simp only [Fintype.sum_bool,fogAnswer,receipt_U,sub_self]
    simp [fogScore]
    ring
  simp only [Fintype.sum_bool,fogAnswer,receipt_W,sub_self,norm_zero,mean_response_sq]
  norm_num [sg,fogScore]
  ring

theorem fog_score_min (F : Fog J H) (a : Direction) (b : PanelCmd J) (q : Bool)
    (f : Bool → Bool → VectorReply J) :
    fogScore F a b q≤fogAvg F (fun i => bladeRiskQ (F.pole i) (fixedVector a b f) q) := by
  rw [←fog_score_exact,fog_receipts,fog_receipts]
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ => ?_
  cases q
  · simp only [receipt_U,fogAnswer,sub_self]
    linarith only [sq_nonneg ((f z y).u-8*(sg z*a.x))]
  simp only [receipt_W,fogAnswer,sub_self,norm_zero]
  linarith only [sq_nonneg ‖(f z y).w-sg y • fogResponse F (sg z*a.x) b‖]

theorem fixed_norm_iff (F G : Fog J H) (t : Facing J) :
    (∀ a b q,fogScore F a b q=fogScore G a b q) ↔ ‖fogMean F‖=‖fogMean G‖ := by
  constructor
  · intro h
    let b : PanelCmd J := ⟨0,t.v,by rw [t.norm];norm_num⟩
    have he := h axis b true
    simp only [fogScore,axis,b,t.norm,↓reduceIte] at he
    rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith only [he]
  intro h a b q
  rw [fogScore,fogScore,h]

theorem mean_coord_meter (F : Fog J H) (j : J) :
    fogAvg F (fun i => jointMeter axis (basisCmd j) none (F.pole i))=3*fogMean F j := by
  simp only [joint_coord,fog_scale]
  simp only [fogAvg,fogMean,WithLp.ofLp_sum,Finset.sum_apply,
    PiLp.smul_apply,smul_eq_mul]

end FogFollow

end Feedback

#print axioms Feedback.joint_weights
#print axioms Feedback.joint_display
#print axioms Feedback.fog_value_floor
#print axioms Feedback.fog_value_exact
#print axioms Feedback.fog_cone_prices
#print axioms Feedback.fog_from_prices
#print axioms Feedback.fog_prices_iff
#print axioms Feedback.joint_unit
#print axioms Feedback.fog_sparse
#print axioms Feedback.thin_fog_iff
#print axioms Feedback.mean_response
#print axioms Feedback.mean_response_sq
#print axioms Feedback.receipt_U
#print axioms Feedback.receipt_W
#print axioms Feedback.fog_receipts
#print axioms Feedback.fog_score_exact
#print axioms Feedback.fog_score_min
#print axioms Feedback.fixed_norm_iff
#print axioms Feedback.mean_coord_meter

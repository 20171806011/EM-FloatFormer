import TwoVectorDual

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section VectorShare

variable {A B H : Type}

open Classical in
def share (f : Bool → B) (b : B) : ℝ := fair fun r => if f r=b then 1 else 0

theorem share_nonneg (f : Bool → B) (b : B) : 0≤share f b := by
  unfold share
  apply le_fair
  intro r
  split <;> norm_num

theorem share_average [Fintype B] (f : Bool → B) (g : B → ℝ) :
    (∑ b,share f b*g b)=fair (fun r => g (f r)) := by
  classical
  have he (r : Bool) : (∑ b,(if f r=b then (1:ℝ) else 0)*g b)=g (f r) := by
    simp only [ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
  simp only [share,fair,div_mul_eq_mul_div,add_mul,←Finset.sum_div,
    Finset.sum_add_distrib,he]

def shareMass [Fintype A] (f : A → Bool → B) (w : A → ℝ) (b : B) :=
  ∑ i,w i*share (f i) b

theorem share_mass_pos [Fintype A] (f : A → Bool → B) {w : A → ℝ} (hw : ∀ i,0≤w i)
    (b : B) : 0≤shareMass f w b :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (share_nonneg _ _)

theorem share_mass_cap [Fintype A] (f : A → Bool → B) {w v : A → ℝ}
    (h : ∀ i,v i≤5*w i) (b : B) :
    shareMass f v b≤5*shareMass f w b := by
  rw [shareMass,shareMass,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_right (h i) (share_nonneg _ _)).trans_eq (mul_assoc _ _ _)

theorem share_transfer [Fintype A] [Fintype B] (f : A → Bool → B)
    (w : A → ℝ) (g : B → ℝ) :
    (∑ b,shareMass f w b*g b)=∑ i,w i*fair (fun r => g (f i r)) := by
  simp only [shareMass,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,share_average]

theorem share_total [Fintype A] [Fintype B] (f : A → Bool → B) (w : A → ℝ) :
    (∑ b,shareMass f w b)=∑ i,w i := by
  simpa only [fair_const,mul_one] using share_transfer f w (fun _ => 1)

variable [Fintype A] [Fintype H]

def shareVec (f : A → Bool → B) (w : A → ℝ) (u : A → Plane H) (b : B) :=
  ∑ i,(w i*share (f i) b) • u i

theorem vector_transfer [Fintype B] (f : A → Bool → B) (w : A → ℝ) (u : A → Plane H)
    (v : B → Plane H) :
    (∑ b,⟪shareVec f w u b,v b⟫_ℝ)=∑ i,w i*fair (fun r => ⟪u i,v (f i r)⟫_ℝ) := by
  simp only [shareVec,sum_inner,real_inner_smul_left,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.mul_sum,share_average _ (fun b => ⟪u i,v b⟫_ℝ)]

theorem vector_cap (f : A → Bool → B) {w : A → ℝ} (hw : ∀ i,0≤w i)
    {u : A → Plane H} (hu : ∀ i,‖u i‖=5) (b : B) :
    ‖shareVec f w u b‖≤5*shareMass f w b := by
  rw [shareVec,shareMass,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw _) (share_nonneg _ _)),hu]
  exact le_of_eq (mul_comm _ _)

end VectorShare

section DualValue

variable {J : Type} [Fintype J]
variable {I M K L : Type}

variable {S : Type} [Fintype S]
variable (D : Wiring M K L) (u : S → M) (t : S → Facing J) (w : S → ℝ)

def gateWeight := shareMass (fun i => D.pick (u i)) w
def gateVector := shareVec (fun i => D.pick (u i)) w (fun i => targetPlane (t i))

def nameWeight [Fintype K] := shareMass D.last (gateWeight D u w)
def nameSignal [Fintype K] := shareMass D.last (fun j => ‖gateVector D u t w j‖)

theorem gate_capacity (hw : distribution w) (j : K) :
    ‖gateVector D u t w j‖≤5*gateWeight D u w j :=
  vector_cap (fun i => D.pick (u i)) hw.1 (u:=fun i => targetPlane (t i))
    (fun i => target_plane_norm (t i)) j

theorem name_bounds [Fintype K] (hw : distribution w) (l : L) :
    0≤nameWeight D u w l ∧ 0≤nameSignal D u t w l ∧
      nameSignal D u t w l≤5*nameWeight D u w l :=
  ⟨share_mass_pos D.last (share_mass_pos _ hw.1) _,share_mass_pos D.last (fun _ => norm_nonneg _) _,
    share_mass_cap D.last (gate_capacity D u t w hw) l⟩

def weightedRisk (X : Yard J K L) :=
  ∑ i,w i*coneCost D X (t i) (u i)

variable [Fintype K] [Fintype L]

def dualValue :=
  25-∑ l,(nameSignal D u t w l)^2/nameWeight D u w l

theorem weight_total (hw : distribution w) : (∑ l,nameWeight D u w l)=1 := by
  rw [nameWeight,share_total,gateWeight,share_total,hw.2]

theorem weighted_price (hw : distribution w) (X : Yard J K L) :
    weightedRisk D u t w X=25+(∑ l,nameWeight D u w l*X.2 l^2)-
      2*∑ j,⟪gateVector D u t w j,X.1 j⟫_ℝ := by
  rw [nameWeight,gateWeight,gateVector,share_transfer _ _ (fun l => X.2 l^2),
    share_transfer _ _ (fun j => fair (fun y => X.2 (D.last j y)^2)),vector_transfer]
  have hz : (25:ℝ)=∑ i,w i*25 := by rw [←Finset.sum_mul,hw.2,one_mul]
  rw [hz,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,weightedRisk]
  apply Finset.sum_congr rfl
  intro i _
  unfold coneCost variableCharge capAvg fair
  ring

theorem pooled_linear (p : L → ℝ) :
    (∑ l,nameSignal D u t w l*p l)=
    ∑ j,‖gateVector D u t w j‖*capAvg D p j :=
  share_transfer D.last _ _

end DualValue

section TradeRule

theorem origin_ratio {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : b≤5*a) :
    0≤b/a ∧ b/a≤5 ∧ a*(b/a)=b := by
  rcases ha.eq_or_lt with he|he
  · rw [←he,show b=0 by linarith only [he,hb,hc]]
    norm_num
  exact ⟨div_nonneg hb ha,(div_le_iff₀ he).mpr hc,mul_div_cancel₀ _ he.ne'⟩

theorem origin_square {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : b≤5*a) (p : ℝ) :
    a*p^2-2*b*p+b^2/a=a*(p-b/a)^2 := by
  have he := (origin_ratio ha hb hc).2.2
  rw [sq b,mul_div_assoc]
  linarith only [congrArg (fun u => u*p) he,congrArg (fun u => u*(b/a)) he]

variable {J : Type} [Fintype J]
variable {I M K L : Type}

variable {S : Type} [Fintype S]
variable (D : Wiring M K L) (u : S → M) (t : S → Facing J) (w : S → ℝ)

variable [Fintype K] [Fintype L]

def priceNames (l : L) := nameSignal D u t w l/nameWeight D u w l

omit [Fintype L] in
theorem price_names_bound (hw : distribution w) (l : L) :
    0≤priceNames D u t w l ∧ priceNames D u t w l≤5 :=
  ⟨(origin_ratio (name_bounds D u t w hw l).1 (name_bounds D u t w hw l).2.1
    (name_bounds D u t w hw l).2.2).1,
   (origin_ratio (name_bounds D u t w hw l).1 (name_bounds D u t w hw l).2.1
    (name_bounds D u t w hw l).2.2).2.1⟩

def priceGap (X : Yard J K L) (j : K) :=
  ‖gateVector D u t w j‖*capAvg D X.2 j-⟪gateVector D u t w j,X.1 j⟫_ℝ

theorem cost_identity (hw : distribution w) (X : Yard J K L) :
    weightedRisk D u t w X=dualValue D u t w+
      (∑ l,nameWeight D u w l*(X.2 l-priceNames D u t w l)^2)+
      2*∑ j,priceGap D u t w X j := by
  have he (l : L) : nameWeight D u w l*(X.2 l-priceNames D u t w l)^2=
      nameWeight D u w l*X.2 l^2-2*(nameSignal D u t w l*X.2 l)+
        nameSignal D u t w l^2/nameWeight D u w l := by
    obtain ⟨ha,hb,hc⟩ := name_bounds D u t w hw l
    rw [←mul_assoc]
    exact (origin_square ha hb hc _).symm
  rw [weighted_price D u t w hw]
  simp only [dualValue,he,priceGap,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,pooled_linear]
  ring

omit [Fintype L] [Fintype K] in
theorem gap_nonneg {X : Yard J K L} (h : cones D X) (j : K) :
    0≤priceGap D u t w X j := by
  rw [priceGap,sub_nonneg]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h.1 j) (norm_nonneg _)))

theorem value_lower (hw : distribution w) {X : Yard J K L} (h : cones D X) :
    dualValue D u t w≤weightedRisk D u t w X := by
  rw [cost_identity D u t w hw]
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) ?_
  · exact Finset.sum_nonneg fun l _ => mul_nonneg (name_bounds D u t w hw l).1 (sq_nonneg _)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => gap_nonneg D u t w h j)

end TradeRule

section WeightedOpt

variable {J : Type} [Fintype J]
variable {I M K L : Type}

variable {S : Type} [Fintype S]
variable (D : Wiring M K L) (u : S → M) (t : S → Facing J) (w : S → ℝ)

theorem price_direction (x : Plane J) :
    ‖‖x‖⁻¹ • x‖≤1 ∧ ⟪x,‖x‖⁻¹ • x⟫_ℝ=‖x‖ := by
  refine ⟨(norm_unit_scale (x:=x) le_rfl).1,?_⟩
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  rcases (norm_nonneg x).eq_or_lt with he|he
  · rw [←he];norm_num
  field_simp

variable [Fintype K]

def gateChoice (j : K) :=
  capAvg D (priceNames D u t w) j •
    (‖gateVector D u t w j‖⁻¹ • gateVector D u t w j)

def leastYard : Yard J K L := (gateChoice D u t w,priceNames D u t w)

theorem priced_pocket (hw : distribution w) : leastYard D u t w∈pocket J D := by
  refine ⟨⟨fun j => ?_,fun l => (price_names_bound D u t w hw l).1⟩,
    fun l => (price_names_bound D u t w hw l).2⟩
  have hp : 0≤capAvg D (priceNames D u t w) j :=
    le_fair fun _ => (price_names_bound D u t w hw _).1
  change ‖gateChoice D u t w j‖≤capAvg D (priceNames D u t w) j
  rw [gateChoice,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (price_direction _).1

theorem zero_price_gap (j : K) :
    priceGap D u t w (leastYard D u t w) j=0 := by
  simp only [priceGap,leastYard,gateChoice]
  rw [real_inner_smul_right,(price_direction _).2,mul_comm,sub_self]

theorem least_yard_value [Fintype L] (hw : distribution w) :
    weightedRisk D u t w (leastYard D u t w)=dualValue D u t w := by
  rw [cost_identity D u t w hw]
  simp only [zero_price_gap]
  simp [leastYard]

end WeightedOpt

section ConeDual

variable {J : Type} [Fintype J]
variable {I M K L : Type}

variable {A : Type} [Fintype K] [Fintype L]

def priceCompatible (D : Wiring M K L) (u : A → M) (t : A → Facing J) (E : ℝ) :=
  ∀ s : Finset A,∀ w : (↥s) → ℝ,distribution w →
    dualValue D (fun i => u i.val) (fun i => t i.val) w≤E

theorem cone_required {D : Wiring M K L} {u : A → M} {t : A → Facing J}
    {X : Yard J K L} {E : ℝ} (hx : cones D X)
    (h : ∀ i,coneCost D X (t i) (u i)≤E) : priceCompatible D u t E := by
  intro s w hw
  refine (value_lower D _ _ w hw hx).trans ?_
  have he : (∑ i,w i*E)=E := by rw [←Finset.sum_mul,hw.2,one_mul]
  exact (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i.val) (hw.1 i)).trans_eq he

theorem from_prices {D : Wiring M K L} {u : A → M} {t : A → Facing J}
    {E : ℝ} (h : priceCompatible D u t E) :
    ∃ X∈pocket J D,∀ i,coneCost D X (t i) (u i)≤E := by
  refine all_price_tests (fun X i => coneCost D X (t i) (u i)) E
    (pocket_compact J D) (pocket_point J D) (pocket_convex J D)
    (fun i => cone_continuous _ _ _)
    (fun X _ Y _ _ _ ha hb he i => cost_jensen _ _ _ X Y ha hb he) ?_
  intro s w hw
  let p (i : ↥s) := u i.val
  let q (i : ↥s) := t i.val
  exact ⟨leastYard D p q w,priced_pocket D p q w hw,
    (least_yard_value D p q w hw).trans_le (h s w hw)⟩

theorem complete_prices (D : Wiring M K L) (u : A → M) (t : A → Facing J) (E : ℝ) :
    (∃ X : Yard J K L,cones D X ∧ ∀ i,coneCost D X (t i) (u i)≤E) ↔
      priceCompatible D u t E := by
  constructor
  · rintro ⟨_,hx,h⟩
    exact cone_required hx h
  intro h
  obtain ⟨X,hx,hc⟩ := from_prices h
  exact ⟨X,hx.1,hc⟩

def wirePrices (online : Bool) (W : List I → Facing J) (M K L : Type)
    [Fintype K] [Fintype L] (E : ℝ) :=
  ∃ (f : List I → M) (D : Wiring M K L),
    writes online f ∧ (∀ w,keyed D (f w)) ∧ priceCompatible D f W E

theorem price_suffices {online : Bool} {W : List I → Facing J} {E : ℝ}
    (h : wirePrices online W M K L E) : bladeFits online W M K L E := by
  obtain ⟨f,D,hf,hd,hp⟩ := h
  obtain ⟨X,hx,hc⟩ := from_prices hp
  exact cones_suffice ⟨f,D,X,hf,hd,hx.1,hc⟩

theorem vector_price_theorem (online : Bool) (W : List I → Facing J) (M K L : Type)
    [Fintype K] [Fintype L] {E : ℝ} (hE : E≤1/4) :
    bladeFits online W M K L E ↔ wirePrices online W M K L E := by
  refine ⟨?_,price_suffices⟩
  intro h
  obtain ⟨f,D,X,hf,hd,hx,hc⟩ := (vector_cones _ _ _ _ _ hE).mp h
  exact ⟨f,D,hf,hd,cone_required hx hc⟩

end ConeDual

section SparseMoves

variable {S T : Type} [Fintype S] [Fintype T]

def liveCount (w : S → ℝ) := Fintype.card {i : S // 0<w i}

def guardMap (U : (S → ℝ) →ₗ[ℝ] (T → ℝ)) (w : S → ℝ) :
    (S → ℝ) →ₗ[ℝ] ((T ⊕ {i : S // ¬0<w i}) → ℝ) where
  toFun v := Sum.elim (U v) (fun i => v i.val)
  map_add' a b := by
    funext i
    cases i <;> simp
  map_smul' c a := by
    funext i
    cases i <;> simp

theorem live_cut (U : (S → ℝ) →ₗ[ℝ] (T → ℝ)) (w : S → ℝ)
    (hw : Fintype.card T<liveCount w) :
    ∃ v : S → ℝ,U v=0 ∧ (∀ i,¬0<w i → v i=0) ∧ ∃ i,0<v i := by
  have hh : LinearMap.ker (guardMap U w)≠⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_sum,Fintype.card_subtype_compl]
    have ha := Fintype.card_le_of_injective (fun i : {i : S // 0<w i} => i.val)
      Subtype.val_injective
    unfold liveCount at hw
    omega
  obtain ⟨v,hv,hn⟩ := (Submodule.ne_bot_iff _).mp hh
  have he := LinearMap.mem_ker.mp hv
  have ht : U v=0 := funext fun i => congrFun he (Sum.inl i)
  have hy (i : S) (hi : ¬0<w i) : v i=0 := congrFun he (Sum.inr ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change v i≠0 at hi
  rcases hi.lt_or_gt with hs|hs
  · exact ⟨-v,by rw [map_neg,ht,neg_zero],fun j hj => by rw [Pi.neg_apply,hy j hj,neg_zero],
      i,neg_pos.mpr hs⟩
  exact ⟨v,ht,hy,i,hs⟩

omit [Fintype T] in
theorem live_move_positive {v w : S → ℝ} (hw : ∀ i,0≤w i) (hv : ∀ i,¬0<w i → v i=0)
    (hi : ∃ i,0<v i) :
    ∃ a : ℝ,0<a ∧ (∀ i,0≤(w-a • v) i) ∧ liveCount (w-a • v)<liveCount w := by
  obtain ⟨i,hi⟩ := hi
  let F := Finset.univ.filter fun j => 0<v j
  have hf (j : S) : j∈F ↔ 0<v j := by simp [F]
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image F (fun j => w j/v j)
    ⟨i,(hf i).mpr hi⟩
  let a := w k/v k
  have hp : 0<v k := (hf k).mp hk
  have hkw : 0<w k := by
    by_contra hn
    exact hp.ne' (hv k hn)
  have ha : 0<a := div_pos hkw hp
  have hs (j : S) (hj : 0<(w-a • v) j) : 0<w j := by
    by_contra hn
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hv _ hn,mul_zero,sub_zero] at hj
    exact hn hj
  refine ⟨a,ha,fun j => ?_,?_⟩
  · change 0≤w j-a*v j
    apply sub_nonneg.mpr
    by_cases hj : 0<v j
    · exact (le_div_iff₀ hj).mp (hmin j ((hf j).mpr hj))
    exact (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hj)).trans (hw j)
  let f : {j : S // 0<(w-a • v) j} → {j : S // 0<w j} := fun j =>
    ⟨j.val,hs _ j.property⟩
  refine Fintype.card_lt_of_injective_not_surjective f
    (fun _ _ h => Subtype.ext (congrArg (fun z : {j : S // 0<w j} => z.val) h)) ?_
  intro hx
  obtain ⟨⟨j,hj⟩,he⟩ := hx ⟨k,hkw⟩
  have hjk : j=k := congrArg Subtype.val he
  subst j
  change 0<w k-w k/v k*v k at hj
  rw [div_mul_cancel₀ _ hp.ne',sub_self] at hj
  exact lt_irrefl _ hj

omit [Fintype T] in
theorem live_move {v w : S → ℝ} (hw : ∀ i,0≤w i) (hv : ∀ i,¬0<w i → v i=0)
    (hi : ∃ i,0<v i) :
    ∃ a : ℝ,(∀ i,0≤(w-a • v) i) ∧ liveCount (w-a • v)<liveCount w := by
  obtain ⟨a,_,hh⟩ := live_move_positive hw hv hi
  exact ⟨a,hh⟩

end SparseMoves

section SparseGate

variable {S T : Type} [Fintype S] [Fintype T]

theorem live_reduce (U : (S → ℝ) →ₗ[ℝ] (T → ℝ)) {w : S → ℝ} (hw : ∀ i,0≤w i) :
    ∃ v : S → ℝ,(∀ i,0≤v i) ∧ U v=U w ∧ liveCount v≤Fintype.card T := by
  classical
  have he : ∃ n, ∃ v : S → ℝ,(∀ i,0≤v i) ∧ U v=U w ∧ liveCount v=n :=
    ⟨_,w,hw,rfl,rfl⟩
  obtain ⟨v,hv,hg,hn⟩ := Nat.find_spec he
  refine ⟨v,hv,hg,?_⟩
  by_contra! hl
  obtain ⟨z,hz,ha,hb⟩ := live_cut U v hl
  obtain ⟨a,hs,ht⟩ := live_move hv ha hb
  rw [hn] at ht
  exact (Nat.find_min he ht) ⟨_,hs,by rw [map_sub,map_smul,hz,smul_zero,sub_zero,hg],rfl⟩

variable {J : Type} [Fintype J] {M K L : Type}
variable (D : Wiring M K L) (u : S → M) (t : S → Facing J)

def gateMap : (S → ℝ) →ₗ[ℝ] (K × Option J → ℝ) where
  toFun w k := ∑ i,w i*(share (D.pick (u i)) k.1*targetPlane (t i) k.2)
  map_add' v w := by
    funext k
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a w := by
    funext k
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum]

theorem gate_component (w : S → ℝ) (j : K) (k : Option J) :
    gateVector D u t w j k=gateMap D u t w (j,k) := by
  simp only [gateVector,shareVec,WithLp.ofLp_sum,Finset.sum_apply,
    PiLp.smul_apply,smul_eq_mul,gateMap,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]

theorem gate_constant (w : S → ℝ) (j : K) :
    gateMap D u t w (j,none)=gateWeight D u w j*4 := by
  change (∑ i,w i*(share (D.pick (u i)) j*4))=_
  rw [gateWeight,shareMass,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

theorem gate_equiv {v w : S → ℝ} (h : gateMap D u t v=gateMap D u t w) :
    gateVector D u t v=gateVector D u t w ∧ gateWeight D u v=gateWeight D u w := by
  constructor
  · funext j
    apply PiLp.ext
    intro k
    rw [gate_component,gate_component,h]
  funext j
  linarith only [gate_constant D u t v j,gate_constant D u t w j,congrFun h (j,none)]

end SparseGate

section SparseLaw

variable {J : Type} [Fintype J]
variable {I M K L : Type}

variable {S : Type} [Fintype S] [Fintype K] [Fintype L]

theorem gate_sparse (D : Wiring M K L) (u : S → M) (t : S → Facing J)
    {w : S → ℝ} (hw : distribution w) :
    ∃ v : S → ℝ,distribution v ∧ liveCount v≤Fintype.card K*(Fintype.card J+1) ∧
      dualValue D u t v=dualValue D u t w := by
  obtain ⟨v,hv,he,hl⟩ := live_reduce (gateMap D u t) hw.1
  obtain ⟨hg,hp⟩ := gate_equiv D u t he
  rw [Fintype.card_prod,Fintype.card_option] at hl
  refine ⟨v,⟨hv,?_⟩,hl,?_⟩
  · have hh := congrArg (fun q : K → ℝ => ∑ j,q j) hp
    simp only [gateWeight,share_total] at hh
    exact hh.trans hw.2
  rw [dualValue,dualValue]
  simp only [nameWeight,nameSignal,hp,hg]

variable {A : Type}

def fewPrices (D : Wiring M K L) (u : A → M) (t : A → Facing J) (E : ℝ) :=
  ∀ s : Finset A,∀ w : (↥s) → ℝ,distribution w →
    liveCount w≤Fintype.card K*(Fintype.card J+1) →
    dualValue D (fun i => u i.val) (fun i => t i.val) w≤E

theorem sparse_iff (D : Wiring M K L) (u : A → M) (t : A → Facing J) (E : ℝ) :
    priceCompatible D u t E ↔ fewPrices D u t E := by
  refine ⟨fun h s w hw _ => h s w hw,?_⟩
  intro h s w hw
  obtain ⟨v,hv,hl,he⟩ := gate_sparse D (fun i : ↥s => u i.val) (fun i => t i.val) hw
  exact he.symm.trans_le (h s v hv hl)

theorem sparse_vector_budgets (online : Bool) (W : List I → Facing J)
    (M K L : Type) [Fintype K] [Fintype L] {E : ℝ} (hE : E≤1/4) :
    bladeFits online W M K L E ↔
    ∃ (f : List I → M) (D : Wiring M K L),
      writes online f ∧ (∀ w,keyed D (f w)) ∧ fewPrices D f W E := by
  rw [vector_price_theorem _ _ _ _ _ hE,wirePrices]
  simp only [sparse_iff]

theorem wiring_failure (D : Wiring M K L) (u : A → M) (t : A → Facing J) (E : ℝ) :
    (¬∃ X : Yard J K L,cones D X ∧ ∀ i,coneCost D X (t i) (u i)≤E) ↔
    ∃ (s : Finset A) (w : (↥s) → ℝ),distribution w ∧
      liveCount w≤Fintype.card K*(Fintype.card J+1) ∧
      E<dualValue D (fun i => u i.val) (fun i => t i.val) w := by
  rw [complete_prices,sparse_iff,fewPrices]
  push Not
  rfl

end SparseLaw

end Feedback

#print axioms Feedback.share_nonneg
#print axioms Feedback.share_average
#print axioms Feedback.share_mass_pos
#print axioms Feedback.share_mass_cap
#print axioms Feedback.share_transfer
#print axioms Feedback.share_total
#print axioms Feedback.vector_transfer
#print axioms Feedback.vector_cap
#print axioms Feedback.gate_capacity
#print axioms Feedback.name_bounds
#print axioms Feedback.weight_total
#print axioms Feedback.weighted_price
#print axioms Feedback.pooled_linear
#print axioms Feedback.origin_ratio
#print axioms Feedback.origin_square
#print axioms Feedback.price_names_bound
#print axioms Feedback.cost_identity
#print axioms Feedback.gap_nonneg
#print axioms Feedback.value_lower
#print axioms Feedback.price_direction
#print axioms Feedback.priced_pocket
#print axioms Feedback.zero_price_gap
#print axioms Feedback.least_yard_value
#print axioms Feedback.cone_required
#print axioms Feedback.from_prices
#print axioms Feedback.complete_prices
#print axioms Feedback.price_suffices
#print axioms Feedback.vector_price_theorem
#print axioms Feedback.live_cut
#print axioms Feedback.live_move_positive
#print axioms Feedback.live_move
#print axioms Feedback.live_reduce
#print axioms Feedback.gate_component
#print axioms Feedback.gate_constant
#print axioms Feedback.gate_equiv
#print axioms Feedback.gate_sparse
#print axioms Feedback.sparse_iff
#print axioms Feedback.sparse_vector_budgets
#print axioms Feedback.wiring_failure

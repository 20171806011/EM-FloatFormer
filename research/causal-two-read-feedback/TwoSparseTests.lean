import TwoThreeOutputs

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section BalancedCut

variable {S T : Type} [Fintype S] [Fintype T]
variable (U : (S → ℝ) →ₗ[ℝ] (T → ℝ)) (C : (S → ℝ) →ₗ[ℝ] ℝ)

theorem balanced_cut (mass : ∀ u,U u=0 → (∑ i,u i)=0) {w : S → ℝ}
    (hw : Fintype.card T<liveCount w) :
    ∃ v : S → ℝ,U v=0 ∧ (∀ i,¬0<w i → v i=0) ∧ (∃ i,0<v i) ∧ 0≤C v := by
  obtain ⟨v,hv,hz,hp⟩ := live_cut U w hw
  by_cases hh : 0≤C v
  · exact ⟨v,hv,hz,hp,hh⟩
  refine ⟨-v,by rw [map_neg,hv,neg_zero],fun i hi => by rw [Pi.neg_apply,hz i hi,neg_zero],
    ?_,by rw [map_neg];exact neg_nonneg.mpr (le_of_not_ge hh)⟩
  by_contra! hn
  obtain ⟨j,hj⟩ := hp
  have he : 0<∑ i,v i := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j,Finset.mem_univ _,hj⟩
    exact neg_nonpos.mp (hn i)
  exact ne_of_gt he (mass v hv)

theorem balanced_reduce (mass : ∀ u,U u=0 → (∑ i,u i)=0) {w : S → ℝ}
    (hw : distribution w) :
    ∃ v : S → ℝ,distribution v ∧ U v=U w ∧ C v≤C w ∧ liveCount v≤Fintype.card T := by
  classical
  have he : ∃ n,∃ v : S → ℝ,(∀ i,0≤v i) ∧ U v=U w ∧ C v≤C w ∧ liveCount v=n :=
    ⟨_,w,hw.1,rfl,le_rfl,rfl⟩
  obtain ⟨v,hv,hg,hc,hn⟩ := Nat.find_spec he
  have ht : U (v-w)=0 := by rw [map_sub,hg,sub_self]
  have ha := mass (v-w) ht
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,hw.2] at ha
  refine ⟨v,⟨hv,sub_eq_zero.mp ha⟩,hg,hc,?_⟩
  by_contra! hl
  obtain ⟨z,hz,hs,hp,hy⟩ := balanced_cut U C mass hl
  obtain ⟨a,ha,hu,hh⟩ := live_move_positive hv hs hp
  rw [hn] at hh
  refine Nat.find_min he hh ⟨_,hu,by rw [map_sub,map_smul,hz,smul_zero,sub_zero,hg],?_,rfl⟩
  rw [map_sub,map_smul,smul_eq_mul]
  exact (sub_le_self _ (mul_nonneg ha.le hy)).trans hc

end BalancedCut

section PriceRank

variable {S T : Type} [Fintype S]

theorem rank_cut (U : (S → ℝ) →ₗ[ℝ] (T → ℝ)) (C : (S → ℝ) →ₗ[ℝ] ℝ)
    (mass : ∀ u,U u=0 → (∑ i,u i)=0) {w : S → ℝ} (hw : distribution w) :
    ∃ v : S → ℝ,distribution v ∧ U v=U w ∧ C v≤C w ∧
      liveCount v≤Module.finrank ℝ (LinearMap.range U) := by
  let q := (Module.finBasis ℝ (LinearMap.range U)).equivFun
  let R := q.toLinearMap.comp U.rangeRestrict
  have he {a b : S → ℝ} (h : R a=R b) : U a=U b :=
    congrArg Subtype.val (q.injective (show q (U.rangeRestrict a)=q (U.rangeRestrict b) from h))
  have hm (a : S → ℝ) (ha : R a=0) : (∑ i,a i)=0 :=
    mass a ((he (ha.trans (map_zero R).symm)).trans (map_zero U))
  obtain ⟨v,hv,hg,hc,hl⟩ := balanced_reduce R C hm hw
  rw [Fintype.card_fin] at hl
  exact ⟨v,hv,he hg,hc,hl⟩

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype K] [Fintype L]
variable (D : Wiring M K L) (u : S → M) (F : S → Fog J H)

def priceRank := Module.finrank ℝ (LinearMap.range (fogMatrix D u F))

def hiddenLinear (F : S → Fog J H) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun := hiddenAllowance F
  map_add' v w := by simp [hiddenAllowance,add_mul,Finset.sum_add_distrib]
  map_smul' a v := by simp [hiddenAllowance,mul_assoc,Finset.mul_sum]

theorem matrix_equiv {v w : S → ℝ} (h : fogMatrix D u F v=fogMatrix D u F w) :
    (∑ i,v i)=∑ i,w i ∧
      fogValue D u F v+hiddenAllowance F v=fogValue D u F w+hiddenAllowance F w := by
  obtain ⟨ha,hb⟩ := gate_equiv D (fun q : S × H => u q.1) (actualPole F)
    (v:=disintegrate F v) (w:=disintegrate F w) h
  have hg := congrArg (fun q : K → ℝ => ∑ j,q j) hb
  simp only [gateWeight,share_total,joint_unit] at hg
  refine ⟨hg,?_⟩
  simp only [fogValue,dualValue,nameWeight,nameSignal,ha,hb,sub_add_cancel]

theorem price_rank_cut {w : S → ℝ} (hw : distribution w) :
    ∃ v : S → ℝ,distribution v ∧ liveCount v≤priceRank D u F ∧
      fogValue D u F w≤fogValue D u F v ∧ hiddenAllowance F v≤hiddenAllowance F w := by
  have hm (a : S → ℝ) (ha : fogMatrix D u F a=0) : (∑ i,a i)=0 := by
    have he := matrix_equiv D u F (ha.trans (map_zero _).symm)
    simpa using he.1
  obtain ⟨v,hv,hg,hc,hl⟩ := rank_cut (fogMatrix D u F) (hiddenLinear F) hm hw
  change hiddenAllowance F v≤hiddenAllowance F w at hc
  exact ⟨v,hv,hl,by linarith only [(matrix_equiv D u F hg).2,hc],hc⟩

end PriceRank

section DropGate

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {S : Type} [Fintype S] [Fintype K]
variable (D : Wiring M K L) (u : S → M) (F : S → Fog J H)

theorem matrix_balance {c : K → ℝ}
    (hc : ∀ i,fair (fun r => c (D.pick (u i) r))=0) (w : S → ℝ) (k : Option J) :
    (∑ j,c j*fogMatrix D u F w (j,k))=0 := by
  let v := disintegrate F w
  let g (i : S × H) := targetPlane (actualPole F i) k
  change (∑ j,c j*∑ i : S × H,v i*(share (D.pick (u i.1)) j*g i))=0
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  calc
    _ = (v i*g i)*∑ j,share (D.pick (u i.1)) j*c j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [share_average,hc,mul_zero]

def dropGate (J : Type) (j : K) :
    (K × Option J → ℝ) →ₗ[ℝ] ({i : K // i≠j} × Option J → ℝ) where
  toFun x i := x (i.1.val,i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_by_balance {c : K → ℝ} {j : K} (hp : c j≠0)
    (hc : ∀ i,fair (fun r => c (D.pick (u i) r))=0) :
    priceRank D u F≤(Fintype.card K-1)*(Fintype.card J+1) := by
  classical
  let V := LinearMap.range (fogMatrix D u F)
  let U := (dropGate J j).comp V.subtype
  have hz (x : V) (k : Option J) : (∑ i,c i*x.val (i,k))=0 := by
    obtain ⟨w,hw⟩ := x.property
    rw [←hw]
    exact matrix_balance _ _ _ hc _ _
  have hi : Function.Injective U := by
    intro a b he
    apply Subtype.ext
    funext ik
    obtain ⟨i,k⟩ := ik
    have ha (l : K) (hl : l≠j) : a.val (l,k)=b.val (l,k) :=
      congrFun he (⟨l,hl⟩,k)
    by_cases h : i=j
    · subst i
      have hs := sub_eq_zero.mpr ((hz a k).trans (hz b k).symm)
      rw [←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at hs
      · exact mul_left_cancel₀ hp (sub_eq_zero.mp hs)
      intro l _ hl
      rw [ha l hl,sub_self]
    exact ha i h
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_option,
    Fintype.card_subtype_compl (fun i => i=j),Fintype.card_subtype_eq] at hr
  exact hr

theorem signed_price_rank (k : K) (h : ∀ i,keyed D (u i)) :
    priceRank D u F≤(Fintype.card K-1)*(Fintype.card J+1) := by
  have hp : sg (D.tag k)≠0 := by
    intro he
    have hx := sg_sq (D.tag k)
    rw [he] at hx
    norm_num at hx
  refine rank_by_balance D u F (c:=fun j => sg (D.tag j)) (j:=k) hp ?_
  intro i
  rw [fair,(h i false).1,(h i true).1]
  norm_num [sg]

theorem half_price_rank (route : M → K) {k : K} (h : ∀ i,route (u i)≠k) :
    priceRank (oneWire route) u F≤(Fintype.card K-1)*(Fintype.card J+1) := by
  classical
  refine rank_by_balance (oneWire route) u F (c:=fun j => if j=k then 1 else 0)
    (j:=k) (by simp) (fun i => ?_)
  simp [oneWire,h i,fair_const]

end DropGate

section RankWitness

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {A : Type} [Fintype K] [Fintype L]

def supportLimit (J K : Type) [Fintype J] [Fintype K] :=
  (Fintype.card K-1)*(Fintype.card J+1)

def priceWitness (D : Wiring M K L) (u : A → M) (F : A → Fog J H) (E : ℝ) :=
  ∃ (s : Finset A) (w : (↥s) → ℝ),distribution w ∧
    liveCount w≤priceRank D (fun i : ↥s => u i.val) (fun i => F i.val) ∧
    liveCount w≤supportLimit J K ∧
    E<fogValue D (fun i => u i.val) (fun i => F i.val) w

def halfWitness (j : M → K) (u : A → M) (F : A → Fog J H) (E : ℝ) :=
  ∃ (s : Finset A) (w : (↥s) → ℝ),distribution w ∧
    liveCount w≤priceRank (oneWire j) (fun i : ↥s => u i.val) (fun i => F i.val) ∧
    liveCount w≤supportLimit J K ∧
    E<halfValue j (fun i => u i.val) (fun i => F i.val) w

theorem price_obstruction (k : K) (D : Wiring M K L) (u : A → M) (F : A → Fog J H)
    (E : ℝ) (h : ∀ a,keyed D (u a)) :
    (¬fogPrices D u F E) ↔ priceWitness D u F E := by
  constructor
  · intro hn
    unfold fogPrices at hn
    push Not at hn
    obtain ⟨s,w,hw,he⟩ := hn
    obtain ⟨v,hv,hl,hg,_⟩ := price_rank_cut D (fun i : ↥s => u i.val) (fun i => F i.val) hw
    exact ⟨s,v,hv,hl,hl.trans (signed_price_rank _ _ _ k (fun i => h i.val)),he.trans_le hg⟩
  rintro ⟨s,w,hw,_,_,he⟩ hn
  exact (not_le.mpr he) (hn s w hw)

theorem half_obstruction (k : K) (j : M → K) (u : A → M) (F : A → Fog J H)
    (E : ℝ) (h : ∀ a,j (u a)≠k) :
    (¬halfPrices j u F E) ↔ halfWitness j u F E := by
  constructor
  · intro hn
    unfold halfPrices at hn
    push Not at hn
    obtain ⟨s,w,hw,he⟩ := hn
    obtain ⟨v,hv,hl,hg,hc⟩ :=
      price_rank_cut (oneWire j) (fun i : ↥s => u i.val) (fun i => F i.val) hw
    refine ⟨s,v,hv,hl,hl.trans (half_price_rank _ _ _ (k:=k) (fun i => h i.val)),he.trans_le ?_⟩
    unfold halfValue
    exact div_le_div_of_nonneg_right (add_le_add (sub_le_sub_left hc _) hg) (by norm_num)
  rintro ⟨s,w,hw,_,_,he⟩ hn
  exact (not_le.mpr he) (hn s w hw)

theorem blocked_prices (D : Wiring M K L) (u : A → M) (F : A → Fog J H) (E : ℝ) :
    fogPrices D u F E ↔
    ∃ X∈pocket J D,∀ i,fogCone D X (F i) (u i)≤E := by
  refine ⟨fog_from_prices,?_⟩
  rintro ⟨_,hx,he⟩
  exact fog_cone_prices hx.1 he

end RankWitness

end Feedback

#print axioms Feedback.balanced_cut
#print axioms Feedback.balanced_reduce
#print axioms Feedback.rank_cut
#print axioms Feedback.matrix_equiv
#print axioms Feedback.price_rank_cut
#print axioms Feedback.matrix_balance
#print axioms Feedback.rank_by_balance
#print axioms Feedback.signed_price_rank
#print axioms Feedback.half_price_rank
#print axioms Feedback.price_obstruction
#print axioms Feedback.half_obstruction
#print axioms Feedback.blocked_prices

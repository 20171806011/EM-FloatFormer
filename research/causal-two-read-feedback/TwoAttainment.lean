import TwoPrefixBound

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section CompactPlan

variable {I M B : Type}

def wordsThrough (f : List I → M) (N : ℕ) (w : CutWord I N) := f w.val

theorem through_mono {online : Bool} {f : List I → M} {N H : ℕ} (hh : N≤H)
    (h : consistentCut online (wordsThrough f H)) :
    consistentCut online (wordsThrough f N) := by
  intro ho u v a hu hv he
  exact h ho ⟨u.val,u.property.trans hh⟩ ⟨v.val,v.property.trans hh⟩ a
    (hu.trans_le hh) (hv.trans_le hh) he

theorem through_writer {online : Bool} {f : List I → M}
    (h : ∀ N,consistentCut online (wordsThrough f N)) : writes online f := by
  intro ho
  have hc (m : M) (a : I) : ∃ q,∀ w,f w=m → f (a::w)=q := by
    by_cases hx : ∃ v,f v=m
    · obtain ⟨v,hv⟩ := hx
      refine ⟨f (a::v),fun w hw => ?_⟩
      let n := max w.length v.length+1
      have hw' : w.length<n := by unfold n;omega
      have hv' : v.length<n := by unfold n;omega
      exact h n ho ⟨w,hw'.le⟩ ⟨v,hv'.le⟩ a hw' hv' (hw.trans hv.symm)
    exact ⟨m,fun w hw => (hx ⟨w,hw⟩).elim⟩
  choose move he using hc
  let P : Writer I M := ⟨f [],move⟩
  refine ⟨P,funext fun w => ?_⟩
  induction w with
  | nil => rfl
  | cons a w ih => rw [Writer.atWord,ih];exact (he _ _ _ rfl).symm

theorem compact_plan [Fintype I] [Finite M] [Finite B]
    (P : ℕ → B → (List I → M) → Prop)
    (localP : ∀ n b f g,wordsThrough f n=wordsThrough g n → P n b f → P n b g)
    (hmono : ∀ n k,n≤k → ∀ b f,P k b f → P n b f)
    (h : ∀ n,∃ b f,P n b f) :
    ∃ b f,∀ n,P n b f := by
  let _ : TopologicalSpace B := ⊥
  let _ : DiscreteTopology B := ⟨rfl⟩
  let _ : TopologicalSpace M := ⊥
  let _ : DiscreteTopology M := ⟨rfl⟩
  let F (n : ℕ) := {p : B × (List I → M) | P n p.1 p.2}
  have hc (n : ℕ) : IsClosed (F n) := by
    let _ := cutFinite I n
    let q (p : B × (List I → M)) := (p.1,wordsThrough p.2 n)
    have he : F n=q ⁻¹' (q '' (F n)) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image q _) ?_
      rintro ⟨b,g⟩ ⟨⟨a,f⟩,ha,hh⟩
      have hb : a=b := congrArg Prod.fst hh
      subst a
      exact localP n b f g (congrArg Prod.snd hh) ha
    have hq : Continuous q :=
      continuous_fst.prodMk (continuous_pi fun w => (continuous_apply w.val).comp continuous_snd)
    rw [he]
    exact (Set.toFinite _).isClosed.preimage hq
  have hs (s : Finset ℕ) : (Set.univ ∩ ⋂ i ∈ s,F i).Nonempty := by
    obtain ⟨b,f,hf⟩ := h (s.sup id)
    exact ⟨(b,f),Set.mem_univ _,Set.mem_iInter₂.mpr fun i hi =>
      hmono i _ (Finset.le_sup (f:=id) hi) b f hf⟩
  obtain ⟨⟨b,f⟩,_,hh⟩ := isCompact_univ.inter_iInter_nonempty F hc hs
  exact ⟨b,f,fun n => Set.mem_iInter.mp hh n⟩

end CompactPlan

section Trial

variable {I M B X : Type}

theorem remove_slack {x E : ℝ} (h : ∀ n : ℕ,x≤E+pix n) : x≤E := by
  by_contra! hn
  obtain ⟨n,hh⟩ := pick_depth (sub_pos.mpr hn)
  linarith only [hh,h n]

def trialPlan (online : Bool) (S : B → Set X) (valid : B → M → Prop)
    (loss : B → X → List I → M → ℝ) (E : ℝ) (n : ℕ) (b : B) (f : List I → M) :=
  consistentCut online (wordsThrough f n) ∧ ∃ x∈S b,∀ w : List I,w.length≤n →
    valid b (f w) ∧ loss b x w (f w)≤E+pix n

variable {online : Bool} {S : B → Set X} {valid : B → M → Prop}
    {loss : B → X → List I → M → ℝ} {E : ℝ}

theorem trial_local (n : ℕ) (b : B) (f g : List I → M)
    (he : wordsThrough f n=wordsThrough g n) :
    trialPlan online S valid loss E n b f → trialPlan online S valid loss E n b g := by
  rintro ⟨hf,x,hx,h⟩
  refine ⟨he ▸ hf,x,hx,fun w hw => ?_⟩
  have hh : f w=g w := congrFun he ⟨w,hw⟩
  rw [←hh]
  exact h w hw

theorem trial_mono (n k : ℕ) (hk : n≤k) (b : B) (f : List I → M) :
    trialPlan online S valid loss E k b f → trialPlan online S valid loss E n b f := by
  rintro ⟨hf,x,hx,h⟩
  refine ⟨through_mono hk hf,x,hx,fun w hw => ?_⟩
  obtain ⟨hv,he⟩ := h w (hw.trans hk)
  exact ⟨hv,he.trans (add_le_add le_rfl (pix_le hk))⟩

variable [TopologicalSpace X]

theorem trial_valid (b : B) (f : List I → M) (hs : IsCompact (S b))
    (hc : ∀ w m,Continuous fun x => loss b x w m)
    (h : ∀ n,trialPlan online S valid loss E n b f) :
    ∃ x∈S b,writes online f ∧ ∀ w,valid b (f w) ∧ loss b x w (f w)≤E := by
  let F (i : List I × ℕ) := {x | loss b x i.1 (f i.1)≤E+pix i.2}
  have hF (i : List I × ℕ) : IsClosed (F i) :=
    isClosed_le (hc _ _) continuous_const
  let N (i : List I × ℕ) := max i.1.length i.2
  have he (s : Finset (List I × ℕ)) : (S b ∩ ⋂ i ∈ s,F i).Nonempty := by
    obtain ⟨_,x,hx,hv⟩ := h (s.sup N)
    refine ⟨x,hx,Set.mem_iInter₂.mpr fun i hi => ?_⟩
    have hh := Finset.le_sup (f:=N) hi
    have ha := (le_max_left _ _).trans hh
    have hb := (le_max_right _ _).trans hh
    exact (hv i.1 ha).2.trans (add_le_add le_rfl (pix_le hb))
  obtain ⟨x,hx,hh⟩ := hs.inter_iInter_nonempty F hF he
  refine ⟨x,hx,through_writer (fun n => (h n).1),fun w => ?_⟩
  obtain ⟨_,_,hy⟩ := (h w.length).2
  exact ⟨(hy w le_rfl).1,remove_slack fun n => Set.mem_iInter.mp hh (w,n)⟩

theorem protocol_limit [Fintype I] [Finite M] [Finite B]
    (hs : ∀ b,IsCompact (S b)) (hc : ∀ b w m,Continuous fun x => loss b x w m)
    (h : ∀ n,∃ b f,trialPlan online S valid loss E n b f) :
    ∃ b f,∃ x∈S b,writes online f ∧ ∀ w,valid b (f w) ∧ loss b x w (f w)≤E := by
  obtain ⟨b,f,hf⟩ := compact_plan _ trial_local trial_mono h
  exact ⟨b,f,trial_valid b f (hs b) (hc b) hf⟩

end Trial

section Dense

theorem trial_from_cut {I M B X : Type} {online : Bool} {S : B → Set X}
    {valid : B → M → Prop} {loss : B → X → List I → M → ℝ} {n N : ℕ} {E : ℝ}
    {b : B} {f : CutWord I N → M} {x : X} (hn : n≤N) (hf : consistentCut online f)
    (hx : x∈S b) (hv : ∀ u,valid b (f u))
    (hc : ∀ u,loss b x u.val (f u)≤E+pix n) :
    ∃ g : List I → M,trialPlan online S valid loss E n b g := by
  obtain ⟨g,hg,he⟩ := cut_extend hf
  refine ⟨g,cut_required hg n,x,hx,fun w hw => ?_⟩
  let u : CutWord I N := ⟨w,hw.trans hn⟩
  have hu : g w=f u := he u
  rw [hu]
  exact ⟨hv u,hc u⟩

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype I] [Fintype M] [Fintype K] [Fintype L]

def windowChecks (online : Bool) (W : List I → Fog J H) (M K L : Type) [Fintype M] (E : ℝ) :=
  ∀ n,fogWindow online W M K L (horizon online M n) (E+pix n)

omit [Fintype I] [Fintype K] [Fintype L] in
theorem checks_required {online : Bool} {W : List I → Fog J H} {E : ℝ}
    (h : fogFits online W M K L E) : windowChecks online W M K L E := by
  obtain ⟨f,T,hf,ht⟩ := h
  exact fun n => ⟨f,T,hf,fun w _ => (ht w).trans (le_add_of_nonneg_right (pix_pos n).le)⟩

omit [Fintype I] in
theorem wiring_finite : Finite (Wiring M K L) := by
  let q (D : Wiring M K L) := (D.pick,D.tag,D.last,D.key)
  apply Finite.of_injective q
  rintro ⟨a,b,c,d⟩ ⟨i,j,k,l⟩ he
  simp only [q,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  rfl

theorem checked_many {online : Bool} {W : List I → Fog J H} {E : ℝ}
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L)
    (h : windowChecks online W M K L E) : fogFits online W M K L E := by
  let _ : Finite (Wiring M K L) := wiring_finite
  let loss (D : Wiring M K L) (X : Yard J K L) (w : List I) (m : M) := fogCone D X (W w) m
  have ht (n : ℕ) : ∃ D f,trialPlan online (pocket J) keyed loss E n D f := by
    obtain ⟨f,D,hf,hd,hp⟩ := (window_prices _ _ _ hk hl _ _).mp (h n)
    obtain ⟨X,hx,hc⟩ := fog_from_prices hp
    exact ⟨D,trial_from_cut (Nat.le_add_right _ _) hf hx hd hc⟩
  obtain ⟨D,f,X,hx,hf,hc⟩ := protocol_limit (pocket_compact J) (fun D w m =>
    fog_cone_continuous D (W w) m) ht
  exact ⟨f,coneTables hx.1,hf,fun w => (fog_slack hx.1 _ (hc w).1).trans (hc w).2⟩

end Dense

section AllChecked

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype I] [Fintype M] [Fintype K] [Fintype L]
variable {online : Bool} {W : List I → Fog J H} {E : ℝ}

theorem checked_three (hk : 2≤Fintype.card K) (hl : Fintype.card L=3)
    (h : windowChecks online W M K L E) : fogFits online W M K L E := by
  let S (b : (M → K) × K) := pocket J (oneWire b.1)
  let ok (b : (M → K) × K) (m : M) := b.1 m≠b.2
  let cost (b : (M → K) × K) (X : Yard J K Unit) (w : List I) (m : M) :=
    halfFee (W w) (X.2 ()) (X.1 (b.1 m))
  have ht (n : ℕ) : ∃ b f,trialPlan online S ok cost E n b f := by
    obtain ⟨f,j,k,hf,hj,hp⟩ := (window_three_prices _ _ _ hk hl _ _).mp (h n)
    obtain ⟨X,hx,hc⟩ := half_adequate hp
    exact ⟨(j,k),trial_from_cut (Nat.le_add_right _ _) hf hx hj hc⟩
  have hct (b : (M → K) × K) (w : List I) (m : M) : Continuous fun X => cost b X w m := by
    unfold cost halfFee
    fun_prop
  obtain ⟨b,f,X,hx,hf,hc⟩ := protocol_limit (fun _ => pocket_compact J _) hct ht
  obtain ⟨hv,hp⟩ := (one_cones _ _).mp hx.1
  exact short_suffices hl.ge ⟨f,b.1,b.2,X.2 (),X.1,hf,fun w => (hc w).1,hp,hv,fun w => (hc w).2⟩

omit [Fintype I] [Fintype K] [Fintype L] in
theorem checked_scalar (h : windowChecks online W M K L E)
    {q : Fog J H → ℝ} (hg : ∀ F,∀ (D : VectorTables J M K L) m,q F≤fogCost F (vectorRow D m)) :
    ∀ w,q (W w)≤E := by
  intro w
  apply remove_slack
  intro n
  let r := max n w.length
  obtain ⟨f,T,_,he⟩ := h r
  have hl : w.length≤horizon online M r :=
    (le_max_right _ _).trans (Nat.le_add_right _ _)
  exact ((hg _ T (f w)).trans (he w hl)).trans
    (add_le_add le_rfl (pix_le (le_max_left _ _)))

theorem window_complete (online : Bool) (W : List I → Fog J H) (M K L : Type)
    [Fintype M] [Fintype K] [Fintype L] (E : ℝ) :
    fogFits online W M K L E ↔ windowChecks online W M K L E := by
  refine ⟨checks_required,fun h => ?_⟩
  obtain ⟨f,T,_,_⟩ := h 0
  let _ : Nonempty M := ⟨f []⟩
  let _ : Nonempty K := ⟨T.hand (f []) true⟩
  let _ : Nonempty L := ⟨T.save (T.hand (f []) true) true⟩
  have hm : 0<Fintype.card K := Fintype.card_pos
  have hn : 0<Fintype.card L := Fintype.card_pos
  by_cases hl : Fintype.card L=1
  · let _ := card_one_type L hl
    apply (public_one_last online W hl E).mpr
    exact checked_scalar h (fun G => keep_none_lower G)
  by_cases hk : Fintype.card K=1
  · let _ := card_one_type K hk
    apply (public_one_middle online W hk (by omega) E).mpr
    exact checked_scalar h (fun G => keep_y_lower G)
  by_cases hg : Fintype.card L=2
  · apply (public_two_last online W (by omega) hg E).mpr
    exact checked_scalar h (keep_u_lower hg.le)
  by_cases ht : Fintype.card L=3
  · exact checked_three (by omega) ht h
  exact checked_many (by omega) (by omega) h

theorem finite_failure :
    (¬fogFits online W M K L E) ↔
    ∃ n,¬fogWindow online W M K L (horizon online M n) (E+pix n) := by
  rw [window_complete,windowChecks,not_forall]

theorem attained (h : ∀ η,0<η → fogFits online W M K L (E+η)) :
    fogFits online W M K L E :=
  (window_complete _ _ _ _ _ _).mpr fun n => sampled_necessary (h _ (pix_pos n)) _

end AllChecked

section Optimal

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {online : Bool} {W : List I → Fog J H} {E E' : ℝ} {N : ℕ}

def optimalExtra (online : Bool) (W : List I → Fog J H) (M K L : Type) :=
  sInf {x : ℝ | fogFits online W M K L x}

def windowExtra (online : Bool) (W : List I → Fog J H) (M K L : Type) (N : ℕ) :=
  sInf {x : ℝ | fogWindow online W M K L N x}

theorem raise_risk (h : fogFits online W M K L E) (he : E≤E') :
    fogFits online W M K L E' := by
  obtain ⟨f,D,hf,hd⟩ := h
  exact ⟨f,D,hf,fun w => (hd w).trans he⟩

theorem raise_window (h : fogWindow online W M K L N E) (he : E≤E') :
    fogWindow online W M K L N E' := by
  obtain ⟨f,D,hf,hd⟩ := h
  exact ⟨f,D,hf,fun w hw => (hd w hw).trans he⟩

theorem floor_sample (h : fogWindow online W M K L N E) : 0≤E := by
  obtain ⟨f,D,_,hd⟩ := h
  exact le_trans (by positivity) ((fog_row _ _).trans (hd [] (Nat.zero_le _)))

theorem floor_value (h : fogFits online W M K L E) :
    optimalExtra online W M K L≤E :=
  csInf_le ⟨0,fun _ he => floor_sample (sampled_necessary he 0)⟩ h

theorem floor_window (h : fogWindow online W M K L N E) :
    windowExtra online W M K L N≤E :=
  csInf_le ⟨0,fun _ he => floor_sample he⟩ h

variable [Nonempty M] [Nonempty K] [Nonempty L]

theorem value_bound (online : Bool) (W : List I → Fog J H) :
    fogFits online W M K L 89 := by
  refine fog_extend (oneEmb M) (oneEmb K) (oneEmb L)
    ⟨_,keepZero J,one_name I Unit online (),fun w => ?_⟩
  rw [keep_zero_cost]
  linarith only [(base_range (W w)).2]

theorem higher_window {E : ℝ} (h : windowExtra online W M K L N<E) :
    fogWindow online W M K L N E := by
  have hs : Set.Nonempty {x : ℝ | fogWindow online W M K L N x} :=
    ⟨89,sampled_necessary (value_bound _ _) _⟩
  obtain ⟨e,he,hg⟩ := exists_lt_of_csInf_lt hs h
  exact raise_window he hg.le

theorem higher_budget {E : ℝ} (h : optimalExtra online W M K L<E) :
    fogFits online W M K L E := by
  have hs : Set.Nonempty {x : ℝ | fogFits online W M K L x} := ⟨89,value_bound _ _⟩
  obtain ⟨e,he,hg⟩ := exists_lt_of_csInf_lt hs h
  exact raise_risk he hg.le

variable [Fintype I] [Fintype M] [Fintype K] [Fintype L]

theorem best_budget :
    fogFits online W M K L E ↔ optimalExtra online W M K L≤E :=
  ⟨floor_value,fun h => attained fun _ he =>
    higher_budget (h.trans_lt (lt_add_of_pos_right _ he))⟩

end Optimal

section ApproxOpt

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype I] [Fintype M] [Fintype K] [Fintype L]
variable [Nonempty M] [Nonempty K] [Nonempty L]
variable {online : Bool} {W : List I → Fog J H} {E : ℝ}

theorem least_attained (online : Bool) (W : List I → Fog J H)
    (M K L : Type) [Fintype M] [Fintype K] [Fintype L]
    [Nonempty M] [Nonempty K] [Nonempty L] :
    fogFits online W M K L (optimalExtra online W M K L) :=
  best_budget.mpr le_rfl

theorem window_limit :
    optimalExtra online W M K L≤E ↔ ∀ N,windowExtra online W M K L N≤E := by
  rw [←best_budget]
  refine ⟨fun he N => floor_window (sampled_necessary he N),?_⟩
  intro h
  apply (window_complete _ _ _ _ _ _).mpr
  intro n
  apply higher_window
  exact (h _).trans_lt (lt_add_of_pos_right _ (pix_pos n))

theorem optimal_supremum (online : Bool) (W : List I → Fog J H)
    (M K L : Type) [Fintype M] [Fintype K] [Fintype L]
    [Nonempty M] [Nonempty K] [Nonempty L] :
    optimalExtra online W M K L=⨆ N,windowExtra online W M K L N := by
  have he : ∀ N,windowExtra online W M K L N≤optimalExtra online W M K L :=
    window_limit.mp le_rfl
  exact le_antisymm (window_limit.mpr fun N => le_ciSup (f:=windowExtra online W M K L)
    ⟨_,by rintro _ ⟨k,rfl⟩;exact he k⟩ N) (ciSup_le he)

theorem horizon_gap {h : ℕ} {δ : ℝ} (hd : 0≤δ) (hw : fades W h δ) :
    windowExtra online W M K L (horizon online M h)≤optimalExtra online W M K L ∧
    optimalExtra online W M K L≤windowExtra online W M K L (horizon online M h)+48*δ := by
  refine ⟨window_limit.mp le_rfl _,best_budget.mp ?_⟩
  apply attained
  intro η hη
  rw [add_right_comm]
  exact sampled_sufficient hd hw (higher_window (lt_add_of_pos_right _ hη))

theorem exact_finite_test (online : Bool) (W : List I → Fog J H)
    (M K L : Type) [Fintype M] [Fintype K] [Fintype L]
    [Nonempty M] [Nonempty K] [Nonempty L] (E : ℝ) :
    E<optimalExtra online W M K L ↔
    ∃ n,¬fogWindow online W M K L (horizon online M n) (E+pix n) := by
  rw [←not_le,←best_budget,finite_failure]

end ApproxOpt

end Feedback

#print axioms Feedback.through_mono
#print axioms Feedback.through_writer
#print axioms Feedback.compact_plan
#print axioms Feedback.remove_slack
#print axioms Feedback.trial_local
#print axioms Feedback.trial_mono
#print axioms Feedback.trial_valid
#print axioms Feedback.protocol_limit
#print axioms Feedback.trial_from_cut
#print axioms Feedback.checks_required
#print axioms Feedback.wiring_finite
#print axioms Feedback.checked_many
#print axioms Feedback.checked_three
#print axioms Feedback.checked_scalar
#print axioms Feedback.window_complete
#print axioms Feedback.finite_failure
#print axioms Feedback.attained
#print axioms Feedback.raise_risk
#print axioms Feedback.raise_window
#print axioms Feedback.floor_sample
#print axioms Feedback.floor_value
#print axioms Feedback.floor_window
#print axioms Feedback.value_bound
#print axioms Feedback.higher_window
#print axioms Feedback.higher_budget
#print axioms Feedback.best_budget
#print axioms Feedback.least_attained
#print axioms Feedback.window_limit
#print axioms Feedback.optimal_supremum
#print axioms Feedback.horizon_gap
#print axioms Feedback.exact_finite_test

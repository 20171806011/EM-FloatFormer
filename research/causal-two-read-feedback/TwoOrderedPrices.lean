import TwoOrderedCuts

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section PanelPrices

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {A : Type} {F : A → Fog J H} {u : A → M} {E : ℝ}

def sampleFits (F : A → Fog J H) (u : A → M) (K L : Type) (E : ℝ) :=
  ∃ T : VectorTables J M K L,∀ i,fogCost (F i) (vectorRow T (u i))≤E

def samplePrices (F : A → Fog J H) (u : A → M) (K L : Type)
    [Fintype K] [Fintype L] (E : ℝ) :=
  if Fintype.card L=1 then ∀ i,64+baseW (F i)≤E
  else if Fintype.card K=1 then ∀ i,48+baseW (F i)≤E
  else if Fintype.card L=2 then ∀ i,baseW (F i)≤E
  else if Fintype.card L=3 then
    ∃ (j : M → K) (a : K),(∀ i,j (u i)≠a) ∧ halfPrices j u F E
  else
    ∃ D : Wiring M K L,(∀ i,keyed D (u i)) ∧ fogPrices D u F E

theorem fixed_half [Fintype K] [Fintype L] {W : A → Fog J H} {f : A → M}
    (hk : 2≤Fintype.card K) (hl : Fintype.card L≤3)
    (h : sampleFits W f K L E) :
    ∃ (j : M → K) (a : K),(∀ i,j (f i)≠a) ∧ halfPrices j f W E := by
  obtain ⟨D,hd⟩ := h
  by_cases hs : ∀ w,baseW (W w)-8≤E
  · obtain ⟨i⟩ := pair_embed hk
    refine ⟨fun _ => i true,i false,
      fun _ he => Bool.false_ne_true (i.injective he.symm),half_required (p:=4) (v:=fun _ => quietAxis J 4)
        (by norm_num) (fun _ => (quiet_norm (by norm_num)).le) (fun w => ?_)⟩
    rw [halfFee,quiet_inner]
    linarith only [hs w]
  push Not at hs
  obtain ⟨u,hu⟩ := hs
  have hc : E≤17 := by linarith only [hu,(base_range (W u)).2]
  have hg (w : A) := three_signs hl (W w) ((hd w).trans hc)
  obtain ⟨r,hr⟩ := split_trigger (W u) ((hd u).trans_lt (by linarith only [hu]))
  let p := busAmp D (gateAt D (f u) r)
  have hp : 4≤p ∧ p≤5 := paid_bounds _
  have hz : 0≤p := by linarith only [hp.1]
  refine ⟨(fun m => gateAt D m r),gateAt D (f u) (!r),
    fun w => gate_disjoint (hg u) (hg w) r,half_required hz (active_norm D r hz) (fun w => ?_)⟩
  have ha := active_bill (W w) D (f w) r hp (active_amp hl (hg u) (hg w) hr)
  have hb := loop_bill (W w) (opposite_loop hl (hg u) (hg w) hr)
  rw [halfFee]
  linarith only [ha,hb,two_bills (W w) D (f w) r,hd w]

end PanelPrices

section SampleLaw

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {A : Type} {F : A → Fog J H} {u : A → M} {E : ℝ}

theorem constant_sample {B C : Type} [Nonempty B] [Nonempty C]
    (j : B ↪ K) (l : C ↪ L) {T : VectorTables J Unit B C}
    (h : ∀ i,fogCost (F i) (vectorRow T ())≤E) (u : A → M) :
    sampleFits F u K L E := by
  let V := passTables (Function.Embedding.refl Unit) j l T
  let D : VectorTables J M K L := ⟨fun _ => V.first (),fun _ => V.hand (),
    V.second,V.save,V.decode⟩
  refine ⟨D,fun i => ?_⟩
  change fogCost (F i) (vectorRow (passTables (Function.Embedding.refl Unit) j l T) ((Function.Embedding.refl Unit) ()))≤E
  rw [pass_row]
  exact h i

variable [Fintype K] [Fintype L] [Nonempty K] [Nonempty L]

theorem sample_required (h : sampleFits F u K L E) :
    samplePrices F u K L E := by
  have h' := h
  obtain ⟨T,ht⟩ := h'
  have hk : 0<Fintype.card K := Fintype.card_pos
  have hl : 0<Fintype.card L := Fintype.card_pos
  unfold samplePrices
  split
  next he =>
    let _ := card_one_type L he
    exact fun i => (keep_none_lower _ T _).trans (ht i)
  split
  next he =>
    let _ := card_one_type K he
    exact fun i => (keep_y_lower _ T _).trans (ht i)
  split
  next he =>
    exact fun i => (keep_u_lower he.le _ T _).trans (ht i)
  split
  next he =>
    exact fixed_half (by omega) he.le h
  obtain ⟨D,X,hd,hx,_,hc⟩ := public_extract F u
    (Classical.choice (pair_embed (K:=K) (by omega)))
    (Classical.choice (four_embed (L:=L) (by omega))) ht
  exact ⟨D,hd,fog_cone_prices hx hc⟩

theorem sample_sufficient (h : samplePrices F u K L E) : sampleFits F u K L E := by
  have hk : 0<Fintype.card K := Fintype.card_pos
  have hl : 0<Fintype.card L := Fintype.card_pos
  unfold samplePrices at h
  split at h
  · exact constant_sample (oneEmb K) (oneEmb L) (T:=keepZero J)
      (fun i => (keep_zero_cost _).trans_le (h i)) _
  split at h
  · exact constant_sample (oneEmb K) (Classical.choice (pair_embed (by omega))) (T:=keepY J)
      (fun i => (keep_y_cost _).trans_le (h i)) _
  split at h
  · exact constant_sample (Classical.choice (pair_embed (by omega)))
      (Classical.choice (pair_embed (by omega))) (T:=keepU J)
      (fun i => (keep_u_formula _ (fun _ => staticPanel J)).trans_le (h i)) _
  split at h
  next he =>
    obtain ⟨j,a,hj,hp⟩ := h
    obtain ⟨X,hx,hc⟩ := half_adequate hp
    obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Option Bool)≤Fintype.card L by simp [he])
    exact ⟨shortTables hx.1 a q,fun i => (short_fog hx.1 q (hj i) _).trans (hc i)⟩
  obtain ⟨D,hd,hp⟩ := h
  obtain ⟨X,hx,hc⟩ := fog_from_prices hp
  exact ⟨coneTables hx.1,fun i => (fog_slack hx.1 _ (hd i)).trans (hc i)⟩

theorem sample_price_eq : sampleFits F u K L E ↔ samplePrices F u K L E :=
  ⟨sample_required,sample_sufficient⟩

end SampleLaw

section SampleTraining

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {A : Type} {F : A → Fog J H} {u : A → M} {E : ℝ}

variable [Fintype A] [Nonempty A] [Fintype K] [Fintype L]

def sampleBid (F : A → Fog J H) (u : A → M) (K L : Type)
    [Fintype K] [Fintype L] (k : ℕ) (E : ℝ) :=
  if Fintype.card L=1 then ∀ i,64+baseW (F i)≤E
  else if Fintype.card K=1 then ∀ i,48+baseW (F i)≤E
  else if Fintype.card L=2 then ∀ i,baseW (F i)≤E
  else if Fintype.card L=3 then
    ∃ (j : M → K) (a : K),(∀ i,j (u i)≠a) ∧ bidBound (halfGame j u F) k≤E
  else
    ∃ D : Wiring M K L,(∀ i,keyed D (u i)) ∧ bidBound (fogGame D u F) k≤E

theorem sample_bid (k : ℕ) (h : samplePrices F u K L E) : sampleBid F u K L k E := by
  unfold samplePrices at h
  unfold sampleBid
  split <;> rename_i h₁ <;> simp only [h₁,↓reduceIte] at h
  · exact h
  split <;> rename_i h₂ <;> simp only [h₂,↓reduceIte] at h
  · exact h
  split <;> rename_i h₃ <;> simp only [h₃,↓reduceIte] at h
  · exact h
  split <;> rename_i h₄ <;> simp only [h₄,↓reduceIte] at h
  · obtain ⟨j,a,hj,hp⟩ := h
    exact ⟨j,a,hj,half_required_bid k hp⟩
  obtain ⟨D,hd,hp⟩ := h
  exact ⟨D,hd,bulk_required k hp⟩

variable [Nonempty K] [Nonempty L]

theorem sample_deploy {k : ℕ} (h : sampleBid F u K L k E) :
    sampleFits F u K L (E+320*pix k) := by
  have hk : 0<Fintype.card K := Fintype.card_pos
  have hl : 0<Fintype.card L := Fintype.card_pos
  have hu : E≤E+320*pix k := le_add_of_nonneg_right (mul_nonneg (by norm_num) (pix_pos _).le)
  unfold sampleBid at h
  split at h
  · exact constant_sample (oneEmb K) (oneEmb L) (T:=keepZero J)
      (fun i => (keep_zero_cost _).trans_le ((h i).trans hu)) _
  split at h
  · exact constant_sample (oneEmb K) (Classical.choice (pair_embed (by omega))) (T:=keepY J)
      (fun i => (keep_y_cost _).trans_le ((h i).trans hu)) _
  split at h
  · exact constant_sample (Classical.choice (pair_embed (by omega)))
      (Classical.choice (pair_embed (by omega))) (T:=keepU J)
      (fun i => (keep_u_formula _ (fun _ => staticPanel J)).trans_le ((h i).trans hu)) _
  split at h
  next he =>
    obtain ⟨j,a,hj,hp⟩ := h
    obtain ⟨T,_,ht⟩ := half_issue k he.ge hj hp
    exact ⟨T,ht⟩
  obtain ⟨D,hd,hp⟩ := h
  obtain ⟨T,_,ht⟩ := bulk_issue k hd hp
  exact ⟨T,ht⟩

end SampleTraining

section OrderedCertificate

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}
variable {W : Action → Fog J H} {E : ℝ} {online : Bool} {b : I → Bool}

def orderedBid (W : Action → Fog J H) (M K L : Type)
    [Fintype M] [Fintype K] [Fintype L] (k : ℕ) (E : ℝ) :=
  ∃ G∈(wallGrid (Fintype.card M)).powerset,∃ hg : CutsIn G,
    let _ : Nonempty (Cell G × Bool) :=
      ⟨⟨0,Finset.mem_insert_self _ _⟩,false⟩
    routeDomain true G (Fintype.card M) ∧ sampleBid (panelAt W hg) Prod.fst K L k E

variable [Fintype M] [Fintype K] [Fintype L] [Nonempty K] [Nonempty L]

theorem ordered_price_eq (hw : axisSegments W) (hb : Function.Surjective b) :
    fogFits true (W ∘ axisAt b) M K L E ↔
    ∃ G∈(wallGrid (Fintype.card M)).powerset,∃ hg : CutsIn G,
      routeDomain true G (Fintype.card M) ∧ samplePrices (panelAt W hg) Prod.fst K L E := by
  rw [ordered_finite hw hb]
  simp only [←sample_price_eq,sampleFits,wallFits]

theorem ordered_required (hw : axisSegments W) (hb : Function.Surjective b) (k : ℕ)
    (h : fogFits true (W ∘ axisAt b) M K L E) : orderedBid W M K L k E := by
  obtain ⟨G,hg,hi,hd,hp⟩ := (ordered_price_eq hw hb).mp h
  let _ : Nonempty (Cell G × Bool) := ⟨⟨0,Finset.mem_insert_self _ _⟩,false⟩
  exact ⟨G,hg,hi,hd,sample_bid k hp⟩

theorem ordered_realize (hw : axisSegments W) (b : I → Bool) {k : ℕ}
    (h : orderedBid W M K L k E) :
    fogFits true (W ∘ axisAt b) M K L (E+320*pix k) := by
  obtain ⟨G,_,hi,hd,hp⟩ := h
  let _ : Nonempty (Cell G × Bool) := ⟨⟨0,Finset.mem_insert_self _ _⟩,false⟩
  exact wall_sufficient (hg:=hi) hw hd (sample_deploy hp) b

theorem ordered_coded (hw : axisSegments W) (b : I → Bool) {k : ℕ}
    (h : orderedBid W M K L k E) :
    codedAt true (W ∘ axisAt b) M K L k (E+440*pix k) := by
  have hh := global_round k (ordered_realize hw b h)
  rwa [show E+320*pix k+120*pix k=E+440*pix k by ring] at hh

end OrderedCertificate

section OrderedBest

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}
variable {W : Action → Fog J H} {E : ℝ} {online : Bool} {b : I → Bool}

variable [Fintype M] [Fintype K] [Fintype L] [Nonempty M] [Nonempty K] [Nonempty L]

omit [Fintype K] [Fintype L] [Nonempty M] [Nonempty K] [Nonempty L] in
theorem digit_law (hw : axisSegments W) (hb : Function.Surjective b) :
    fogFits online (W ∘ axisAt b) M K L E ↔
      fogFits online (W ∘ axisAt (id : Bool → Bool)) M K L E :=
  (ordered_memory hw hb).trans (ordered_memory hw Function.surjective_id).symm

theorem ordered_best (hw : axisSegments W) (hb : Function.Surjective b) :
    fogFits online (W ∘ axisAt b) M K L E ↔ optimalExtra online (W ∘ axisAt b) M K L≤E := by
  have he : optimalExtra online (W ∘ axisAt b) M K L=
      optimalExtra online (W ∘ axisAt (id : Bool → Bool)) M K L := by
    unfold optimalExtra
    congr 1
    exact Set.ext fun _ => digit_law hw hb
  rw [he,←best_budget]
  exact digit_law hw hb

theorem all_ordered (hw : axisSegments W) (hb : Function.Surjective b) :
    optimalExtra true (W ∘ axisAt b) M K L≤E ↔ ∀ k,orderedBid W M K L k E := by
  refine ⟨fun h k => ordered_required hw hb k ((ordered_best hw hb).mpr h),?_⟩
  intro h
  by_contra! he
  obtain ⟨k,hk⟩ := pick_depth
    (div_pos (sub_pos.mpr he) (by norm_num : (0:ℝ)<320))
  have hh := floor_value (ordered_realize hw b (h k))
  linarith only [hh,hk]

end OrderedBest

end Feedback

#print axioms Feedback.fixed_half
#print axioms Feedback.constant_sample
#print axioms Feedback.sample_required
#print axioms Feedback.sample_sufficient
#print axioms Feedback.sample_price_eq
#print axioms Feedback.sample_bid
#print axioms Feedback.sample_deploy
#print axioms Feedback.ordered_price_eq
#print axioms Feedback.ordered_required
#print axioms Feedback.ordered_realize
#print axioms Feedback.ordered_coded
#print axioms Feedback.digit_law
#print axioms Feedback.ordered_best
#print axioms Feedback.all_ordered

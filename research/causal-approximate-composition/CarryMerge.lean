import CarryBands

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M N H : Type} [Fintype I] [LinearOrder I] [Fintype M] [Fintype N] [Fintype H]
variable {q p : Law I} {c : I → ℝ} {b : ℝ} {h : M → I}

theorem top_required (full : ∀ i, 0 < q.p i) (u : Hits q p c b h) :
    topI q ∈ univ.image h := by
  have e := cdf_top p q
  obtain ⟨m,_,s⟩ := u _ (show 0 < cdf p (topI q) by rw [e];norm_num)
  refine mem_image.mpr ⟨m,mem_univ _,?_⟩
  rcases (le_topI q (h m)).eq_or_lt with d|d
  · exact d
  linarith [cdf_before q d,full (topI q),cdf_add q (topI q),cdf_top q q]

theorem hits_sub {g : N → I} (s : univ.image h ⊆ univ.image g) (v : Hits q p c b h) :
    Hits q p c b g := by
  intro i a
  obtain ⟨m,t⟩ := v i a
  obtain ⟨n,_,e⟩ := mem_image.mp (s (mem_image.mpr ⟨m,mem_univ _,rfl⟩))
  exact ⟨n,by rw [e];exact t⟩

theorem merge_width {C D : Law I → Prop} (full : ∀ i, 0 < q.p i) (o : Monotone c)
    (lc : ∀ p r, Weaker (⟨p,q⟩ : Pair I) (⟨r,q⟩ : Pair I) → C r → C p)
    (ld : ∀ p r, Weaker (⟨p,q⟩ : Pair I) (⟨r,q⟩ : Pair I) → D r → D p)
    (x : Feasible q c b C M) (y : Feasible q c b D N)
    (num : Fintype.card M + Fintype.card N ≤ Fintype.card H + 1) :
    Feasible q c b (fun p => C p ∧ D p) H := by
  obtain ⟨F,G,u,v⟩ := x
  obtain ⟨P,Q,s,t⟩ := y
  obtain ⟨f,rf⟩ := names_needed o u (q := q) (fun _ => le_rfl)
  obtain ⟨g,rg⟩ := names_needed o s (q := q) (fun _ => le_rfl)
  let A := univ.image f
  let B := univ.image g
  let S := A ∪ B
  have z : 0 < (A ∩ B).card :=
    card_pos.mpr ⟨topI q,mem_inter.mpr ⟨top_required full rf,top_required full rg⟩⟩
  have l : Fintype.card S ≤ Fintype.card H := by
    rw [Fintype.card_coe]
    have a : A.card ≤ Fintype.card M := card_image_le.trans_eq card_univ
    have d : B.card ≤ Fintype.card N := card_image_le.trans_eq card_univ
    have r : S.card + (A ∩ B).card = A.card + B.card := card_union_add_card_inter _ _
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le l
  let h := Function.extend e (fun i : S => i.1) (fun _ => topI q)
  have j : S ⊆ univ.image h := by
    intro i di
    exact mem_image.mpr ⟨e ⟨i,di⟩,mem_univ _,e.injective.extend_apply _ _ _⟩
  have v₁ := hits_sub (g := h) (show A ⊆ univ.image h from fun _ d => j (mem_union.mpr (.inl d))) rf
  have v₂ := hits_sub (g := h) (show B ⊆ univ.image h from fun _ d => j (mem_union.mpr (.inr d))) rg
  obtain ⟨k,L,_,b',_,a⟩ := best_thresholds o full ⟨_,v₁⟩
  exact ⟨pureLaw ∘ k,L,b',lc _ _ (a _ v₁) v,ld _ _ (a _ v₂) t⟩

end Carry

#print axioms Carry.top_required
#print axioms Carry.hits_sub
#print axioms Carry.merge_width

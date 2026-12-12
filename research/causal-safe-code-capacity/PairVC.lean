import Projection
namespace Reveal
open Finset
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {C : Book J} {x y : Truth J}

omit [Fintype J] [DecidableEq J] [DecidableEq K] in
theorem view_chain (h : Chain C) (f : K → J) : Chain (C.image (view f)) := by
  obtain ⟨z,m,k⟩ := h
  refine ⟨_,mem_image_of_mem _ m,?_⟩
  intro a ha b hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  rcases k _ hu _ hv with p|q
  · exact Or.inl (keeps_view f _ _ _ p)
  · exact Or.inr (keeps_view f _ _ _ q)

omit [Fintype J] [DecidableEq J] in
theorem vc_chain (h : Chain C) {f : K → J} (g : Shattered C f) : Fintype.card K≤1 := by
  have p := chain_size (view_chain h f)
  rw [g.2,cube_size] at p
  by_contra! big
  have g0 := exponential (show 2≤Fintype.card K by omega)
  omega

omit [Fintype J] [DecidableEq J] in
theorem witnesses2 (hx : x∈C) (hy : y∈C) (h : Covers C x y) (off : ¬Chain C) :
    ∃ f : Fin 2 → J, Shattered C f := by
  have fail : ¬∀ a∈C, ∀ b∈C, Axis x a b := fun yes => off ⟨x,hx,yes⟩
  unfold Axis Between at fail
  push Not at fail
  obtain ⟨a,ha,b,hb,⟨i,bi,ai⟩,⟨j,aj,bj⟩⟩ := fail
  have ne : i≠j := by intro e;subst j;exact ai aj.symm
  have yi : y i≠x i := fun e => ai (h _ ha i e.symm)
  have yj : y j≠x j := fun e => bj (h _ hb j e.symm)
  let f : Fin 2 → J := fun u => if u=0 then i else j
  have inj : Function.Injective f := by
    intro u v g
    by_cases z : u=0 <;> by_cases w : v=0 <;> simp [f,z,w,ne,Ne.symm ne] at g <;> omega
  refine ⟨f,inj,eq_univ_of_forall ?_⟩
  intro z
  have get (w : Truth J) (p : w∈C) (u : w i=z 0) (v : w j=z 1) : z∈C.image (view f) := by
    apply mem_image.mpr
    refine ⟨w,p,?_⟩
    funext k
    have split : k=0 ∨ k=1 := by omega
    rcases split with rfl|rfl
    · exact u
    · exact v
  by_cases s : x i=z 0
  · by_cases t : x j=z 1
    · exact get x hx s t
    exact get b hb (bi.symm.trans s) (opposite _ _ _ bj.symm t)
  by_cases t : x j=z 1
  · exact get a ha (opposite _ _ _ ai.symm s) (aj.symm.trans t)
  exact get y hy (opposite _ _ _ yi.symm s) (opposite _ _ _ yj.symm t)

omit [Fintype J] [DecidableEq J] in
theorem vc_two_iff (span : Bridge C) :
    (∃ f : Fin 2 → J, Shattered C f) ↔ ¬Chain C := by
  obtain ⟨x,hx,y,hy,h⟩ := span
  refine ⟨?_,witnesses2 hx hy h⟩
  rintro ⟨g,sh⟩ line
  have k := vc_chain line sh
  rw [Fintype.card_fin] at k
  omega

theorem maximal_four_vc (ok : Wide C) (live : C.Nonempty)
    (dim : width C=4) (size : C.card=6) :
    ∃ f : Fin 2 → J, Shattered C f := by
  apply (vc_two_iff (ok C (Subset.refl _) live dim.ge)).mpr
  intro line
  have k := line_count line
  omega

theorem two_all_widths (J : Type) [Fintype J] [DecidableEq J] (big : 2≤Fintype.card J) :
    ∃ S : Book J, S.Nonempty ∧ width S=Fintype.card J ∧ Triple S ∧
      ∃ f : Fin 2 → J, Shattered S f := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 2)≤Fintype.card J by rwa [Fintype.card_fin])
  let g : J → Fin 2 := Function.extend f id (fun _ => 0)
  let S := (univ : Book (Fin 2)).image (view g)
  have live : S.Nonempty := univ_nonempty.image _
  have e : active S=univ := by
    apply eq_univ_of_forall
    intro j
    apply (in_active _).mpr
    have m (b : Bool) : (fun _ : J => b)∈S :=
      mem_image.mpr ⟨fun _ => b,mem_univ _,rfl⟩
    exact ⟨_,m false,_,m true,by simp⟩
  refine ⟨S,live,by rw [←active_card live,e,card_univ],
    maps_triples (keeps_view g) ((full_rich _).mpr (by simp)),f,f.injective,eq_univ_of_forall ?_⟩
  intro z
  apply mem_image.mpr
  refine ⟨view g z,mem_image_of_mem _ (mem_univ _),?_⟩
  funext i
  have t : g (f i)=i := f.injective.extend_apply _ _ _
  change z (g (f i))=z i
  rw [t]

#print axioms view_chain
#print axioms vc_chain
#print axioms witnesses2
#print axioms vc_two_iff
#print axioms maximal_four_vc
#print axioms two_all_widths
end Reveal

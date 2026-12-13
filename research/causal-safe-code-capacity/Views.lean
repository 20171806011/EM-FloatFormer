import Sizes
namespace Reveal
open Finset
variable {J K : Type} [Fintype J] [Fintype K]
variable {C : Book J} {e : Truth J → Truth K}

/-- A projection can identify words without destroying betweenness. -/
def Keeps (e : Truth J → Truth K) :=
  ∀ a b c, Between a b c → Between (e a) (e b) (e c)

omit [Fintype J] in
theorem maps_triples (h : Keeps e) (ok : Triple C) : Triple (C.image e) := by
  intro u x v y w z
  obtain ⟨a,ha,rfl⟩ := mem_image.mp x
  obtain ⟨b,hb,rfl⟩ := mem_image.mp y
  obtain ⟨c,hc,rfl⟩ := mem_image.mp z
  rcases ok _ ha _ hb _ hc with g|g|g
  · exact Or.inl (h _ _ _ g)
  · exact Or.inr (Or.inl (h _ _ _ g))
  · exact Or.inr (Or.inr (h _ _ _ g))

variable [DecidableEq J] [DecidableEq K]

theorem maps_wide (h : Keeps e)
    (cheap : ∀ S : Book J, S.Nonempty → width (S.image e)≤width S)
    (ok : Wide C) : Wide (C.image e) := by
  intro H sub live big
  obtain ⟨S,inside,rfl⟩ := subset_image_iff.mp sub
  have ne : S.Nonempty := image_nonempty.mp live
  obtain ⟨x,m,y,n,span⟩ := ok S inside ne (big.trans (cheap _ ne))
  refine ⟨e x,mem_image_of_mem e m,e y,mem_image_of_mem e n,?_⟩
  intro v k
  obtain ⟨z,l,rfl⟩ := mem_image.mp k
  exact h _ _ _ (span z l)

def view (f : K → J) (w : Truth J) : Truth K := fun k => w (f k)

omit [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem keeps_view (f : K → J) : Keeps (view f) :=
  fun _ _ _ g k => g (f k)

theorem view_width {f : K → J} (inj : Function.Injective f) (live : C.Nonempty) :
    width (C.image (view f))≤width C := by
  have sub : (active (C.image (view f))).image f ⊆ active C := by
    intro j m
    obtain ⟨k,g,rfl⟩ := mem_image.mp m
    obtain ⟨a,p,b,q,l⟩ := (in_active _).mp g
    obtain ⟨u,hu,rfl⟩ := mem_image.mp p
    obtain ⟨v,hv,rfl⟩ := mem_image.mp q
    exact (in_active _).mpr ⟨u,hu,v,hv,l⟩
  have n := card_le_card sub
  rw [card_image_of_injective _ inj,active_card live,active_card (live.image _)] at n
  exact n

theorem projects {f : K → J} (inj : Function.Injective f) (ok : Wide C) :
    Wide (C.image (view f)) :=
  maps_wide (keeps_view f) (fun _ h => view_width inj h) ok

noncomputable def pad (f : J → K) (w : Truth J) : Truth K :=
  Function.extend f w (fun _ => false)

variable {f : J → K}

omit [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem reads_back (inj : Function.Injective f) (w : Truth J) (j : J) :
    pad f w (f j)=w j := inj.extend_apply _ _ _

omit [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem pad_inj (inj : Function.Injective f) : Function.Injective (pad f) := by
  intro u v g
  funext j
  rw [←reads_back inj u j,←reads_back inj v j,g]

omit [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem keeps_pad (inj : Function.Injective f) : Keeps (pad f) := by
  intro a b c h k e
  by_cases hit : ∃ j, f j=k
  · obtain ⟨i,rfl⟩ := hit
    rw [reads_back inj,reads_back inj] at e ⊢
    exact h _ e
  simp only [pad,Function.extend_apply' _ _ _ hit]

theorem pad_width (inj : Function.Injective f) (live : C.Nonempty) :
    width (C.image (pad f))=width C := by
  have eq : active (C.image (pad f))=(active C).image f := by
    ext k
    constructor
    · intro m
      obtain ⟨a,p,b,q,e⟩ := (in_active _).mp m
      obtain ⟨u,hu,rfl⟩ := mem_image.mp p
      obtain ⟨v,hv,rfl⟩ := mem_image.mp q
      by_cases hit : ∃ i, f i=k
      · obtain ⟨j,rfl⟩ := hit
        rw [reads_back inj,reads_back inj] at e
        exact mem_image.mpr ⟨j,(in_active _).mpr ⟨u,hu,v,hv,e⟩,rfl⟩
      simp only [pad,Function.extend_apply' _ _ _ hit,ne_eq,not_true_eq_false] at e
    · intro m
      obtain ⟨i,g,rfl⟩ := mem_image.mp m
      obtain ⟨u,hu,v,hv,e⟩ := (in_active _).mp g
      exact (in_active _).mpr ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,
        by rwa [reads_back inj,reads_back inj]⟩
  rw [←active_card (live.image _),eq,card_image_of_injective _ inj,active_card live]

theorem padded_wide (inj : Function.Injective f) (ok : Wide C) :
    Wide (C.image (pad f)) :=
  maps_wide (keeps_pad inj) (fun _ h => (pad_width inj h).le) ok

#print axioms maps_triples
#print axioms maps_wide
#print axioms keeps_view
#print axioms view_width
#print axioms projects
#print axioms reads_back
#print axioms pad_inj
#print axioms keeps_pad
#print axioms pad_width
#print axioms padded_wide
end Reveal

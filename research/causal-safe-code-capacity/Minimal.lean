import Width
import Deal
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {S H : Book J}

def Singles (H : Book J) :=
  ∀ u∈H, ∃ p, p∉ideal u ∧ ∀ v∈H, v≠u → p∈ideal v

theorem same_span (sub : H⊆S) (eq : flats H=flats S) (yes : Bridge H) : Bridge S := by
  obtain ⟨x,h,y,g,m⟩ := yes
  refine ⟨x,sub h,y,sub g,?_⟩
  intro z a j b
  have hit : (j,x j)∈flats H :=
    (in_flats _ _).mpr fun w t => (belongs _ _ _).mpr (m w t j b)
  rw [eq] at hit
  exact (belongs _ _ _).mp (sub_flat a hit)

omit [Fintype J] [DecidableEq J] in
theorem misses {a b : Truth J} (no : ¬Bridge H) (x : a∈H) (y : b∈H) :
    ∃ c∈H, c≠a ∧ c≠b := by
  by_contra! h
  apply no
  refine ⟨a,x,b,y,?_⟩
  intro c z j e
  by_cases ca : c=a
  · rw [ca]
  · rw [h c z ca,e]

/-- Minimize only the support preserving all common positions. The original
process below will still range over EVERY word in the codebook. -/
theorem extract (live : S.Nonempty) (no : ¬Bridge S) :
    ∃ H : Book J, H⊆S ∧ flats H=flats S ∧ H.Nonempty ∧ ¬Bridge H ∧ Singles H := by
  classical
  let F := S.powerset.filter fun B => B.Nonempty ∧ flats B=flats S
  have nonempty : F.Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),live,rfl⟩⟩
  obtain ⟨H,ok,best⟩ := exists_min_image F card nonempty
  obtain ⟨small,ne,eq⟩ := mem_filter.mp ok
  have sub := mem_powerset.mp small
  have bad : ¬Bridge H := fun t => no (same_span sub eq t)
  refine ⟨H,sub,eq,ne,bad,?_⟩
  intro u m
  have missing : ¬ flats (H.erase u) ⊆ flats H := by
    intro incl
    obtain ⟨v,g,e,_⟩ := misses bad m m
    have hit : H.erase u∈F := mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) sub),⟨v,mem_erase.mpr ⟨e,g⟩⟩,
        (Subset.antisymm incl (smaller (erase_subset _ _))).trans eq⟩
    exact (card_erase_lt_of_mem m).not_ge (best _ hit)
  obtain ⟨p,d⟩ := sdiff_nonempty.mpr missing
  obtain ⟨good,fail⟩ := mem_sdiff.mp d
  have rest (v : Truth J) (g : v∈H) (e : v≠u) : p∈ideal v :=
    sub_flat (mem_erase.mpr ⟨e,g⟩) good
  refine ⟨p,?_,rest⟩
  intro yes
  apply fail
  apply (in_flats _ _).mpr
  intro v g
  by_cases e : v=u
  · rwa [e]
  exact rest v g e

omit [DecidableEq J] in
theorem trio_bad {a b c : Truth J} (bad : ¬Bridge (trio a b c)) :
    ¬Between b c a ∧ ¬Between a c b ∧ ¬Between a b c := by
  have entry (x y z : Truth J) (x0 : x∈trio a b c) (y0 : y∈trio a b c)
      (small : ∀ w∈trio a b c, w=x ∨ w=y ∨ w=z) : ¬Between x y z := by
    intro h
    apply bad
    refine ⟨x,x0,y,y0,?_⟩
    intro w m j e
    rcases small w m with rfl|rfl|rfl
    · rfl
    · exact e.symm
    · exact h j e
  constructor
  · exact entry b c a (by simp [trio]) (by simp [trio]) (by simp [trio])
  constructor
  · exact entry a c b (by simp [trio]) (by simp [trio]) (by simp [trio])
  · exact entry a b c (by simp [trio]) (by simp [trio]) (by simp [trio])

theorem trio_equal (a b c : Truth J) : flats (trio a b c)=fixed a b c := by
  ext p
  simp only [in_flats,trio,mem_insert,mem_singleton,fixed,mem_inter]
  grind

#print axioms same_span
#print axioms misses
#print axioms extract
#print axioms trio_bad
#print axioms trio_equal
end Reveal

import Stream
namespace Select
open Finset
variable {I U : Type} [DecidableEq I]

variable {x y : World I} {M : Machine I U} {u : U} {k r : ℕ}

def compatible (x y : World I) :=
  x.1=y.1 ∧ (x.2⊆y.2 ∨ y.2⊆x.2)

def continuation (M : Machine I U) (u : U) (x : World I) (k : ℕ) :=
  ∀ w, w.length≤k → active (after x w) →
    honest (after x w) (M.read (w.foldl M.step u))

/-- Revoke exactly the common eligible addresses. When neither side
contains the other, both histories remain legal and have disjoint witnesses. -/
theorem forced_chain (ax : active x) (ay : active y) (hx : continuation M u x k)
    (hy : continuation M u y k) (small : (x.2 ∩ y.2).card≤k) :
    compatible x y := by
  have old (z : World I) (l : active z) (h : continuation M u z k) :
      honest z (M.read u) := by
    simpa [empty_word] using h [] (by simp) (by simpa [empty_word] using l)
  refine ⟨(old _ ax hx).1.symm.trans (old _ ay hy).1,?_⟩
  by_contra! no
  let w := (x.2 ∩ y.2).toList
  have len : w.length≤k := by simpa [w] using small
  have eq : w.toFinset=x.2∩y.2 := by simp [w]
  have a : active (after x w) := by
    simp only [active,after,eq,sdiff_nonempty]
    exact fun h => no.1 (fun i m => (mem_inter.mp (h m)).2)
  have b : active (after y w) := by
    simp only [active,after,eq,sdiff_nonempty]
    exact fun h => no.2 (fun i m => (mem_inter.mp (h m)).1)
  obtain ⟨left,ne⟩ := mem_sdiff.mp (hx w len a).2
  have right := (mem_sdiff.mp (hy w len b).2).1
  rw [eq] at ne
  exact ne (mem_inter.mpr ⟨left,right⟩)

theorem same_layer (ok : bounded M k) (hr : 0<r) (limit : r≤k+1)
    (a : x.2.card=r) (b : y.2.card=r) (same : M.start x=M.start y) : x=y := by
  have hx : continuation M (M.start x) x k := fun w => ok x w
  have hy : continuation M (M.start x) y k := by rw [same]; exact fun w => ok y w
  have av : active x := card_pos.mp (by omega)
  have bv : active y := card_pos.mp (by omega)
  have sign : x.1=y.1 := by
    have c := hx [] (by simp) (by simpa [empty_word] using av)
    have d := hy [] (by simp) (by simpa [empty_word] using bv)
    exact c.1.symm.trans d.1
  refine Prod.ext sign ?_
  by_cases sub : x.2⊆y.2
  · exact eq_of_subset_of_card_le sub (by omega)
  have lt : (x.2∩y.2).card<x.2.card := by
    apply card_lt_card
    rw [ssubset_iff_subset_ne]
    exact ⟨inter_subset_left,fun eq => sub (eq ▸ inter_subset_right)⟩
  rcases (forced_chain av bv hx hy (by omega)).2 with h|h
  · contradiction
  · exact (eq_of_subset_of_card_le h (by omega)).symm

theorem layer_lower [Fintype I] [Fintype U] (ok : bounded M k)
    (hr : 0<r) (limit : r≤k+1) :
    2*(Fintype.card I).choose r≤Fintype.card U := by
  let f (z : Bool × {S : Finset I // S.card=r}) := M.start (z.1,z.2.val)
  have inj : Function.Injective f := by
    intro z t e
    have g := same_layer (x:=(z.1,z.2.val)) (y:=(t.1,t.2.val)) ok hr limit
      z.2.property t.2.property e
    simp only [Prod.mk.injEq] at g
    exact Prod.ext g.1 (Subtype.ext g.2)
  simpa only [Fintype.card_prod,Fintype.card_finset_len,Fintype.card_bool]
    using Fintype.card_le_of_injective f inj

#print axioms forced_chain
#print axioms same_layer
#print axioms layer_lower
end Select

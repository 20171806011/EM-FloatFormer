import ReadFloor
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {k R L : ℕ} {M : Calendar k} {p : Choice (World k) (Gate k)}
variable {i : Addr k}

theorem missed_width (ok : Deploy M R L p)
    (miss : ¬sees M (extract p (quiet i)) i) :
    4≤width (cell (induced (apparatus M) p) (quiet i) (close M)) := by
  let P := induced (apparatus M) p
  have cell_hit (z : Payload) : word (i,z)∈cell P (quiet i) (close M) := by
    apply (in_cell _ _ _ _).mpr
    refine ⟨(i,z),?_,rfl⟩
    exact compare_answers ok.1 (by unfold deadline;omega) (masked_until miss z)
  let put : Payload → Wire k := Sum.inr
  have sub : univ.image put ⊆ univ \ ready P (quiet i) (close M) := by
    intro j m
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    have agree := (mem_filter.mp h).2
    let y : Payload := (!z.1,z.2)
    have eq := (agree _ (cell_hit z)).trans (agree _ (cell_hit y)).symm
    have ne : z≠y := by
      intro e
      have bad := congrArg Prod.fst e
      simp [y] at bad
    simp [word,put,ne] at eq
  have b := card_le_card sub
  have inject : Function.Injective put := fun _ _ h => Sum.inr.inj h
  rw [card_image_of_injective _ inject,card_univ] at b
  rw [directions]
  exact (by decide : 4≤Fintype.card Payload).trans b

theorem early_read (ok : Deploy M R 0 p) (i : Addr k) :
    sees M (extract p (quiet i)) i := by
  by_contra miss
  have g := missed_width ok miss
  have live : (portion (apparatus M) univ).Nonempty :=
    ⟨_,(induced (apparatus M) p).inside (quiet i)⟩
  have h := (schedule_floor live ok.2).2 (quiet i) (close M) (by unfold deadline;omega)
  simp only [flatSupply,one_mul,deadline] at h
  omega

theorem early_available (ok : Active M R 0) : available M := by
  obtain ⟨p,g⟩ := ok
  intro i
  exact route_menu (route_legal g _) (early_read g i)

theorem common_cover (ok : FixedRead M R 0) : Cover M R := by
  obtain ⟨p,fixed,g⟩ := ok
  let x := quiet (k:=k) (fun _ => false)
  refine ⟨extract p x,route_legal g x,?_,?_⟩
  · intro i
    have e : extract p x=extract p (quiet i) :=
      funext (fun j => fixed x (quiet i) (k+j))
    rw [e]
    exact early_read g i
  have cost := reads_of_quiet g (fun _ => false)
  unfold x
  omega

theorem cover_floor (ok : Cover M R) : k+2≤R := by
  obtain ⟨u,_,covers,price⟩ := ok
  have g := any_gate (covers (fun _ => false))
  omega

#print axioms missed_width
#print axioms early_read
#print axioms early_available
#print axioms common_cover
#print axioms cover_floor
end Reveal.Acquire

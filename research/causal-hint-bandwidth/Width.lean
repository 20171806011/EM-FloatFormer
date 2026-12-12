import Protect
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {C S H : Book J} {P : Process C X O} {t T : ℕ}

/-- Lit positions safe on every compatible target. Only nonempty supports count. -/
def flats (S : Book J) : Board J := univ.filter (fun p => ∀ w∈S, p∈ideal w)

def width (S : Book J) := Fintype.card J-(flats S).card

def Bridge (S : Book J) := ∃ u∈S, ∃ v∈S, ∀ w∈S, Between u v w

def Wide (C : Book J) := ∀ S : Book J, S⊆C → S.Nonempty → 4≤width S → Bridge S

def NoPrice (C : Book J) (O : Type) :=
  ∀ (X : Type) (P : Process C X O) T, (∃ q, Terminal P T q) → Feasible P T 0

def OneTest (C : Book J) (O : Type) :=
  ∀ (X : Type) (P : Process C X O) T, Feasible P T 1 → Feasible P T 0

theorem restrict_one (h : NoPrice C O) : OneTest C O := by
  rintro X P T ⟨q,g,_⟩
  exact h X P T ⟨q,g⟩

theorem in_flats (S : Book J) (p : J × Bool) :
    p∈flats S ↔ ∀ w∈S, p∈ideal w := by simp [flats]

theorem sub_flat {w : Truth J} (m : w∈S) : flats S ⊆ ideal w :=
  fun p h => (in_flats S p).mp h _ m

theorem smaller (sub : S⊆H) : flats H ⊆ flats S :=
  fun _ h => (in_flats _ _).mpr fun w g => (in_flats _ _).mp h w (sub g)

theorem balance (ne : S.Nonempty) : (flats S).card+width S=Fintype.card J := by
  obtain ⟨w,h⟩ := ne
  have a := card_le_card (sub_flat h)
  rw [size] at a
  unfold width
  omega

theorem directions (P : Process C X O) (x : X) (t : ℕ) :
    width (cell P x t)=(univ \ ready P x t).card := by
  classical
  have s : flats (cell P x t) = (ready P x t).image (fun j => (j,P.goal x j)) := by
    ext ⟨j,b⟩
    rw [in_flats,mem_image]
    constructor
    · intro h
      have eq := (belongs _ _ _).mp (h _ (member P x t))
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,fun w g =>
        ((belongs _ _ _).mp (h w g)).trans eq.symm⟩,Prod.ext rfl eq⟩
    · rintro ⟨k,h,e⟩ w g
      have i : k=j := congrArg Prod.fst e
      subst k
      exact (belongs _ _ _).mpr (((mem_filter.mp h).2 w g).trans (congrArg Prod.snd e))
  have inj : Function.Injective (fun j => (j,P.goal x j)) :=
    fun _ _ h => congrArg Prod.fst h
  rw [width,s,card_image_of_injective _ inj,card_sdiff_of_subset (subset_univ _),card_univ]

open scoped Classical
theorem bridge_bound {q : Policy X J} (ok : Terminal P T q) {x : X} (a : t≤T)
    (spans : Bridge (cell P x t)) : width (cell P x t) ≤ T-t := by
  obtain ⟨u,h,v,g,bounds⟩ := spans
  have sub : univ \ ready P x t ⊆ diff u v := by
    intro j m
    apply (in_diff _ _ _).mpr
    intro eq
    apply (mem_sdiff.mp m).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro w hit
    exact (bounds _ hit j eq).trans (bounds _ (member P x t) j eq).symm
  rw [directions]
  apply (card_le_card sub).trans
  obtain ⟨y,fy,rfl⟩ := (mem_filter.mp h).2
  obtain ⟨z,fz,rfl⟩ := (mem_filter.mp g).2
  have both : same P t y z := fun r m => (fy r m).symm.trans (fz r m)
  have lim := common_bound ok a both
  rw [doubled] at lim
  omega

theorem finish_safe {q : Policy X J} (ok : Terminal P T q)
    (enough : ∀ x t, t≤T → width (cell P x t)≤T-t) : Feasible P T 0 := by
  refine ⟨shield P,?_,?_⟩
  · constructor
    · intro t x y h
      unfold shield
      rw [← same_jobs h]
      apply image_congr
      intro j m
      have active := safe_job (stable P x) _ m
      have l : P.goal y ∈ cell P x t := by rw [same_cell h];exact member _ _ _
      exact Prod.ext rfl ((mem_filter.mp active).2 _ l).symm
    · intro x
      simp [shield,serve,write]
    · exact fun x t _ => one_step _ _ _
    · intro x
      have all := service_end (R:=ready P x) (write_floor ok x) (by
        intro t h;rw [← directions];exact enough x t h)
      rw [shield,all]
      rfl
  · intro x t _
    have sub : shield P x t ⊆ ideal (P.goal x) := image_subset_image (subset_univ _)
    simp [sdiff_eq_empty_iff_subset.mpr sub]

#print axioms restrict_one
#print axioms in_flats
#print axioms sub_flat
#print axioms smaller
#print axioms balance
#print axioms directions
#print axioms bridge_bound
#print axioms finish_safe
end Reveal

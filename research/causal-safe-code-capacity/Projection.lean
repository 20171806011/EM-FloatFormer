import Capacity
namespace Reveal
open Finset
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {C : Book J} {f : K → J}

/-- Coordinate projection, with distinct locations. K is the actual set of
tested coordinates, not a collection of repeated or aggregated features. -/
def Shattered (C : Book J) (f : K → J) :=
  Function.Injective f ∧ C.image (view f)=univ

theorem exponential {n : ℕ} (h : 2≤n) : n+1<2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [Nat.pow_succ]
    omega

theorem full_binary (J : Type) [Fintype J] [DecidableEq J] :
    Wide (univ : Book J) ↔ Fintype.card J≤3 := by
  constructor
  · intro ok
    have up := binary_cap univ_nonempty ok
    rw [cube_size,cube_width] at up
    by_contra! big
    have more := exponential (show 2≤Fintype.card J by omega)
    by_cases eq : Fintype.card J=4
    · rw [eq] at up
      exact (by decide : ¬2^4≤capacity2 4) up
    rw [large2 _ (by omega)] at up
    omega
  exact fun h => atMostThree ((cube_width J).le.trans h)

theorem full_rich (J : Type) [Fintype J] [DecidableEq J] :
    Triple (univ : Book J) ↔ Fintype.card J≤2 := by
  constructor
  · intro ok
    have up := rich_cap univ_nonempty ok
    rw [cube_size,cube_width] at up
    by_contra! big
    have more := exponential (show 2≤Fintype.card J by omega)
    rw [large3 _ (by omega)] at up
    omega
  exact fun h => atMostTwo ((cube_width J).le.trans h)

theorem vc_binary (ok : Wide C) (sh : Shattered C f) : Fintype.card K≤3 := by
  have p := projects sh.1 ok
  rw [sh.2] at p
  exact (full_binary _).mp p

omit [Fintype J] [DecidableEq J] in
theorem vc_rich (ok : Triple C) (sh : Shattered C f) : Fintype.card K≤2 := by
  have p := maps_triples (keeps_view f) ok
  rw [sh.2] at p
  exact (full_rich _).mp p

theorem full_face {n : ℕ} (live : C.Nonempty) (dim : width C=n) (size : C.card=2^n) :
    ∃ f : Fin n → J, Shattered C f := by
  let e : Fin n ≃ ↥(active C) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_coe,active_card live,dim])
  let g := fun i => (e i).val
  have inj : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  have unique : Set.InjOn (view g) (↑C : Set (Truth J)) := by
    intro a m b p h
    funext j
    by_cases hit : j∈active C
    · obtain ⟨i,k⟩ := e.surjective ⟨j,hit⟩
      have eq : g i=j := congrArg Subtype.val k
      rw [←eq]
      exact congrFun h i
    exact fixed_at hit m p
  refine ⟨g,inj,eq_univ_of_card _ ?_⟩
  rw [card_image_of_injOn unique,size,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem vc_three_iff (ok : Wide C) (live : C.Nonempty) :
    (∃ f : Fin 3 → J, Shattered C f) ↔ width C=3 ∧ C.card=8 := by
  constructor
  · rintro ⟨g,sh⟩
    have dim := view_width sh.1 live
    have n := card_image_le (s:=C) (f:=view g)
    rw [sh.2,cube_width,Fintype.card_fin] at dim
    rw [sh.2,cube_size,Fintype.card_fin] at n
    have up := binary_cap live ok
    by_cases large : 5≤width C
    · have bad := vc_rich (tall ok live large) sh
      rw [Fintype.card_fin] at bad
      omega
    by_cases four : width C=4
    · have bad := six ok live four
      omega
    have e : width C=3 := by omega
    rw [e,show capacity2 3=8 by decide] at up
    exact ⟨e,by omega⟩
  · rintro ⟨dim,n⟩
    exact full_face live dim n

def repeatFirst (i : Fin 4) : Fin 3 := if i.val<2 then 0 else if i.val=2 then 1 else 2

theorem repeated_not_projection :
    Wide (univ : Book (Fin 3)) ∧ ¬Wide ((univ : Book (Fin 3)).image (view repeatFirst)) := by
  refine ⟨(full_binary _).mpr (by simp),?_⟩
  intro h
  let L := trio (bitword 3) (bitword 4) (bitword 8)
  have sub : L⊆(univ : Book (Fin 3)).image (view repeatFirst) := by
    unfold L trio
    apply insert_subset
    · decide +kernel
    apply insert_subset
    · decide +kernel
    apply singleton_subset_iff.mpr
    decide +kernel
  have good := h L sub (by decide +kernel) (by decide +kernel)
  have no : ¬Bridge L := by
    unfold L Bridge Between
    decide +kernel
  exact no good

#print axioms exponential
#print axioms full_binary
#print axioms full_rich
#print axioms vc_binary
#print axioms vc_rich
#print axioms full_face
#print axioms vc_three_iff
#print axioms repeated_not_projection
end Reveal

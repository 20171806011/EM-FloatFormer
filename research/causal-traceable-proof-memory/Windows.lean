import Projection
namespace Sealed
open Finset
noncomputable section
variable {m L : ℕ}

abbrev Window (m : ℕ) := {s : Finset (Fin m) // s.Nonempty}
abbrev Seed (m : ℕ) := Fin m → Bool
abbrev Tape (m : ℕ) := Window m → Bool
def basis (j : Fin m) : Window m := ⟨{j},singleton_nonempty j⟩

theorem windows (m : ℕ) : Fintype.card (Window m)=2^m-1 := by
  have e : univ.filter (fun s : Finset (Fin m) => s.Nonempty)=univ.erase ∅ := by
    ext x; simp [nonempty_iff_ne_empty]
  unfold Window
  rw [Fintype.card_subtype,e,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_finset,Fintype.card_fin]

theorem has_window (pos : 0<m) : Nonempty (Window m) := ⟨basis ⟨0,pos⟩⟩

def parityList (z : Seed m) : List (Fin m) → Bool
  | [] => false
  | i::q => z i ^^ parityList z q

def parity (z : Seed m) (i : Window m) := parityList z i.val.toList

theorem singleton_parity (z : Seed m) (j : Fin m) : parity z (basis j)=z j := by
  simp [basis,parity,parityList]

def freePattern (g η : Tape m) : Pattern (Window m) := fun i => (g i,η i)
def codedPattern (z : Seed m) (η : Tape m) := freePattern (parity z) η

def coded (m : ℕ) : Domain (Window m) :=
  fun x => ∃ z : Seed m, ∀ i, (x i).1=parity z i

theorem free_supported (x : Pattern (Window m)) :
    ∃ g η, x=freePattern g η :=
  ⟨fun i => (x i).1,fun i => (x i).2,rfl⟩

theorem coded_supported (x : Pattern (Window m)) :
    coded m x ↔ ∃ z η, x=codedPattern z η := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,fun i => (x i).2,?_⟩
    exact funext fun i => Prod.ext (h i) rfl
  · rintro ⟨z,η,rfl⟩;exact ⟨z,fun _ => rfl⟩

theorem basis_free (m : ℕ) : freeOn (coded m) (basis : Fin m → Window m) := by
  intro y
  let z : Seed m := fun j => (y j).1
  let η : Tape m := fun i => (y (Classical.choose i.property)).2
  refine ⟨codedPattern z η,⟨z,fun _ => rfl⟩,?_⟩
  intro j
  have a : Classical.choose (basis j).property=j :=
    mem_singleton.mp (Classical.choose_spec (basis j).property)
  simp [codedPattern,freePattern,singleton_parity,z,η,a]

theorem coded_price (pos : 0<m) : fitsAudit (coded m) L ↔ 2*2^m≤L := by
  let _ : Nonempty (Window m) := has_window pos
  constructor
  · intro h
    simpa using lower _ (basis_free m) h
  · intro cap
    exact upper parity (show forecasts (coded m) parity from fun _ h => h)
      (by simpa [Seed,Fintype.card_fun] using cap)

theorem free_price (pos : 0<m) :
    fitsAudit (unrestricted (Window m)) L ↔ 2*2^(2^m-1)≤L := by
  let _ : Nonempty (Window m) := has_window pos
  rw [unrestricted_price,windows]

theorem same_answer_price (pos : 0<m) (L : ℕ) :
    (fitsAnswer (unrestricted (Window m)) L ↔ 2≤L) ∧
    (fitsAnswer (coded m) L ↔ 2≤L) := by
  let _ : Nonempty (Window m) := has_window pos
  refine ⟨answer_price ⟨fun _ => (false,false),trivial⟩,answer_price ?_⟩
  exact ⟨codedPattern (fun _ => false) (fun _ => false),⟨fun _ => false,fun _ => rfl⟩⟩

theorem example31 :
    fitsAudit (unrestricted (Window 5)) (2^32) ∧
    ¬fitsAudit (unrestricted (Window 5)) (2^31) ∧ fitsAudit (coded 5) (2^6) ∧
    ¬fitsAudit (coded 5) (2^5) := by
  simp only [free_price (by decide : 0<5),coded_price (by decide : 0<5)]
  decide

#print axioms windows
#print axioms has_window
#print axioms singleton_parity
#print axioms free_supported
#print axioms coded_supported
#print axioms basis_free
#print axioms coded_price
#print axioms free_price
#print axioms same_answer_price
#print axioms example31
end
end Sealed

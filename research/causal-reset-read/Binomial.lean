import Slice
namespace Reset
open Finset
open scoped Classical

variable {s z n q : ℕ}

def strip (w : Finset (Fin (n+1))) :=
  univ.filter (fun j : Fin n => j.succ∈w)

theorem recover (w : Finset (Fin (n+1))) : tail (strip w)=w.erase 0 := by
  ext j
  cases j using Fin.cases with
  | zero => simp [zero_missing]
  | succ j =>
    change (Fin.succEmb n) j∈(strip w).map (Fin.succEmb n) ↔ _
    rw [mem_map']
    simp [strip]

theorem volume_step (s z q : ℕ) :
    volume (s+1) (z+1) (q+1)=volume s (z+1) q+volume (s+1) z q := by
  apply Nat.le_antisymm _ (split_lower s z q)
  let n := min q (s+z+1)
  have sub : patterns (s+1) (z+1) (n+1) ⊆
      (patterns s (z+1) n).image addOne ∪ (patterns (s+1) z n).image tail := by
    intro w h
    rw [in_patterns] at h
    by_cases e : 0∈w
    · have g : addOne (strip w)=w := by
        rw [addOne,recover,insert_erase e]
      have sz := one_size (strip w)
      rw [g] at sz
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨strip w,(in_patterns _).mpr (by omega),g⟩))
    have g : tail (strip w)=w := by rw [recover,erase_eq_of_notMem e]
    have sz := tail_size (strip w)
    rw [g] at sz
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨strip w,(in_patterns _).mpr (by omega),g⟩))
  have h := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  unfold volume
  rw [show min q (s+(z+1))=n by unfold n;omega,
      show min q (s+1+z)=n by unfold n;omega,
      show min (q+1) (s+1+(z+1))=n+1 by unfold n;omega]
  exact h

theorem no_time (s z : ℕ) : volume s z 0=1 := by
  rw [volume_formula]
  simp

theorem no_lights (z q : ℕ) : volume 0 z q=1 := by
  rw [volume_formula]
  simp [Nat.sub_eq_zero_of_le (min_le_right q z)]

theorem no_space (s q : ℕ) : volume s 0 q=1 := by
  rw [volume_formula]
  simp

theorem full_binary {s z q : ℕ} (a : q≤s) (b : q≤z) : volume s z q=2^q := by
  unfold volume
  rw [min_eq_left (by omega : q≤s+z)]
  have e : patterns s z q=univ := by
    apply eq_univ_of_forall
    intro w
    have h := card_le_univ w
    rw [Fintype.card_fin] at h
    rw [in_patterns]
    omega
  rw [e,card_univ,Fintype.card_finset,Fintype.card_fin]

#print axioms recover
#print axioms volume_step
#print axioms no_time
#print axioms no_lights
#print axioms no_space
#print axioms full_binary
end Reset

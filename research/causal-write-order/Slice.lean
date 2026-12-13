import Gather
namespace Timing
open Finset
open scoped Classical

/-- s available ones and z available zeros. Words are sets of 1 positions. -/
def patterns (s z n : ℕ) :=
  (univ : Finset (Finset (Fin n))).filter fun w => w.card≤s ∧ n-w.card≤z

def volume (s z q : ℕ) := (patterns s z (min q (s+z))).card

theorem in_patterns {s z n : ℕ} (w : Finset (Fin n)) :
    w∈patterns s z n ↔ w.card≤s ∧ n-w.card≤z := by simp [patterns]

theorem volume_pos (s z q : ℕ) : 1≤volume s z q := by
  let n := min q (s+z)
  have room : n-z≤(univ : Finset (Fin n)).card := by rw [card_univ,Fintype.card_fin];omega
  obtain ⟨w,_,size⟩ := exists_subset_card_eq room
  have hit : w∈patterns s z n := by
    rw [in_patterns,size]
    unfold n
    omega
  exact card_pos.mpr ⟨w,hit⟩

theorem binomial (s z n : ℕ) :
    (patterns s z n).card=∑ j∈Icc (n-z) (min n s), Nat.choose n j := by
  have cover : Set.MapsTo Finset.card (↑(patterns s z n) : Set (Finset (Fin n)))
      ↑(Icc (n-z) (min n s)) := by
    intro w m
    obtain ⟨a,b⟩ := (in_patterns _).mp m
    have c := card_le_univ w
    rw [Fintype.card_fin] at c
    exact mem_Icc.mpr (by omega)
  rw [card_eq_sum_card_fiberwise cover]
  apply sum_congr rfl
  intro j m
  have h := mem_Icc.mp m
  have setEq : ((patterns s z n).filter fun w => w.card=j)=
      (univ : Finset (Fin n)).powersetCard j := by
    ext w
    rw [mem_filter,in_patterns,mem_powersetCard]
    exact ⟨fun e => ⟨subset_univ _,e.2⟩,by rintro ⟨_,e⟩;omega⟩
  rw [setEq,card_powersetCard,card_univ,Fintype.card_fin]

theorem volume_formula (s z q : ℕ) :
    let n := min q (s+z)
    volume s z q=∑ j∈Icc (n-z) (min n s), Nat.choose n j := binomial _ _ _

theorem full_volume {H s q : ℕ} (room : s≤H) (full : H≤q) :
    volume s (H-s) q=H.choose s := by
  rw [volume_formula]
  simp [Nat.add_sub_of_le room,min_eq_right full,min_eq_right room,
    show H-(H-s)=s by omega]

def tail {n : ℕ} (w : Finset (Fin n)) : Finset (Fin (n+1)) := w.map (Fin.succEmb n)
def addOne {n : ℕ} (w : Finset (Fin n)) := insert 0 (tail w)

theorem zero_missing {n : ℕ} (w : Finset (Fin n)) : 0∉tail w := by
  simp [tail]

theorem tail_size {n : ℕ} (w : Finset (Fin n)) : (tail w).card=w.card := card_map _
theorem one_size {n : ℕ} (w : Finset (Fin n)) : (addOne w).card=w.card+1 := by
  rw [addOne,card_insert_of_notMem (zero_missing w),tail_size]

theorem tail_inj (n : ℕ) : Function.Injective (tail (n:=n)) :=
  map_injective (Fin.succEmb n)

theorem one_inj (n : ℕ) : Function.Injective (addOne (n:=n)) := by
  intro a b e
  have h := congrArg (fun w => w.erase 0) e
  simp only [addOne,erase_insert (zero_missing _)] at h
  exact tail_inj _ h

/-- Extending the answer by a leading 1 or 0 gives disjoint injections
of the two residual slices into the parent slice. -/
theorem capacity_step (s z q : ℕ) :
    volume s (z+1) q + volume (s+1) z q ≤ volume (s+1) (z+1) (q+1) := by
  let n := min q (s+z+1)
  have sub : (patterns s (z+1) n).image addOne ∪ (patterns (s+1) z n).image tail
      ⊆ patterns (s+1) (z+1) (n+1) := by
    intro a m
    rcases mem_union.mp m with yes|no
    · obtain ⟨w,h,rfl⟩ := mem_image.mp yes
      rw [in_patterns,one_size]
      rw [in_patterns] at h
      omega
    obtain ⟨w,h,rfl⟩ := mem_image.mp no
    rw [in_patterns,tail_size]
    rw [in_patterns] at h
    omega
  have dis : Disjoint ((patterns s (z+1) n).image addOne)
      ((patterns (s+1) z n).image tail) := by
    apply disjoint_left.mpr
    intro a m p
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    obtain ⟨y,_,e⟩ := mem_image.mp p
    apply zero_missing y
    rw [e]
    exact mem_insert_self _ _
  have g := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ (one_inj n),
    card_image_of_injective _ (tail_inj n)] at g
  unfold volume
  rw [show min q (s+(z+1))=n by unfold n;omega,
      show min q (s+1+z)=n by unfold n;omega,
      show min (q+1) (s+1+(z+1))=n+1 by unfold n;omega]
  exact g

#print axioms in_patterns
#print axioms volume_pos
#print axioms binomial
#print axioms volume_formula
#print axioms full_volume
#print axioms zero_missing
#print axioms tail_size
#print axioms one_size
#print axioms tail_inj
#print axioms one_inj
#print axioms capacity_step
end Timing

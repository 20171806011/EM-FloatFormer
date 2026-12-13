import Zero
namespace Rescan
open Finset
open scoped Classical

def volume (p h a : ℕ) := ∑ t∈range (a+1),if t≤h then p.choose t else 0

theorem volume_count (p h a : ℕ) :
    volume p h a=∑ t∈range (min h a+1),p.choose t := by
  have e : (range (a+1)).filter (·≤h)=range (min h a+1) := by
    ext i; rw [mem_filter,mem_range,mem_range];omega
  rw [volume,←sum_filter,e]

theorem volume_mono (p h : ℕ) {a b : ℕ} (low : a≤b) :
    volume p h a≤volume p h b :=
  sum_le_sum_of_subset (range_mono (Nat.succ_le_succ low))

theorem single_layer (p s a : ℕ) :
    (∑ i∈range (a+1),demand p 0 s i)=if s≤a then p.choose s else 0 := by
  have e (i : ℕ) : demand p 0 s i=if s=i then p.choose i else 0 := by
    rw [demand]
    by_cases h : s=i
    · subst i;simp
    rw [ite_eq_right h]
    split
    · rw [Nat.choose_eq_zero_of_lt (show 0<s-i by omega),Nat.mul_zero]
    rfl
  simp only [e,sum_ite_eq,mem_range,Nat.lt_succ_iff]

theorem all_cuts {p s h M : ℕ} (space : s≤p) :
    Cuts p 0 s h M ↔ p.choose s≤M*volume p h s := by
  rw [prefix_formula]
  constructor
  · intro cuts
    have a := cuts s space
    rwa [single_layer,ite_eq_left le_rfl] at a
  intro f a _
  rw [single_layer]
  split
  · rename_i k
    exact f.trans (Nat.mul_le_mul_left _ (volume_mono _ _ k))
  exact Nat.zero_le _

variable {A B : Type} [DecidableEq A] [DecidableEq B] {P : Finset A}
  {s r l b M : ℕ}

theorem all_scan (room : s≤P.card) :
    Feasible (layer P (∅ : Finset B) s) ∅ s r l b M ↔
      s≤l ∧ P.card.choose s≤M*volume P.card (min b r) s := by
  rw [full_exact (by simpa using room),card_empty,Region,min_eq_right room,all_cuts room]
  by_cases ok : s≤l
  · have a : limit s r l b=min b r := by unfold limit;omega
    rw [a,and_iff_right (by omega : s-l≤r)]
  simp [ok]

theorem none_scanned {N : Finset B} (room : s≤N.card) :
    Feasible (layer (∅ : Finset A) N s) N s r l b M ↔
      s-l≤r ∧ N.card.choose s≤M := by
  rw [full_exact (by simpa using room),card_empty,Region,prefix_formula]
  simp [demand]

#print axioms volume_count
#print axioms volume_mono
#print axioms single_layer
#print axioms all_cuts
#print axioms all_scan
#print axioms none_scanned
end Rescan

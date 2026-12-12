import CarryInverseCurve

open Finset
open scoped Classical
noncomputable section
namespace Carry

def tilt (C : Pair Bool) := C.left.p true - 2/3

theorem shifted_tilt {x : ℝ} (a : 0 ≤ x) (b : x < 1/3) :
    tilt (shifted x a b) = x := by
  simp [tilt,shifted,toss_true]

/-- Hidden offers can have different regret allowances. The same
encoder and decoder must be used, and no allowance is shown. -/
structure WindowList where
  accepts : Pair Bool → Prop
  fee : Pair Bool → ℝ
  live : ∃ C, accepts C
  funded : ∀ C, accepts C → 0 ≤ fee C
  valid : ∀ C, accepts C → InWindow (1/3) C

variable (A : WindowList)

theorem tilt_spec (C : Pair Bool) (k : A.accepts C) :
    ∃ (v : 0 ≤ tilt C) (w : tilt C < 1/3), C = shifted (tilt C) v w := by
  obtain ⟨x,l,h,_,rfl⟩ := A.valid C k
  have e := shifted_tilt l h
  exact ⟨e.symm ▸ l,e.symm ▸ h,by simp only [e]⟩

def firstEnd (n : ℕ) (C : Pair Bool) := blockEnd n (tilt C) (A.fee C)
def lastEnd (n : ℕ) (C : Pair Bool) := singleEnd n (tilt C) (A.fee C)
def offerWidth (n : ℕ) (C : Pair Bool) := shiftWidth n (tilt C) (A.fee C)
def target (C : Pair Bool) := 1/3+A.fee C

theorem has_cut (f : Pair Bool → ℕ) : ∃ t, ∃ C, A.accepts C ∧ f C = t := by
  obtain ⟨C,k⟩ := A.live
  exact ⟨f C,C,k,rfl⟩

def leastCut (f : Pair Bool → ℕ) := Nat.find (has_cut A f)
def early (n : ℕ) := leastCut A (firstEnd A n)
def late (n : ℕ) := leastCut A (lastEnd A n)
def listWidth (n : ℕ) := n-(early A n + late A n)/2

theorem early_witness (n : ℕ) :
    ∃ C, A.accepts C ∧ firstEnd A n C = early A n :=
  Nat.find_spec (has_cut A _)

theorem late_witness (n : ℕ) :
    ∃ C, A.accepts C ∧ lastEnd A n C = late A n :=
  Nat.find_spec (has_cut A _)

theorem both_cuts (n : ℕ) (C : Pair Bool) (k : A.accepts C) :
    early A n ≤ firstEnd A n C ∧ late A n ≤ lastEnd A n C :=
  ⟨Nat.find_min' (has_cut A _) ⟨C,k,rfl⟩,Nat.find_min' (has_cut A _) ⟨C,k,rfl⟩⟩

theorem list_ends (n : ℕ) [NeZero n] :
    early A n ≤ late A n ∧ late A n < n ∧ (0 < late A n → 0 < early A n) := by
  obtain ⟨C,k,v⟩ := late_witness A n
  obtain ⟨D,t,w⟩ := early_witness A n
  obtain ⟨l,_,_⟩ := tilt_spec A C k
  obtain ⟨r,_,_⟩ := tilt_spec A D t
  have u := both_cuts A n C k
  have y := both_cuts A n D t
  have a := ends n l (A.fee C)
  have b := ends n r (A.fee D)
  unfold firstEnd lastEnd at *
  omega

theorem list_range (n : ℕ) [NeZero n] : 1 ≤ listWidth A n ∧ listWidth A n ≤ n := by
  have u := list_ends A n
  unfold listWidth
  omega

end Carry

#print axioms Carry.shifted_tilt
#print axioms Carry.tilt_spec
#print axioms Carry.has_cut
#print axioms Carry.early_witness
#print axioms Carry.late_witness
#print axioms Carry.both_cuts
#print axioms Carry.list_ends
#print axioms Carry.list_range

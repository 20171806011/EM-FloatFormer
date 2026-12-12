import Trade
import Mathlib.Algebra.Group.Fin.Basic
noncomputable section
namespace Transcript

def band {n : ℕ} (k : ℕ) (i : Fin n) : ℝ := if i.val<k then 1 else 0

theorem band_count {n k : ℕ} (p : k ≤ n) :
    (∑ i : Fin n, band k i)=(k:ℝ) := by
  rcases lt_or_eq_of_le p with u|u
  · let b : Fin n := ⟨k,u⟩
    have t : Finset.univ.filter (fun i : Fin n => i.val<k)=Finset.Iio b := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
      rfl
    unfold band
    rw [Finset.sum_boole,t,Fin.card_Iio]
  subst k
  simp [band]

theorem rotate_count {n k : ℕ} [NeZero n] (p : k ≤ n) (i : Fin n) :
    (∑ j : Fin n, band k (i+j))=(k:ℝ) :=
  (Equiv.sum_comp (Equiv.addLeft i) (band k)).trans (band_count p)

abbrev Cal (r k : ℕ) := Fin r ⊕ Fin k
variable {r k : ℕ}

-- One is a deterministic slot. Labels and times use the same index type.
def marks : Cal r k → Cal r k → ℝ
  | .inl i,.inl j => if k ≤ r then band k (i+j) else 0
  | .inl _,.inr _ | .inr _,.inl _ => if k ≤ r then 0 else 1
  | .inr i,.inr j => if k ≤ r then 1 else 1-band r (i+j)

def sealed : Cal r k → Bool
  | .inl _ => decide (r<k)
  | .inr _ => decide (k≤r)

theorem marks_sym (g t : Cal r k) : marks g t=marks t g := by
  cases g <;> cases t <;> simp [marks,add_comm]

theorem marks_bit (g t : Cal r k) : marks g t=0 ∨ marks g t=1 := by
  cases g <;> cases t <;> simp only [marks,band] <;> split_ifs <;> simp

theorem marks_row [NeZero r] [NeZero k] (g : Cal r k) : (∑ t : Cal r k, marks g t)=(k:ℝ) := by
  rw [Fintype.sum_sum_type]
  cases g with
  | inl i =>
    by_cases e : k ≤ r
    · simp [marks,e,rotate_count e]
    simp [marks,e]
  | inr i =>
    by_cases e : k ≤ r
    · simp [marks,e]
    simp [marks,e,Finset.sum_sub_distrib,rotate_count (le_of_not_ge e)]

theorem marks_col [NeZero r] [NeZero k] (t : Cal r k) : (∑ g : Cal r k, marks g t)=(k:ℝ) := by
  simp_rw [fun g => marks_sym g t]
  exact marks_row t

theorem marks_sealed (g : Cal r k) (e : sealed g=true) :
    (∀ i : Fin r, marks g (.inl i)=0) ∧ (∀ j : Fin k, marks g (.inr j)=1) := by
  cases g with
  | inl i =>
    simp [sealed] at e
    simp [marks,not_le.mpr e]
  | inr i =>
    simp [sealed] at e
    simp [marks,e]

theorem sealed_count :
    (∑ g : Cal r k, if sealed g then (1:ℝ) else 0)=(min r k:ℕ) := by
  rw [Fintype.sum_sum_type]
  by_cases x : k ≤ r
  · simp [sealed,x,not_lt.mpr x]
  simp [sealed,x,lt_of_not_ge x,min_eq_left (le_of_not_ge x)]

theorem stop_mix :
    (∑ g : Cal r k, if sealed g then (2:ℝ) else 3)=
      2*((r:ℝ)+k)+(max r k:ℕ) := by
  rw [Fintype.sum_sum_type]
  by_cases x : k ≤ r
  · simp [sealed,x,not_lt.mpr x]; ring
  simp [sealed,x,lt_of_not_ge x,max_eq_right (le_of_not_ge x)]; ring

end Transcript
end

#print axioms Transcript.band_count
#print axioms Transcript.rotate_count
#print axioms Transcript.marks_sym
#print axioms Transcript.marks_bit
#print axioms Transcript.marks_row
#print axioms Transcript.marks_col
#print axioms Transcript.marks_sealed
#print axioms Transcript.sealed_count
#print axioms Transcript.stop_mix

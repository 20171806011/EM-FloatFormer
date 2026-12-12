import CarryQuarter

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k : ℕ} [NeZero n]

def quarterShift := shifted (1/4) (by norm_num) (by norm_num)

theorem quarter_values :
    tilt halfMirror = 0 ∧ tilt quarterShift = 1/4 ∧ quarterShift ≠ halfMirror := by
  have h : tilt halfMirror = 0 := by
    rw [← shift_zero]
    exact shifted_tilt _ _
  have k : tilt quarterShift = 1/4 := shifted_tilt _ _
  exact ⟨h,k,fun a => by linarith [congrArg tilt a]⟩

def sharpList (n k : ℕ) [NeZero n] : WindowList where
  accepts C := C = halfMirror ∨ C = quarterShift
  fee C := if C = halfMirror then tightFee n else largerFee n k
  live := ⟨halfMirror,Or.inl rfl⟩
  funded := by
    intro C _
    have h := mass_pos n
    split <;> simp only [tightFee,largerFee] <;> positivity
  valid := by
    rintro C (rfl|rfl)
    · exact ⟨0,le_rfl,by norm_num,by norm_num,shift_zero.symm⟩
    exact ⟨1/4,by norm_num,by norm_num,by norm_num,rfl⟩

theorem sharp_numbers (k : ℕ) [NeZero (2*k)] (a : 2 ≤ k) :
    let A := sharpList (2*k) k
    firstEnd A (2*k) halfMirror = 1 ∧ lastEnd A (2*k) halfMirror = 2*k-1 ∧
    firstEnd A (2*k) quarterShift = k-1 ∧ lastEnd A (2*k) quarterShift = k+1 := by
  intro A
  obtain ⟨h,v,w⟩ := quarter_values
  simp only [A,firstEnd,lastEnd,sharpList,h,v,w,ite_false,ite_true]
  obtain ⟨b,c⟩ := zero_counts (2*k) (by omega)
  exact ⟨b,c,quarter_counts k a⟩

theorem sharp_single (k : ℕ) [NeZero (2*k)] (a : 2 ≤ k) (C : Pair Bool)
    (h : (sharpList (2*k) k).accepts C) : offerWidth (sharpList (2*k) k) (2*k) C = k := by
  let A := sharpList (2*k) k
  change 2*k-(firstEnd A (2*k) C+lastEnd A (2*k) C)/2 = k
  obtain ⟨d,e,f,g⟩ := sharp_numbers k a
  change C = halfMirror ∨ C = quarterShift at h
  rcases h with rfl|rfl
  · rw [d,e];omega
  rw [f,g];omega

theorem sharp_common (k : ℕ) [NeZero (2*k)] (a : 2 ≤ k) :
    listWidth (sharpList (2*k) k) (2*k) = (3*k-1)/2 := by
  let A := sharpList (2*k) k
  obtain ⟨d,e,f,g⟩ := sharp_numbers k a
  have b := (both_cuts A (2*k) halfMirror (Or.inl rfl)).1.trans_eq d
  have c := (both_cuts A (2*k) quarterShift (Or.inr rfl)).2.trans_eq g
  obtain ⟨C,h,w⟩ := early_witness A (2*k)
  obtain ⟨D,t,u⟩ := late_witness A (2*k)
  change C = halfMirror ∨ C = quarterShift at h
  change D = halfMirror ∨ D = quarterShift at t
  change 2*k - (early A (2*k)+late A (2*k))/2 = _
  have p : early A (2*k) = 1 := by
    rcases h with rfl|rfl
    · exact w.symm.trans d
    exact le_antisymm b ((show 1 ≤ k-1 by omega).trans_eq (f.symm.trans w))
  have q : late A (2*k) = k+1 := by
    rcases t with rfl|rfl
    · exact le_antisymm c ((show k+1 ≤ 2*k-1 by omega).trans_eq (e.symm.trans u))
    exact u.symm.trans g
  omega

end Carry

#print axioms Carry.quarter_values
#print axioms Carry.sharp_numbers
#print axioms Carry.sharp_single
#print axioms Carry.sharp_common

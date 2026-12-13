import Rotation
import Calendar
noncomputable section
namespace Transcript

variable {r k : ℕ}

def back : Cal r k ≃ Fin (k+r) :=
  (Equiv.sumComm (Fin r) (Fin k)).trans finSumFinEquiv

def marker (g : Cal r k) (i : ℕ) :=
  if h : i<k+r then decide (marks g (back.symm ⟨i,h⟩)=1) else false

theorem marker_eq (g t : Cal r k) :
    (if marker g (back t).val then (2:ℝ) else 0)=2*marks g t := by
  have p := (back t).isLt
  rcases marks_bit g t with x|x <;> simp [marker,p,x]

theorem marker_count [NeZero k] [NeZero r] (g : Cal r k) :
    (∑ i : Fin (k+r), if marker g i.val then (2:ℝ) else 0)=2*(k:ℝ) := by
  rw [← Equiv.sum_comp back (fun i : Fin (k+r) => if marker g i.val then (2:ℝ) else 0)]
  simp_rw [marker_eq]
  rw [← Finset.mul_sum,marks_row]

theorem sealed_marker (g t : Cal r k) (b : sealed g=true) :
    4*sealedCap k (some (back t).val)=2*marks g t := by
  obtain ⟨a,c⟩ := marks_sealed g b
  cases t with
  | inl i =>
    have h : k ≤ (back (.inl i) : Fin (k+r)).val := by
      change k ≤ k+i.val
      omega
    simp [sealedCap,not_lt.mpr h,a]
  | inr i =>
    have h : (back (.inr i) : Fin (k+r)).val < k := i.isLt
    rw [sealedCap,ite_eq_left h,c]
    norm_num

def game (h : World) (g : Cal (r+1) k) (o : World) (j : Option ℕ)
    (A : Watch (k+r+1)) :=
  if sealed g then sealedWatch h j k r A else visible h o (marker g) j A

variable (h : World) (A : Cal (r+1) k → World → Watch (k+r+1))

theorem sealed_four (g : Cal (r+1) k) (e : sealed g=true) (j : Option ℕ) (s : well j (k+r+1)) :
    four (fun o => game h g o j (A g o)) ≤ 4*sealedCap k j := by
  have u (o : World) : game h g o j (A g o) ≤ sealedCap k j := by
    rw [game,ite_eq_left e]
    exact sealed_bound h j k r _ s
  apply (four_mono u).trans
  unfold four
  linarith

theorem achieved_stop :
    (∑ g : Cal (r+1) k, four (fun o => game h g o none (A g o))) ≤
      2*(((r+1:ℕ):ℝ)+k)+(max (r+1) k:ℕ) := by
  rw [← stop_mix]
  apply Finset.sum_le_sum
  intro g _
  cases e : sealed g
  · simp only [game,e,Bool.false_eq_true,ite_false]
    exact known_any h (marker g) (A g) (by omega)
  apply (sealed_four h A g e none (by simp [well])).trans
  norm_num [sealedCap]

theorem achieved_fixed [NeZero k] (t : Cal (r+1) k) :
    (∑ g : Cal (r+1) k, four (fun o => game h g o (some (back t).val) (A g o))) ≤
      2*(k:ℝ) := by
  have p : (back t).val<k+r+1 := (back t).isLt
  rw [← marks_col t,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  cases e : sealed g
  · simp only [game,e,Bool.false_eq_true,ite_false]
    exact (known_cut h (marker g) (A g) p).trans (marker_eq g t).le
  exact (sealed_four h A g e (some (back t).val) p).trans (sealed_marker g t e).le

end Transcript
end

#print axioms Transcript.marker_eq
#print axioms Transcript.marker_count
#print axioms Transcript.sealed_marker
#print axioms Transcript.sealed_four
#print axioms Transcript.achieved_stop
#print axioms Transcript.achieved_fixed

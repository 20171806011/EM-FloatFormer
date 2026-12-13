import CoinCounter
import CoinLower

noncomputable section
namespace Needle

def edge (w t : ℕ) : ℤ := 2*(w:ℤ)-2-t

def report (w t i : ℕ) : ℝ :=
  if t < w then curve (2*(i:ℤ)-t) else
  if i = 0 then 1/4 else
  if i = w-1 then (curve (edge w t)+curve (edge w t+2))/2 else
  if w < t ∧ i = 1 then 3/4 else curve (2*(i:ℤ)-t)

theorem report_ok (w t i : ℕ) : 0 ≤ report w t i ∧ report w t i ≤ 1 := by
  have p := curve_valid (2*(i:ℤ)-t)
  have q := curve_valid (edge w t)
  have r := curve_valid (edge w t+2)
  unfold report
  split_ifs <;> constructor <;> linarith

def machine (w : ℕ) (v : 0 < w) : Device (Fin w) :=
  ⟨liftName v 0, rawWrite v, fun t i => report w t i.val,fun t i => report_ok w t i.val⟩

theorem upper_tail {a d : ℤ} (h : 0 ≤ a) (m : a+2 ≤ d) :
    |3/4-curve d| ≤ radius a := by
  rw [abs_of_nonneg (sub_nonneg.mpr (curve_range d).2.le)]
  linarith only [curve_mono m,tail_room h]

theorem lower_tail {a d : ℤ} (h : 0 ≤ a) (m : d ≤ -a-2) :
    |1/4-curve d| ≤ radius a := by
  have k := upper_tail (d := -d) h (by omega)
  rw [reflect] at k
  rwa [← abs_neg,show -(1/4-curve d) = 3/4-(1-curve d) by ring]

theorem cell_price {w t k i : ℕ} (h : t+2 ≤ 2*w) (f : Cell w t k i) :
    |report w t i - curve (2*(k:ℤ)-t)| ≤ radius (edge w t) := by
  have z : 0 ≤ edge w t := by unfold edge; omega
  have r := (radius_pos (edge w t)).le
  rcases f with ⟨u,l⟩|⟨u,o⟩
  · simpa only [report,ite_eq_left u,l,sub_self,abs_zero] using r
  rw [report,ite_eq_right (not_lt_of_ge u)]
  rcases o with ⟨l,b⟩|⟨l,p,b⟩|⟨l,p,b⟩|⟨l,p,b⟩
  · rw [ite_eq_left b]
    exact lower_tail z (by unfold edge; omega)
  · rw [ite_eq_right (by omega : i ≠ 0),ite_eq_right (by omega : i ≠ w-1),
        ite_eq_right (by omega : ¬(w < t ∧ i = 1)),b,sub_self,abs_zero]
    exact r
  · rw [ite_eq_right (by omega : i ≠ 0),ite_eq_left b]
    have e : 2*(k:ℤ)-t = edge w t ∨ 2*(k:ℤ)-t = edge w t + 2 := by
      unfold edge
      omega
    unfold radius at *
    rcases e with e|e <;> rw [e] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [ite_eq_right (by omega : i ≠ 0),ite_eq_right (by omega : i ≠ w-1),ite_eq_left ⟨l,b⟩]
  exact upper_tail z (by unfold edge; omega)

theorem achieved {w T : ℕ} (v : 0 < w) (g : T+2 ≤ 2*w) :
    Uniform (machine w v) truth T (radius (guard T w)) := by
  intro x u
  have h : x.length + 2 ≤ 2*w := by omega
  have p := cells_live v (machine w v) rfl rfl x h
  exact (cell_price h p).trans (radius_mono (by unfold guard; omega)
    (by unfold guard edge; omega))

theorem exact_counter {w T : ℕ} (v : 0 < w) (g : T < w) :
    Uniform (machine w v) truth T 0 := by
  intro x u
  have p := cells_live v (machine w v) rfl rfl x (by omega)
  have a : (state (machine w v) x).val = heads x := by
    unfold Cell at p
    omega
  change |report w x.length _ - curve _| ≤ 0
  rw [report,ite_eq_left (by omega : x.length < w),a,score,sub_self,abs_zero]

end Needle

#print axioms Needle.report_ok
#print axioms Needle.upper_tail
#print axioms Needle.lower_tail
#print axioms Needle.cell_price
#print axioms Needle.achieved
#print axioms Needle.exact_counter

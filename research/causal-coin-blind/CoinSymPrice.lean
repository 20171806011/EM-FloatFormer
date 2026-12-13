import CoinExchange
import CoinLower

noncomputable section
namespace Needle

variable {S : Type} {T w : ℕ} {D : Device S} {ε : ℝ}

def span (c m : ℤ) := curve (c+m) - curve (c-m)

theorem span_formula (c m : ℤ) :
    span c m = odds c * (odds m^2-1) / (2*(1+odds c*odds m)*(odds c+odds m)) := by
  have p := odds_pos c
  have q := odds_pos m
  have h : odds (-m) = (odds m)⁻¹ := zpow_neg _ _
  simp only [span,curve,posterior,sub_eq_add_neg,odds_shift,h]
  field_simp
  ring

theorem span_falls {c d m : ℤ} (u : 0 ≤ c) (v : c ≤ d) (h : 0 ≤ m) :
    span d m ≤ span c m := by
  have a : 1 ≤ odds c := one_le_zpow₀ (by norm_num) u
  have b : odds c ≤ odds d := zpow_le_zpow_right₀ (by norm_num) v
  have e : 1 ≤ odds m := one_le_zpow₀ (by norm_num) h
  have f : 0 ≤ odds c * odds d - 1 := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le a (a.trans b))
  have g : 0 ≤ odds m ^ 2 - 1 := by nlinarith
  have p := odds_pos c
  have q := odds_pos d
  have r := odds_pos m
  rw [span_formula,span_formula]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr b) f) (mul_nonneg r.le g)]

theorem span_inside {c d m : ℤ} (a : -d ≤ c) (b : c ≤ d) (h : 0 ≤ m) :
    span d m ≤ span c m := by
  rcases le_total 0 c with e|e
  · exact span_falls e b h
  have z : span c m = span (-c) m := by
    rw [span,span,show -c+m = -(c-m) by ring,show -c-m = -(c+m) by ring,reflect,reflect]
    ring
  rw [z]
  exact span_falls (by omega) (by omega) h

def symmetricCost (T w : ℕ) := (curve T - curve (2*(w:ℤ)-2-T))/2

/-- A repeated terminal report spans at least T-w+1 increments in head count.
Even a non-adjacent collision has this consequence. -/
theorem long_strip [Fintype S] (c : ByCount D T) (v : w ≤ T) (n : Fintype.card S ≤ w) :
    ∃ i j : ℕ, i < w ∧ j ≤ T ∧ i+(T-w)+1 ≤ j ∧ value D T i = value D T j := by
  obtain ⟨i,j,h,b,t⟩ := collide D n
  have p : ∀ u ≤ T-w, value D T (i+u) = value D T (i+(j-i)+u) := by
    rw [show i+(j-i) = j by omega]
    exact strip c v (by omega) b t
  obtain ⟨r,s,f⟩ := slide (by omega) p (T-w)
  refine ⟨i+r,j+(T-w),by omega,by omega,by omega,?_⟩
  simpa only [Nat.add_zero] using
    (f 0 (by omega)).trans (by simpa only [Nat.add_zero] using strip c v (by omega) b t (T-w) (le_refl _))

theorem symmetric_lower [Fintype S] (c : ByCount D T) (v : w ≤ T) (n : Fintype.card S ≤ w)
    (p : ∀ x : Word, x.length = T → |out D x - truth x| ≤ ε) :
    symmetricCost T w ≤ ε := by
  obtain ⟨i,j,a,b,l,e⟩ := long_strip c v n
  have si : i ≤ T := by omega
  have ex := abs_le.mp (p _ (row_length si))
  have ey := abs_le.mp (p _ (row_length b))
  unfold value at e
  rw [e,truth,row_score,row_length si] at ex
  rw [truth,row_score,row_length b] at ey
  let k : ℤ := 2*(i:ℤ)-w+1
  let m : ℤ := (T:ℤ)-w+1
  have h : span ((w:ℤ)-1) m ≤ span k m :=
    span_inside (by unfold k; omega) (by unfold k; omega) (by unfold m; omega)
  rw [span,span,show (w:ℤ)-1+m = T by unfold m; omega,
    show (w:ℤ)-1-m = 2*(w:ℤ)-2-T by unfold m; omega,
    show k-m = 2*(i:ℤ)-T by unfold k m; omega] at h
  have z := curve_mono (show k+m ≤ 2*(j:ℤ)-T by unfold k m; omega)
  unfold symmetricCost
  linarith only [ex.2,ey.1,h,z]

end Needle

#print axioms Needle.span_formula
#print axioms Needle.span_falls
#print axioms Needle.span_inside
#print axioms Needle.long_strip
#print axioms Needle.symmetric_lower

import Dips
import Records
noncomputable section
namespace Reference

variable {w τ ε : ℝ} {K d : ℕ}

def Peaks (w : ℝ) := ∀ η : ℝ, 0 < η →
  ∃ ε, 0 < ε ∧ ε < η ∧ Price w ε (1/33554432)

theorem nonzero_norm (a : ℤ) (h : a ≠ 0) : 1 ≤ |(a:ℝ)| := by
  have t : 1 ≤ |a| := by rw [le_abs]; omega
  exact_mod_cast t

theorem record_spacing (f : Attempt w τ d) (e : ∀ k : ℕ, k < d → ¬Attempt w τ k) :
    Spacing w (1/32) d := by
  obtain ⟨p,b,q⟩ := f
  intro k a h t
  have z : |w*d-b| < |w*k-a| := q.trans_le (le_of_not_gt (fun r => e k t ⟨h,a,r⟩))
  have l := mul_lt_mul_of_pos_left z (show (0:ℝ) < k by positivity)
  have r : (k:ℝ)*|w*k-a| ≤ d*|w*k-a| :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast t.le) (abs_nonneg _)
  have u : |(k:ℝ)*(w*d-b)| < |(d:ℝ)*(w*k-a)| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ k),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ d)]
    exact l.trans_le r
  have v : ((k:ℤ)*b-(d:ℤ)*a:ℝ)=d*(w*k-a)-k*(w*d-b) := by push_cast; ring
  have g : (k:ℤ)*b-(d:ℤ)*a ≠ 0 := by
    intro m
    have j : (((k:ℤ)*b-(d:ℤ)*a:ℤ):ℝ) = 0 := by rw [m,Int.cast_zero]
    push_cast at j
    push_cast at v
    exact u.ne (congrArg abs (sub_eq_zero.mp (v.symm.trans j)).symm)
  have m := nonzero_norm _ g
  push_cast at m v
  rw [v] at m
  have y := m.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ k),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ d)] at y
  linarith only [l,r,y]

theorem peak_at (h : Cal w) (p : 0 < K) (u : Spacing w (1/32) K) :
    Price w (1/(131072*(K:ℝ)^2)) (1/33554432) := by
  have g : (0:ℝ) < K := by positivity
  rintro n ⟨S,i,C,t,q⟩
  have x := scale_price h q (by positivity) p (by norm_num) le_rfl u
    (by field_simp; nlinarith)
  have y : (K:ℝ)^2 ≤ 256*n := by exact_mod_cast x.trans (Nat.mul_le_mul_left _ t)
  field_simp
  linarith

theorem irrational_peaks (h : Cal w) (u : ¬Rational w) : Peaks w := by
  intro η p
  obtain ⟨N,t⟩ := exists_nat_gt (1/η)
  obtain ⟨τ,d,f,g,k⟩ := record_after u N
  have a := g.1
  have r : (1:ℝ) ≤ d := by exact_mod_cast a
  refine ⟨_,by positivity,?_,peak_at h a (record_spacing g k)⟩
  rw [div_lt_iff₀ p] at t
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 131072*(d:ℝ)^2)]
  have c : (N:ℝ) ≤ 131072*(d:ℝ)^2 := by
    have x : (N:ℝ) < d := by exact_mod_cast f
    nlinarith
  linarith [mul_le_mul_of_nonneg_right c p.le]

theorem rational_flat (h : Cal w) (a : Rational w) : ¬Peaks w := by
  obtain ⟨d,e⟩ := a
  let n := (12*d)^2+1
  have t : (0:ℝ) < n := by unfold n; positivity
  intro u
  obtain ⟨ε,p,q,z⟩ := u (1/(33554432*n)) (by positivity)
  have y := z n (surrogate h e (by rw [sub_self,abs_zero]; positivity))
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < 33554432*n)] at q
  linarith

theorem peaks_iff (h : Cal w) : Peaks w ↔ ¬Rational w :=
  ⟨fun x y => rational_flat h y x,irrational_peaks h⟩

end Reference

#print axioms Reference.nonzero_norm
#print axioms Reference.record_spacing
#print axioms Reference.peak_at
#print axioms Reference.irrational_peaks
#print axioms Reference.rational_flat
#print axioms Reference.peaks_iff

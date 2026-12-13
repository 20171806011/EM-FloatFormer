import Saturation
noncomputable section
namespace Tilt

variable {n : ℕ} {u x y : ℝ}

theorem one_rec (u : ℝ) (L R : Event n) :
    value u 1 0 (.split L R)=
      max (avg (value u 1 0 L) (value u 1 0 R))
        (max (aim ((1+u)/2) (mass L) (mass R)) (aim ((1+u)/2) (mass R) (mass L))) := by
  rw [value,choosePre,ite_eq_left (by norm_num : 0<1),after,after,ite_eq_right (by omega : ¬ 0<0),
    ite_eq_right (by omega : ¬ 0<0)]
  simp only [Nat.sub_self,idle]

theorem one_interpolation (a : 0 ≤ u) (A : Event n) :
    value u 1 0 A=mass A + u*(value 1 1 0 A-mass A) := by
  induction A with
  | leaf b => simp [value,mass]
  | split L R p q =>
    let f (z : ℝ) := avg (mass L) (mass R)+u*(z-avg (mass L) (mass R))
    have m (x y : ℝ) : max (f x) (f y) = f (max x y) := by
      rcases le_total x y with t|t
      · have z : f x ≤ f y := by unfold f;nlinarith
        rw [max_eq_right t,max_eq_right z]
      have z : f y ≤ f x := by unfold f;nlinarith
      rw [max_eq_left t,max_eq_left z]
    have d : avg (value u 1 0 L) (value u 1 0 R) =
        f (avg (value 1 1 0 L) (value 1 1 0 R)) := by rw [p,q];unfold f avg;ring
    have g : aim ((1+u)/2) (mass L) (mass R)=f (aim ((1+1)/2) (mass L) (mass R)) := by
      unfold f aim avg;ring
    have h : aim ((1+u)/2) (mass R) (mass L)=f (aim ((1+1)/2) (mass R) (mass L)) := by
      unfold f aim avg;ring
    rw [one_rec,one_rec,d,g,h,m,m,mass]

theorem first_cap (a : 0 ≤ u) (A : Event n) :
    value u 1 0 A ≤ mass A+u/2 := by
  induction A with
  | leaf b => rw [value,mass];linarith
  | split L R l r =>
    rw [one_rec,mass]
    have z := mass_unit L
    have d := mass_unit R
    have e := mul_le_mul_of_nonneg_left (show mass L-mass R ≤ 1 by linarith) a
    have f := mul_le_mul_of_nonneg_left (show mass R-mass L ≤ 1 by linarith) a
    unfold avg aim
    exact max_le (by linarith) (max_le (by linarith) (by linarith))

theorem first_tight (a : 0 < u) (A : Event n)
    (t : value u 1 0 A=mass A+u/2) : mass A=1/2 := by
  induction A with
  | leaf z =>
    rw [value,mass] at t
    linarith
  | split L R l r =>
    rw [one_rec,mass] at t
    have p := first_cap a.le L
    have q := first_cap a.le R
    have g := mass_unit L
    have h := mass_unit R
    have v := le_of_eq t.symm
    rw [le_max_iff,le_max_iff] at v
    unfold avg aim at v
    rw [mass,avg]
    rcases v with v|v|v
    · specialize l (by linarith)
      specialize r (by linarith)
      linarith
    · have f : 1 ≤ mass L - mass R := by
        apply le_of_mul_le_mul_left _ a
        linarith only [v]
      linarith
    have f : 1 ≤ mass R - mass L := by
      apply le_of_mul_le_mul_left _ a
      linarith only [v]
    linarith

end Tilt
end

#print axioms Tilt.one_rec
#print axioms Tilt.one_interpolation
#print axioms Tilt.first_cap
#print axioms Tilt.first_tight

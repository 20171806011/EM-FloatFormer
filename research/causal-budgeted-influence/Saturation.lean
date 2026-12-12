import Potential
noncomputable section
namespace Tilt

variable {n : ℕ} {u x y : ℝ}

def free : {n : ℕ} → ℝ → Event n → ℝ
  | 0,_,.leaf b => if b then 1 else 0
  | _+1,u,.split L R =>
    max (aim ((1+u)/2) (free u L) (free u R)) (aim ((1+u)/2) (free u R) (free u L))

theorem passive (A : Event n) (r s : ℕ) : value 0 r s A=mass A := by
  induction A generalizing r s with
  | leaf b => rfl
  | split L R m v =>
    have e (x y : ℝ) : aim ((1+0)/2) x y=avg x y := by unfold aim avg;ring
    have g (x y : ℝ) : aim 0 x y=y := by simp [aim]
    simp only [value,mass,m,v,after,choosePre,g,max_self,ite_self,e,avg_flip (mass L) (mass R)]

theorem keep_high (a : 0 ≤ u) (s : ℕ) (h : y ≤ x) :
    after u s x x y=x := by
  have t : aim u y x ≤ x := by unfold aim; nlinarith
  simp [after,max_eq_left t]

theorem flip_low (a : 0 ≤ u) (s : ℕ) (e : 0 < s) (h : y ≤ x) :
    after u s y y x=aim u x y := by
  have t : y ≤ aim u x y := by unfold aim; nlinarith
  simp [after,max_eq_right t,e]

theorem full_node (a : 0 ≤ u) (r s : ℕ) (z : 0 < r+s) (h : y ≤ x) :
    choosePre u r (avg (after u s x x y) (after u s y y x)) x y =
    max (aim ((1+u)/2) x y) (aim ((1+u)/2) y x) := by
  rw [max_eq_left (aim_sort (by linarith) h),keep_high a s h]
  by_cases g : 0<s
  · rw [flip_low a _ g h,post_same]
    simp [choosePre,max_eq_left (aim_sort (p:=(1+u)/2) (by linarith) h)]
  have e : avg x y ≤ aim ((1+u)/2) x y := by unfold aim avg;nlinarith
  simp [choosePre,after,g,show 0<r by omega,max_eq_left (aim_sort (p:=(1+u)/2)
    (by linarith) h),max_eq_right e]

theorem saturated (a : 0 ≤ u) (A : Event n) (r s : ℕ) (e : n ≤ r+s) :
    value u r s A=free u A := by
  induction A generalizing r s with
  | leaf b => rfl
  | @split t L R m v =>
    rw [value,free,m r s (by omega),v r s (by omega),m r (s-1) (by omega),
      v r (s-1) (by omega),m (r-1) s (by omega),v (r-1) s (by omega)]
    rcases le_total (free u R) (free u L) with g|g
    · exact full_node a r s (by omega) g
    rw [avg_flip]
    have p := full_node a r s (by omega) g
    unfold choosePre at *
    rw [max_comm (aim _ _ _) (aim _ _ _)]
    exact p

end Tilt
end

#print axioms Tilt.passive
#print axioms Tilt.keep_high
#print axioms Tilt.flip_low
#print axioms Tilt.full_node
#print axioms Tilt.saturated

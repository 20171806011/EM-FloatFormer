import Single
noncomputable section
namespace Tri

def free (u : ℝ) : {n : ℕ} → Event n → ℝ
  | 0,.leaf z => if z then 1 else 0
  | _+1,.fork K => direct u (fun i => free u (K i))

variable {n : ℕ} {u : ℝ}

theorem trial_high (a : 0 ≤ u) {x y : ℝ} (e : x ≤ y) : x ≤ trial u x y := by
  unfold trial
  nlinarith

theorem expected (u y : ℝ) (v : Letter → ℝ) :
    total (fun i => trial u (v i) y)=trial u (total v) (3*y) := by
  unfold total trial
  ring

theorem direct_high (a : 0 ≤ u) (v : Letter → ℝ) : total v ≤ direct u v := by
  apply trial_high a
  unfold total
  linarith only [le_top v .a,le_top v .b,le_top v .c]

theorem trial_top (a : 0 ≤ u) (s : ℕ) (v : Letter → ℝ) :
    total (seen u (s+1) v v)=direct u v := by
  have e : seen u (s+1) v v = fun i => trial u (v i) (top v) := by
    funext i
    rw [seen,ite_eq_left (by omega : 0<s+1),max_eq_right (trial_high a (le_top v i))]
  rw [e,expected,direct]

theorem full (a : 0 ≤ u) (A : Event n) (r s : ℕ) (h : n ≤ r+s) :
    value u r s A=free u A := by
  induction A generalizing r s with
  | leaf z => rfl
  | @fork t K ih =>
    have p (r s : ℕ) (g : t ≤ r+s) :
        (fun i => value u r s (K i))=(fun i => free u (K i)) := funext fun i => ih i r s g
    rw [value,free,p r s (by omega),p r (s-1) (by omega),p (r-1) s (by omega)]
    cases s with
    | zero =>
      rw [seen_zero,act,ite_eq_left (by omega : 0<r),max_eq_right (direct_high a _)]
    | succ s => simp [trial_top a,act]

theorem stay (u : ℝ) (r s : ℕ) (K : Letter → Event n) :
    total (fun i => value u r s (K i)) ≤ value u r s (.fork K) := by
  refine le_trans ?_ (see_le _ _ _ _)
  apply total_mono
  intro i
  rw [seen]
  split
  · exact le_max_left _ _
  exact le_rfl

theorem switch_all (u : ℝ) (r s : ℕ) (K : Letter → Event n) :
    direct u (fun i => value u r s (K i)) ≤ value u r (s+1) (.fork K) := by
  refine le_trans ?_ (see_le _ _ _ _)
  rw [direct,←expected]
  apply total_mono
  intro i
  rw [seen,ite_eq_left (by omega : 0<s+1)]
  exact le_max_right _ _

end Tri
end

#print axioms Tri.trial_high
#print axioms Tri.expected
#print axioms Tri.direct_high
#print axioms Tri.trial_top
#print axioms Tri.full
#print axioms Tri.stay
#print axioms Tri.switch_all

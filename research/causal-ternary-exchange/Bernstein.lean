import Freedom
import Ledger
noncomputable section
namespace Tri

def quad (u : ℝ) (x y z : ℕ) := (1-u)^2*x+(1-u)*u*y+u^2*z
def cubic (u : ℝ) (x y z w : ℕ) := (1-u)^3*x+(1-u)^2*u*y+(1-u)*u^2*z+u^3*w

variable {u : ℝ} {x y z w t : ℕ}

theorem quad_mono (p : 0 ≤ u) (q : u ≤ 1) (f : y ≤ w) (g : z ≤ t) :
    quad u x y z ≤ quad u x w t := by
  have r := sub_nonneg.mpr q
  unfold quad
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast f)
    (mul_nonneg r p))) (mul_le_mul_of_nonneg_left (by exact_mod_cast g) (sq_nonneg _))

theorem cubic_mono (p : 0 ≤ u) (q : u ≤ 1) {i j k : ℕ} (f : y ≤ i) (g : z ≤ j)
    (h : w ≤ k) : cubic u x y z w ≤ cubic u x i j k := by
  have r := sub_nonneg.mpr q
  unfold cubic
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by exact_mod_cast f) (mul_nonneg (sq_nonneg _) p))) (mul_le_mul_of_nonneg_left
    (by exact_mod_cast g) (mul_nonneg r (sq_nonneg _)))) (mul_le_mul_of_nonneg_left
    (by exact_mod_cast h) (pow_nonneg p 3))

theorem quad_sum (u : ℝ) (m f g : Letter → ℕ) :
    total (fun i => quad u (m i) (f i) (g i))=quad u (total m) (total f) (total g) := by
  simp only [quad,total,Nat.cast_add]
  ring

theorem route_one (p : 0 ≤ u) (q : u ≤ 1) (m f : Letter → ℕ) (v : Letter → ℝ)
    (i : Letter) (h : ∀ j, trial u (m j) (f j) ≤ v j) :
    quad u (total m) (total f+3*m i) (3*f i) ≤ direct u v := by
  have z := total_mono h
  rw [mix_total] at z
  have e := mul_le_mul_of_nonneg_left ((h i).trans (le_top v i)) (by norm_num : (0:ℝ) ≤ 3)
  refine le_trans (le_of_eq ?_) (trial_mono p q z e)
  simp only [quad,trial,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem route_two (p : 0 ≤ u) (q : u ≤ 1) (m f g : Letter → ℕ) (v : Letter → ℝ)
    (i : Letter) (h : ∀ j, quad u (m j) (f j) (g j) ≤ v j) :
    cubic u (total m) (total f+3*m i) (total g+3*f i) (3*g i) ≤ direct u v := by
  have z := total_mono h
  rw [quad_sum] at z
  have e := mul_le_mul_of_nonneg_left ((h i).trans (le_top v i)) (by norm_num : (0:ℝ) ≤ 3)
  refine le_trans (le_of_eq ?_) (trial_mono p q z e)
  simp only [quad,cubic,trial,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem single_face (A : Event 1) : pre A=oneEnd (size A) := by
  cases A with
  | fork K =>
    have f (i : Letter) : pre (K i) = size (K i) := by cases K i;rfl
    have r : size (K .a) ≤ 1 := size_limit _
    have s : size (K .b) ≤ 1 := size_limit _
    have t : size (K .c) ≤ 1 := size_limit _
    simp only [pre,size,total,top,oneEnd,f]
    split <;> omega

theorem exact_face (p : 0 ≤ u) (A : Event 1) :
    free u A=trial u (size A) (oneEnd (size A)) := by
  rw [← full p A 1 0 (by omega),single_pre p,single_face]

theorem child_floor (p : 0 ≤ u) (q : u ≤ 1) (A : Event 2) :
    quad u (size A) (middle (size A)) (last (size A)) ≤ free u A := by
  cases A with
  | fork K =>
    let m (i : Letter) := size (K i)
    obtain ⟨i,e⟩ := top_mem m
    have r := row_audit m (fun j => size_limit (K j))
    have h := route_one p q m (fun j => oneEnd (m j)) (fun j => free u (K j)) i
      (fun j => (exact_face p (K j)).ge)
    rw [e] at h
    rw [free]
    exact (quad_mono p q r.1 r.2).trans h

end Tri
end

#print axioms Tri.quad_mono
#print axioms Tri.cubic_mono
#print axioms Tri.quad_sum
#print axioms Tri.route_one
#print axioms Tri.route_two
#print axioms Tri.single_face
#print axioms Tri.exact_face
#print axioms Tri.child_floor

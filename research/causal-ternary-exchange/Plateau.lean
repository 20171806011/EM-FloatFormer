import Layers
noncomputable section
namespace Tri

def quart (u : ℝ) (a b c d e : ℕ) :=
  (1-u)^4*a+(1-u)^3*u*b+(1-u)^2*u^2*c+(1-u)*u^3*d+u^4*e

variable {u : ℝ}

theorem quart_mono (p : 0 ≤ u) (q : u ≤ 1) {a b c d e x y z w : ℕ}
    (f : b ≤ x) (g : c ≤ y) (h : d ≤ z) (i : e ≤ w) :
    quart u a b c d e ≤ quart u a x y z w := by
  have r := sub_nonneg.mpr q
  unfold quart
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by exact_mod_cast f) (by positivity)))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast g) (by positivity)))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast i) (by positivity))

theorem cubic_sum (u : ℝ) (m f g h : Letter → ℕ) :
    total (fun i => cubic u (m i) (f i) (g i) (h i))=cubic u (total m) (total f) (total g)
      (total h) := by
  simp only [cubic,total,Nat.cast_add]
  ring

theorem route_three (p : 0 ≤ u) (q : u ≤ 1) (m f g h : Letter → ℕ) (v : Letter → ℝ)
    (i : Letter) (a : ∀ j, cubic u (m j) (f j) (g j) (h j) ≤ v j) :
    quart u (total m) (total f+3*m i) (total g+3*f i) (total h+3*g i) (3*h i) ≤ direct u v := by
  have z := total_mono a
  rw [cubic_sum] at z
  have e := mul_le_mul_of_nonneg_left ((a i).trans (le_top v i)) (by norm_num : (0:ℝ) ≤ 3)
  refine le_trans (le_of_eq ?_) (trial_mono p q z e)
  simp only [quart,cubic,trial,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem four_full_lower (p : 0 ≤ u) (q : u ≤ 1) (A : Event 4) (e : size A=27) :
    3*F u ≤ free u A := by
  cases A with
  | fork K =>
    let m (i : Letter) := size (K i)
    have h : total m=27 := e
    obtain ⟨i,g⟩ := top_mem m
    have v := route_three p q m (fun j => thirdB (m j)) (fun j => thirdC (m j))
      (fun j => thirdD (m j)) (fun j => free u (K j)) i (fun j => cubic_floor p q (K j))
    rw [g,h] at v
    obtain ⟨a,b,c,d⟩ := layer_four m h
    refine le_trans (le_of_eq ?_) ((quart_mono p q a b c d).trans v)
    norm_num [quart,F,cubic]
    ring

def pad := branch cobalt cobalt cobalt

theorem pad_mass : size pad = 27 := by decide +kernel

theorem pad_free (p : 0 ≤ u) (q : u ≤ 1) : free u pad=3*F u := by
  rw [pad,free_branch,cobalt_free p q,advance,max_self,max_self,trial]
  ring

theorem plateau (p : 0 ≤ u) (q : u ≤ 1) (r s : ℕ) (h : 4 ≤ r+s) :
    Hardest u r s 27 pad ∧ Hardest u r s 9 cobalt ∧
    prob u r s pad=prob u r s cobalt ∧ prob u r s cobalt=F u/27 := by
  have t : 3 ≤ r+s := by omega
  refine ⟨⟨pad_mass,?_⟩,⟨cobalt_counts.1,?_⟩,?_,?_⟩
  · intro A g
    rw [full p _ _ _ h,full p A _ _ h,pad_free p q]
    exact four_full_lower p q A g
  · intro A g
    rw [full p _ _ _ t,full p A _ _ t,cobalt_free p q]
    exact full_lower p q A g
  · rw [prob,prob,full p pad _ _ h,full p cobalt _ _ t,pad_free p q,cobalt_free p q]
    ring
  rw [prob,full p cobalt _ _ t,cobalt_free p q]
  norm_num

end Tri
end

#print axioms Tri.quart_mono
#print axioms Tri.cubic_sum
#print axioms Tri.route_three
#print axioms Tri.four_full_lower
#print axioms Tri.pad_mass
#print axioms Tri.pad_free
#print axioms Tri.plateau

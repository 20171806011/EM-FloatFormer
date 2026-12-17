import Std

namespace WrappedGuard

theorem winding_shape (j s : Int) :
    -(1-s)+j*(1-s*s) = (j-1)+(s-j*s*s) := by
  simp only [Int.neg_sub,Int.mul_sub,Int.mul_one,Int.mul_assoc]
  omega

theorem residual_interpolation (p beta e₁ e₂ d w v : Int)
    (h : d = w+v) :
    d*p + d*beta + w*(e₁-beta)+v*(e₂-beta) = d*p+w*e₁+v*e₂ := by
  subst d
  simp only [Int.add_mul,Int.mul_sub]
  omega

theorem bounded_conserved_convex_error (w v a b e d : Int)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hd : d=w+v)
    (ha : -e ≤ a) (haa : a ≤ e) (hb : -e ≤ b) (hbb : b ≤ e) :
    -(d*e) ≤ w*a+v*b ∧ w*a+v*b ≤ d*e := by
  subst d
  have h1 := Int.mul_le_mul_of_nonneg_left ha hw
  have h2 := Int.mul_le_mul_of_nonneg_left haa hw
  have h3 := Int.mul_le_mul_of_nonneg_left hb hv
  have h4 := Int.mul_le_mul_of_nonneg_left hbb hv
  simp only [Int.mul_neg,Int.add_mul] at *
  omega

theorem guard_integer_strip (P B n : Int) (hP : 0 ≤ P)
    (hu : P*n < P*(B+1)) (hl : P*(-(B+1)) < P*n) :
    -B≤n ∧ n≤B := by
  constructor
  · by_cases h : -B≤n
    · exact h
    · have bad := Int.mul_le_mul_of_nonneg_left (show n≤ -(B+1) by omega) hP
      omega
  · by_cases h : n≤B
    · exact h
    · have bad := Int.mul_le_mul_of_nonneg_left (show B+1≤n by omega) hP
      omega

theorem half_square_parity (j n r u v : Int) (hj : j=n+n+r) (hv : v+v=u) :
    j*v=n*u+r*v := by
  rw [hj,←hv]
  simp only [Int.add_mul,Int.mul_add]

theorem reflected_quadratic_change (x y q : Int) :
    (q*y-y*y)-(q*x-x*x)=(y-x)*(q-y-x) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm]
  omega

theorem increasing_quadratic_change (x y q : Int) :
    (q*y+y*y)-(q*x+x*x)=(y-x)*(q+y+x) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm]
  omega

theorem early_branch_ceiling (p q : Int) :
    (p*q-(p*p+p*p))+(p*q-(p*p+p*p))+
    (p*q-(p*p+p*p))+(p*q-(p*p+p*p))+
    (p*q-(p*p+p*p))+(p*q-(p*p+p*p))+
    (p*q-(p*p+p*p))+(p*q-(p*p+p*p)) ≤ q*q := by
  have h : 0 ≤ (p+p+p+p-q)*(p+p+p+p-q) := by
    by_cases hp : 0 ≤ p+p+p+p-q
    · exact Int.mul_nonneg hp hp
    · have hn : 0 ≤ -(p+p+p+p-q) := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm] at h
  omega

def circ100 (z : Int) : Int := min (z % 10000) (10000-z % 10000)

def gap (i : Int) :=
  min (circ100 (100*i+2*i*i)) (min (circ100 (100*i+i*i))
   (min (circ100 (100*i)) (min (circ100 (100*i-i*i)) (circ100 (100*i-2*i*i)))))

theorem half_step_alias : gap 50=0 := by decide

theorem hundred_grid_winner : gap 71=2059 := by decide

set_option maxRecDepth 4096 in
theorem hundred_grid_exact_unique_max :
    ∀ i : Fin 101, gap i.val ≤ 2059 ∧ (gap i.val = 2059 → i.val=71) := by decide

theorem normalized_fixture_budget :
    (44 : Int) < 1000 ∧ 2202 < (3000 : Int) ∧
    (2020 : Int) < 2059 ∧ (2060 : Int) > 2059 := by decide

#print axioms winding_shape
#print axioms residual_interpolation
#print axioms bounded_conserved_convex_error
#print axioms guard_integer_strip
#print axioms half_square_parity
#print axioms reflected_quadratic_change
#print axioms increasing_quadratic_change
#print axioms early_branch_ceiling
#print axioms half_step_alias
#print axioms hundred_grid_winner
#print axioms hundred_grid_exact_unique_max
#print axioms normalized_fixture_budget

end WrappedGuard

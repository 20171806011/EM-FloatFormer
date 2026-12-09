import Std

namespace HybridGuard

def within (e p q : Int) : Prop := -e ≤ p-q ∧ p-q ≤ e

def conflict (h D x y : Int) : Prop :=
  x < y ∧ y-x ≤ h ∧ D < y*y-x*x

theorem overlapping_closed_reports (e x y : Int) :
    (∃ z : Int, within e z x ∧ within e z y) ↔
       (-e-e ≤ y-x ∧ y-x ≤ e+e) := by
  unfold within
  constructor
  · rintro ⟨z,hx,hy⟩
    omega
  · intro hb
    exact ⟨max (x-e) (y-e), by
      simp only [Int.max_def]
      split <;> omega⟩

theorem lower_role_polynomial (x h : Int) :
    (x+h)*(x+h)-x*x = h*(x+x+h) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm]
  omega

theorem strict_pair_enters_lower_role (x y h D : Int)
    (hc : conflict h D x y) (hx : 0 ≤ x) : D < h*(x+x+h) := by
  unfold conflict at hc
  have h1 := Int.mul_le_mul_of_nonneg_left
     (show y ≤ x+h by omega) (show 0 ≤ y by omega)
  have h2 := Int.mul_le_mul_of_nonneg_right
     (show y ≤ x+h by omega) (show 0 ≤ x+h by omega)
  have h3 := lower_role_polynomial x h
  omega

theorem same_opposite_neighbor (x y z : Bool) (h : x ≠ z) (k : y ≠ z) :
    x = y := by cases x <;> cases y <;> cases z <;> simp_all

theorem square_guard_simple_width (x y w U : Int)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hU : y ≤ U) (hw : y-x ≤ w) :
    y*y-x*x ≤ (U+U)*w := by
  have h0 := Int.mul_le_mul_of_nonneg_right
    (show x+y ≤ U+U by omega) (show 0 ≤ y-x by omega)
  have h1 := Int.mul_le_mul_of_nonneg_left hw (show 0 ≤ U+U by omega)
  have he : (x+y)*(y-x) = y*y-x*x := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm]
    omega
  omega

theorem separated_repeated_stripes (i j x y w h : Int)
    (hij : i+3 ≤ j) (hw : 0 ≤ w) (hh : h ≤ w+w)
    (hx : x < (i+1)*w) (hy : j*w ≤ y) : h < y-x := by
  have hp := Int.mul_le_mul_of_nonneg_right hij hw
  simp only [Int.add_mul] at hp hx
  have h3 : (3 : Int)*w = w+w+w := by omega
  rw [h3] at hp
  rw [Int.one_mul] at hx
  omega

theorem endpoints_never_double_count_cross_role (x y L F h : Int)
    (hx : L ≤ x) (hy : L ≤ y) (hs : x+y ≤ h) (hh : h ≤ F+L) :
    x ≤ F ∧ y ≤ F := by omega

theorem high_labels_share_at_closed_threshold (x y F h : Int)
    (hx : F < x) (hy : F < y) (hh : h ≤ F+F) : h < x+y := by omega

theorem mirrored_pair_forms_all_four_cross_edges (x y h : Int)
    (hxy : x ≤ y) (hh : y+y ≤ h) :
    x+x ≤ h ∧ x+y ≤ h ∧ y+x ≤ h ∧ y+y ≤ h := by omega

theorem triangle_with_opposite_endpoint (L x y h : Int)
    (hx : x ≤ y) (hy : y ≤ h-L) : x+L ≤ h ∧ y+L ≤ h := by omega

def witness (n : Fin 7) : Int :=
  [83,91,85,93,87,95,89][n.val]!

def adj (x y : Int) : Prop := conflict 8 1024 x y ∨ conflict 8 1024 y x

instance (x y : Int) : Decidable (adj x y) := by
  unfold adj conflict
  infer_instance

theorem seven_rational_points_make_induced_cycle :
    ∀ (i j : Fin 7), adj (witness i) (witness j) ↔
        j.val = (i.val+1)%7 ∨ i.val = (j.val+1)%7 := by decide

theorem odd_seven_not_bipartite (f : Int → Bool)
    (e01 : f 83 ≠ f 91) (e12 : f 91 ≠ f 85) (e23 : f 85 ≠ f 93)
    (e34 : f 93 ≠ f 87) (e45 : f 87 ≠ f 95) (e56 : f 95 ≠ f 89)
    (e60 : f 89 ≠ f 83) : False := by
  have h1 := same_opposite_neighbor (f 83) (f 85) (f 91) e01 e12.symm
  have h2 := same_opposite_neighbor (f 85) (f 87) (f 93) e23 e34.symm
  have h3 := same_opposite_neighbor (f 87) (f 89) (f 95) e45 e56.symm
  exact e60 (h1.trans (h2.trans h3)).symm

theorem connected_label_fixture_arithmetic :
    (9*64-15*15 : Int) = 351 ∧ 5*64 < (351 : Int) ∧ (351 : Int) ≤ 6*64 := by decide

theorem signed_transition_fixtures :
    -- L=1,U=3,D=4: F²=X²=5, compare h=3,7/2,9/2.
    (3-1 : Int)*(3-1) ≤ 5 ∧
    (7-2 : Int)*(7-2) > 5*4 ∧ (7 : Int)*(7 : Int) ≤ 4*5*4 ∧
    (9 : Int)*(9 : Int) > 4*5*4 := by decide

#print axioms overlapping_closed_reports
#print axioms lower_role_polynomial
#print axioms strict_pair_enters_lower_role
#print axioms same_opposite_neighbor
#print axioms square_guard_simple_width
#print axioms separated_repeated_stripes
#print axioms endpoints_never_double_count_cross_role
#print axioms high_labels_share_at_closed_threshold
#print axioms mirrored_pair_forms_all_four_cross_edges
#print axioms triangle_with_opposite_endpoint
#print axioms seven_rational_points_make_induced_cycle
#print axioms odd_seven_not_bipartite
#print axioms connected_label_fixture_arithmetic
#print axioms signed_transition_fixtures

end HybridGuard

import Std

namespace VarianceRobustness

theorem lower_tail_matching (m l e : Int) (hm : m = -(e*l)) :
    l-m = l+e*l := by omega

theorem wider_tail_is_strict (l u e : Int) (hl : l < u) (he : 0 < e) :
    u+e*l < u+e*u := by
  have h := Int.mul_lt_mul_of_pos_left hl he
  omega

theorem quadratic_ratio_difference (l u m q S : Int) :
    S*((u-q)*(u-q)-(l-q)*(l-q)) -
      ((u-m)*(u-m)-(l-m)*(l-m)) =
      (u-l)*((S-1)*(u+l)+(m+m)-S*(q+q)) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.mul_one, Int.one_mul]
  omega

def crossDet (aL aU bL bU : Int) : Int := aU*bL-aL*bU

theorem logconvex_two_boundary_weights_positive
    (aL aU bL bU : Int) (ha : aL < aU) (hb : bU < bL)
    (hal : 0 < aL) (hbu : 0 < bU) :
    0 < crossDet aL aU bL bU ∧ 0 < bL-bU ∧ 0 < aU-aL := by
  have h1 := Int.mul_pos (show 0 < aU-aL by omega) (show 0 < bL by omega)
  have h2 := Int.mul_pos hal (show 0 < bL-bU by omega)
  have h3 : crossDet aL aU bL bU = (aU-aL)*bL+aL*(bL-bU) := by
    simp only [crossDet, Int.sub_mul, Int.mul_sub]
    omega
  rw [h3]
  omega

theorem boundary_equalization (aL aU bL bU : Int) :
    (bL-bU)*aL+(aU-aL)*bL = crossDet aL aU bL bU ∧
    (bL-bU)*aU+(aU-aL)*bU = crossDet aL aU bL bU := by
  constructor <;>
    (simp only [crossDet, Int.sub_mul, Int.mul_sub,Int.mul_comm]; omega)

theorem two_cut_pair_improving_direction
    (pL pU qL qU : Int) (hp : 0 < pU) (hq : 0 < qU)
    (h : pL*qU < pU*qL) :
    let w := pU*qU+pU*qU
    let v := pL*qU+pU*qL
    pL*w-pU*v < 0 ∧ 0 < qL*w-qU*v := by
  dsimp
  have h1 := Int.mul_neg_of_pos_of_neg hp
    (show pL*qU-pU*qL < 0 by omega)
  have h2 := Int.mul_pos hq (show 0 < pU*qL-pL*qU by omega)
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at *
  omega

theorem pointwise_randomization_cannot_improve
    (p q n k : Int) (h₀ : 0 ≤ k) (hn : k ≤ n) :
    n * min p q ≤ k*q+(n-k)*p := by
  by_cases hp : p ≤ q
  · have h := Int.mul_nonneg h₀ (show 0 ≤ q-p by omega)
    have hx : k*q+(n-k)*p - n*p = k*(q-p) := by
      simp only [Int.sub_mul, Int.mul_sub]
      omega
    simp only [Int.min_def]
    split <;> omega
  · have h := Int.mul_nonneg (show 0 ≤ n-k by omega) (show 0 ≤ p-q by omega)
    have hx : k*q+(n-k)*p - n*q = (n-k)*(p-q) := by
      simp only [Int.sub_mul, Int.mul_sub]
      omega
    simp only [Int.min_def]
    split <;> omega

theorem fixed_gap_absorbs_stability_cost (baseline gap tail penalty e : Int)
    (h : tail+penalty+e+e ≤ gap) :
    (baseline-gap)+tail+penalty+e ≤ baseline-e := by omega

theorem scaled_concrete_ratio_bracket (l m : Int)
    (hl : 196 ≤ l) (hm : -32 ≤ m) :
    0 < 11*(3250+l)+50*m-28800 := by omega

theorem concrete_cap_inequalities :
    (420741 : Int) < 421520 ∧ (421502 : Int) < 421520 ∧
    (421520 : Int) < 421545 := by decide

#print axioms lower_tail_matching
#print axioms wider_tail_is_strict
#print axioms quadratic_ratio_difference
#print axioms logconvex_two_boundary_weights_positive
#print axioms boundary_equalization
#print axioms two_cut_pair_improving_direction
#print axioms pointwise_randomization_cannot_improve
#print axioms fixed_gap_absorbs_stability_cost
#print axioms scaled_concrete_ratio_bracket
#print axioms concrete_cap_inequalities

end VarianceRobustness

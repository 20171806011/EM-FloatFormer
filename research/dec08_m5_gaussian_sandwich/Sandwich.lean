import Lean

namespace GaussianSandwich

-- Squared numerical comparisons in the elementary Gaussian density bounds.
theorem midpoint_bound_cert : 9 * (7:Nat)^3 > 64 * 44 := by decide
theorem tail_bound_cert : 16 * (48:Nat)^2 < 6 * 79^2 := by decide

-- Errors on the two outer states have sum eL+eR. The inner state
-- and the equally weighted outer mixture have total error > 3/4.
theorem mixture_forces_failure (D eL eC eR : Nat)
    (h : 8*eC + 4*(eL+eR) > 6*D) :
    ¬ (3*eL ≤ D ∧ 3*eC ≤ D ∧ 3*eR ≤ D) := by omega

theorem mixture_forces_three_eighths (D eL eC eR : Nat)
    (h : 8*eC + 4*(eL+eR) > 6*D) :
    ¬ (8*eL ≤ 3*D ∧ 8*eC ≤ 3*D ∧ 8*eR ≤ 3*D) := by omega

def threshold (score den : Int) : Int := if 0 ≤ score then den else 0

theorem threshold_cell_optimal (score den p : Int) (hp : 0 ≤ p)
    (hb : p ≤ den) : score*p ≤ score*(threshold score den) := by
  unfold threshold
  split
  · rename_i hs
    exact Int.mul_le_mul_of_nonneg_left hb hs
  · rename_i hs
    simp only [Int.mul_zero]
    exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hp

structure Cell where
  score : Int
  accept : Int

def competingScore (xs : List Cell) : Int :=
  (xs.map fun c => c.score * c.accept).sum

def optimalScore (xs : List Cell) (den : Int) : Int :=
  (xs.map fun c => c.score * threshold c.score den).sum

theorem finite_lr_optimal (xs : List Cell) (den : Int)
    (h : ∀ c ∈ xs, 0 ≤ c.accept ∧ c.accept ≤ den) :
    competingScore xs ≤ optimalScore xs den := by
  induction xs with
  | nil => simp [competingScore, optimalScore]
  | cons c cs ih =>
    have hc := h c (by simp)
    have rest := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hb := threshold_cell_optimal c.score den c.accept hc.1 hc.2
    change c.score*c.accept + competingScore cs ≤
      c.score*threshold c.score den + optimalScore cs den
    omega

-- A likelihood-ratio score is J=m(P_center accepts)+n(P_outer rejects)
-- minus a common constant. Simultaneously lowering both error terms
-- strictly raises J for any positive coefficients.
theorem strict_domination_increases_score
    (m n total x y a b : Int) (hm : 0 < m) (hn : 0 < n)
    (ha : a < x) (hb : b < y) :
    m*(total-x) + n*(total-y) < m*(total-a) + n*(total-b) := by
  have a1 : m*(total-x) < m*(total-a) :=
    Int.mul_lt_mul_of_pos_left (by omega) hm
  have a2 : n*(total-y) < n*(total-b) :=
    Int.mul_lt_mul_of_pos_left (by omega) hn
  omega

def coordinateCapacity : List Nat → Nat
  | [] => 1
  | w :: ws => w * coordinateCapacity ws

theorem projection_capacity (widths : List Nat) (h : ∀ w ∈ widths, w ≤ 2) :
    coordinateCapacity widths ≤ 2 ^ widths.length := by
  induction widths with
  | nil => simp [coordinateCapacity]
  | cons w ws ih =>
    have hw := h w (by simp)
    have hs := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [coordinateCapacity, List.length_cons]
    rw [Nat.pow_succ]
    have H := Nat.mul_le_mul hw hs
    simpa [Nat.mul_comm] using H

theorem total_capacity (sizes : List Nat) (d : Nat)
    (h : ∀ s ∈ sizes, s ≤ 2^d) :
    sizes.sum ≤ sizes.length * 2^d := by
  induction sizes with
  | nil => simp
  | cons s ss ih =>
    have hs := h s (by simp)
    have hr := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem cache_cover_lower (sizes : List Nat) (d : Nat)
    (hc : 3^d ≤ sizes.sum) (h : ∀ s ∈ sizes, s ≤ 2^d) :
    3^d ≤ sizes.length * 2^d := Nat.le_trans hc (total_capacity sizes d h)

#print axioms midpoint_bound_cert
#print axioms tail_bound_cert
#print axioms mixture_forces_failure
#print axioms mixture_forces_three_eighths
#print axioms threshold_cell_optimal
#print axioms finite_lr_optimal
#print axioms strict_domination_increases_score
#print axioms projection_capacity
#print axioms total_capacity
#print axioms cache_cover_lower
end GaussianSandwich

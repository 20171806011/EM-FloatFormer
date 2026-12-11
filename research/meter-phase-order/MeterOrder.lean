import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

namespace MeterOrder

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Capacities of the +, -, and neutral parts; energies assigned to them. -/
def Feas (a b c q x y z : K) : Prop :=
  0 ≤ x ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ b ∧ 0 ≤ z ∧ z ≤ c ∧ x + y + z = q

def top (a c q : K) : K := min q a - max 0 (q - a - c)

theorem upper {a b c q x y z : K} (h : Feas a b c q x y z) :
    x - y ≤ top a c q := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  unfold top
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem attain {a b c q : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hq : 0 ≤ q) (hcap : q ≤ a+b+c) :
    ∃ x y z : K, Feas a b c q x y z ∧ x-y = top a c q := by
  let x := min q a
  let y := max 0 (q-a-c)
  refine ⟨x,y,q-x-y, ?_, rfl⟩
  dsimp [x,y,Feas]
  simp only [min_def, max_def]
  split_ifs <;> (repeat' constructor) <;> linarith

theorem swap {a b c q x y z : K} (h : Feas a b c q x y z) :
    Feas b a c q y x z := by
  obtain ⟨hx, hxa, hy, hyb, hz, hzc, hs⟩ := h
  exact ⟨hy, hyb, hx, hxa, hz, hzc, by linarith⟩

theorem lower {a b c q x y z : K} (h : Feas a b c q x y z) :
    -(top b c q) ≤ x-y := by
  have H := upper (swap h)
  linarith

theorem attainLower {a b c q : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hq : 0 ≤ q) (hcap : q ≤ a+b+c) :
    ∃ x y z : K, Feas a b c q x y z ∧ x-y = -(top b c q) := by
  obtain ⟨y,x,z,h,he⟩ := attain hb ha hc hq (by linarith : q ≤ b+a+c)
  exact ⟨x,y,z,swap h,by linarith⟩

/-- Independent runs. In the first part of the common phase interval the
    worst-case 6 s job energy difference for the reported integral logs. -/
def early (u : K) : K := 4-u + max 0 (u-1) - 2
def late (u : K) : K := (4-u)+1-(4-u)
def syncGap (u : K) : K := if u ≤ 2 then early u else late u

theorem synchronised (u : K) (_hu : 0 ≤ u) (_hu' : u ≤ 4) :
    1 ≤ syncGap u := by
  unfold syncGap early late
  simp only [max_def]
  split_ifs <;> linarith

theorem synchronisedSharp : syncGap (1 : ℚ) = 1 := by
  norm_num [syncGap,early,late]

/-- Two fragments of lengths x and 3-x when they occupy neighboring 4 s bins.
A logged 3 and B logged 1 per bin; this is the lower bound at fixed phase. -/
def interiorGap (x : K) : K :=
  max 0 (x-1) + max 0 (2-x) - min x 1 - min (3-x) 1

theorem interiorWorst (x : K) (_hx : 0 ≤ x) (_hx' : x ≤ 3) :
    -1 ≤ interiorGap x := by
  unfold interiorGap
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem endpointTrap :
    interiorGap (0:ℚ) = 1 ∧ interiorGap (3:ℚ) = 1 ∧ interiorGap (2:ℚ) = -1 := by
  norm_num [interiorGap]

/-- The single-window marginal bounds in a 4 s, unit-cap bin. -/
def low4 (q w : K) : K := max 0 (q+w-4)
def high4 (q w : K) : K := min q w

/-- Explicit width decomposition of [u,u+6] in the three consecutive bins.
This connects the shared-phase corollary to the actual two logged vectors. -/
theorem fromLogs (u : K) (h0 : 0 ≤ u) (h4 : u ≤ 4) :
    low4 4 (4-u) + low4 1 (min 4 (2+u)) + low4 0 (max 0 (u-2)) -
    (high4 2 (4-u) + high4 0 (min 4 (2+u)) + high4 0 (max 0 (u-2))) =
    syncGap u := by
  unfold low4 high4 syncGap early late
  by_cases h2 : u ≤ 2
  · rw [ite_eq_left h2, min_eq_right (by linarith : 2+u ≤ 4), max_eq_left (by linarith : u-2 ≤ 0)]
    rw [min_eq_left (by linarith : 2 ≤ 4-u), min_eq_left (by linarith : 0 ≤ 2+u)]
    simp only [min_self]
    rw [max_eq_right (by linarith : 0 ≤ 4+(4-u)-4), max_eq_left (by linarith : 0+0-4 ≤ (0:K))]
    have h : 1+(2+u)-4 = u-1 := by linarith
    rw [h]
    linarith
  · rw [ite_eq_right h2, min_eq_left (by linarith : 4 ≤ 2+u), max_eq_right (by linarith : 0 ≤ u-2)]
    rw [min_eq_right (by linarith : 4-u ≤ 2), min_eq_left (by linarith : (0:K) ≤ 4), min_eq_left (by linarith : 0 ≤ u-2)]
    rw [max_eq_right (by linarith : 0 ≤ 4+(4-u)-4), max_eq_right (by linarith : (0:K) ≤ 1+4-4), max_eq_left (by linarith : 0+(u-2)-4 ≤ 0)]
    linarith

/-- Once cells have been split at all cap switches, their affine contrasts need
only be tested at endpoints. Partition construction itself is a written proof. -/
theorem affineCell {v₀ v₁ l t : K} (h₀ : l ≤ v₀) (h₁ : l ≤ v₁)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : l ≤ (1-t)*v₀+t*v₁ := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h₀),
                  mul_nonneg ht (sub_nonneg.mpr h₁)]

#print axioms fromLogs
#print axioms affineCell
#print axioms upper
#print axioms attain
#print axioms swap
#print axioms lower
#print axioms attainLower
#print axioms synchronised
#print axioms synchronisedSharp
#print axioms interiorWorst
#print axioms endpointTrap

end MeterOrder

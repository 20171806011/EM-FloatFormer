import CoinRank
import CoinCompare
import CoinInfinite

noncomputable section
namespace Needle

/-- Probability of observing one specified block, conditional on score d. -/
def law (d : ℤ) (z : Word) :=
  iid false z * (1 + odds (d+score z)) / (1 + odds d)

theorem law_pos (d : ℤ) (z : Word) : 0 < law d z := by
  have p := odds_pos d
  have t := odds_pos (d+score z)
  have q := iid_pos false z
  unfold law
  positivity

theorem law_of_history (x z : Word) : future mix x z = law (score x) z := by
  rw [future,prior_split,prior_split,iid_cat,score_append,law]
  have q := iid_pos false x
  have t := odds_pos (score x)
  field_simp

theorem law_linear (d : ℤ) (z : Word) :
    law d z = (1-posterior d)*iid false z + posterior d*iid true z := by
  rw [law,odds_shift,posterior,ratio]
  have p := odds_pos d
  field_simp
  ring

theorem law_block (d : ℤ) (x y : Word) :
    law d (x++y) = law d x * law (d+score x) y := by
  rw [law,law,law,iid_cat,score_append,add_assoc]
  have p := odds_pos d
  have q := odds_pos (d+score x)
  field_simp

/-- Exact change of scale after conditioning. -/
def factor (d e : ℤ) (z : Word) := (iid false z * iid true z)/(law d z * law e z)

theorem factor_block (d e : ℤ) (x y : Word) :
    factor d e (x++y) = factor d e x * factor (d+score x) (e+score x) y := by
  rw [factor,factor,factor,law_block,law_block,iid_cat,iid_cat]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem amplification (d e : ℤ) (z : Word) :
    curve (e+score z) - curve (d+score z) = factor d e z * (curve e - curve d) := by
  have p := odds_pos d
  have q := odds_pos e
  have r := odds_pos (d+score z)
  have s := odds_pos (e+score z)
  have l := iid_pos false z
  simp only [factor,law,curve,posterior,ratio]
  field_simp
  rw [odds_shift,odds_shift]
  ring

def test (d : ℤ) (n : ℕ) (F : Word → ℝ) :=
  nodes n (fun z => law d z * F z) []

theorem linear_test (d : ℤ) (n : ℕ) (F : Word → ℝ) :
    test d n F = (1-posterior d)*avg false n F + posterior d*avg true n F := by
  have u : (fun z => law d z * F z) = fun z =>
      (1-posterior d)*(iid false z * F z) + posterior d*(iid true z * F z) := by
    funext z
    rw [law_linear]
    ring
  rw [test,u,node_sum,node_scale,node_scale,expectation_nodes,expectation_nodes]

theorem test_gap (d e : ℤ) (n : ℕ) (F : Word → ℝ)
    (u : ∀ z : Word, z.length = n → 0 ≤ F z ∧ F z ≤ 1) :
    |test e n F - test d n F| ≤ |posterior e - posterior d| := by
  have q : |avg true n F - avg false n F| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · have h := avg_gap (F := F) (G := F) (n := n) (d := 1) false true
        (fun x y p s => by linarith only [(u x p).2,(u y s).1])
      linarith
    exact avg_gap _ _ (fun x y p s => by linarith only [(u x p).2,(u y s).1])
  rw [linear_test,linear_test,show
      (1-posterior e)*avg false n F + posterior e*avg true n F -
       ((1-posterior d)*avg false n F + posterior d*avg true n F) =
        (posterior e-posterior d)*(avg true n F - avg false n F) by ring,
      abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) q

end Needle

#print axioms Needle.law_pos
#print axioms Needle.law_of_history
#print axioms Needle.law_linear
#print axioms Needle.law_block
#print axioms Needle.factor_block
#print axioms Needle.amplification
#print axioms Needle.linear_test
#print axioms Needle.test_gap

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SelectorOrder

theorem neutral_split_lb (J : ℝ → ℝ) (mono : Monotone J)
    (x : ℝ) : J (1/2) ≤ max (J x) (J (1-x)) := by
  rcases le_total x (1/2) with h|h
  · exact (mono (show (1/2 : ℝ) ≤ 1-x by linarith)).trans (le_max_right ..)
  · exact (mono h).trans (le_max_left ..)

theorem target_split_lb (J : ℝ → ℝ) (x : ℝ)
    (hx : 0 ≤ x) (hy : x ≤ 1) (h0 : J 0 = 0) (h1 : J 1 = 2)
    (chord : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y * J 1 + (1-y) * J 0 ≤ J y) :
    2 ≤ J x + J (1-x) := by
  have ha := chord x hx hy
  have hb := chord (1-x) (by linarith) (by linarith)
  rw [h0,h1] at ha hb
  linarith

theorem order_prism_coordinates (a b t : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 1-b ∧ 0 ≤ b-a ∧ 0 ≤ a ∧ 0 ≤ 1-t ∧ 0 ≤ t ∧
    (1-b)+(b-a)+a=1 ∧ (b-a)+a=b ∧ (1-t)+t=1 := by
  exact ⟨by linarith, by linarith, ha, by linarith, ht, by ring, by ring, by ring⟩

def loss (a b n j : Bool) : ℚ :=
  if j then
    if b == a then 2/3
    else if b == n then 2/3 else 0
  else
    if a == b then 2/3
    else if a == n then 2/3 else 0

def visible (a b n : Bool) : ℚ :=
  if a == b && b == n then 2/3 else max (loss a b n false) (loss a b n true)

theorem deterministic_worst_lower : ∀ a b n : Bool,
    2/3 ≤ max (loss a b n false) (loss a b n true) := by decide +kernel

theorem public_mix_lower_each_vertex : ∀ a b n : Bool,
    2/3 ≤ loss a b n false + loss a b n true := by decide +kernel

theorem equal_mix_attains :
    (loss true false false false + loss false true false false)/2 = 1/3 ∧
    (loss true false false true + loss false true false true)/2 = 1/3 := by decide +kernel

theorem visible_vertex_lower : ∀ a b n : Bool, 2/3 ≤ visible a b n := by decide +kernel

end SelectorOrder

#print axioms SelectorOrder.neutral_split_lb
#print axioms SelectorOrder.target_split_lb
#print axioms SelectorOrder.order_prism_coordinates
#print axioms SelectorOrder.deterministic_worst_lower
#print axioms SelectorOrder.public_mix_lower_each_vertex
#print axioms SelectorOrder.equal_mix_attains
#print axioms SelectorOrder.visible_vertex_lower

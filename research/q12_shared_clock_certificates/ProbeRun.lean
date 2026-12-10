import Mathlib.Data.Finset.Card
namespace SealedAlignment.Probe

/-- If a fixed threshold bank distinguishes adjacent integer offsets, it included that cut. -/
theorem cut_necessary (C : Finset ℤ) (x : ℤ)
    (h : ¬ ∀ q ∈ C, (x ≤ q ↔ x+1 ≤ q)) : x ∈ C := by
  by_contra hn
  apply h
  intro q hq
  have ne : q ≠ x := fun eq => hn (eq ▸ hq)
  omega

/-- Each exact threshold transcript is order-convex. Signs are stored separately
    as the queried thresholds answered true and false on that path. -/
theorem transcript_interval (yes no : Finset ℤ) (x y z : ℤ)
    (hxy : x≤y) (hyz : y≤z)
    (hx : (∀ q ∈ yes, x≤q) ∧ (∀ q ∈ no, q<x))
    (hz : (∀ q ∈ yes, z≤q) ∧ (∀ q ∈ no, q<z)) :
    (∀ q ∈ yes,y≤q) ∧ (∀ q ∈ no,q<y) := by
  exact ⟨fun q h => hyz.trans (hz.1 q h), fun q h => (hx.2 q h).trans_le hxy⟩

inductive Tree : Type
| leaf
| node (below above : Tree)

def depth : Tree → ℕ
| .leaf => 0
| .node a b => max (depth a) (depth b)+1

def leaves : Tree → ℕ
| .leaf => 1
| .node a b => leaves a + leaves b

theorem leaves_bound (t : Tree) : leaves t ≤ 2^(depth t) := by
  induction t with
  | leaf => decide
  | node a b ha hb =>
    change leaves a + leaves b ≤ 2^(max (depth a) (depth b)+1)
    have h₁ := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_left (depth a) (depth b))
    have h₂ := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_right (depth a) (depth b))
    rw [Nat.pow_succ]; omega

end SealedAlignment.Probe

#print axioms SealedAlignment.Probe.cut_necessary
#print axioms SealedAlignment.Probe.transcript_interval
#print axioms SealedAlignment.Probe.leaves_bound


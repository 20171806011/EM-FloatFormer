import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
Clean recursive pebbling on the line. States are finite sets of marked vertices.
Node 0 is a permanent uncharged input. Charges are twice midpoint occupancy.
The source state may hold other pebbles, which are carried through the bridge.
-/
namespace CleanRecursion

/-- A witnessed walk, with the actual sequence of toggles, doubled midpoint
occupancies, and maximum state cardinality. Reversing a legal place step is
exactly the reversible uncompute rule. Joining walks does not duplicate an edge. -/
inductive Walk (n : Nat) :
    Finset Nat → Finset Nat → List Nat → List Nat → Nat → Prop where
  | place {s : Finset Nat} {i : Nat} (anchor : i = 0 ∨ i ∈ s)
      (bound : i+1 ≤ n) (vacant : i+1 ∉ s) :
      Walk n s (insert (i+1) s) [i+1] [2*s.card+1] (s.card+1)
  | reverse {s t w c p} (h : Walk n s t w c p) :
      Walk n t s w.reverse c.reverse p
  | join {s t u w₁ w₂ c₁ c₂ p₁ p₂}
      (h₁ : Walk n s t w₁ c₁ p₁) (h₂ : Walk n t u w₂ c₂ p₂) :
      Walk n s u (w₁++w₂) (c₁++c₂) (max p₁ p₂)

/-- Three independent child plans, with the first and third spanning the same
left interval. The last child is run backwards while the final target is held. -/
inductive Plan : Nat → Type where
  | atom : Plan 1
  | cut {a b : Nat} (left : Plan a) (right : Plan b) (undo : Plan a) : Plan (a+b)

namespace Plan

def moves {w} : Plan w → Nat → List Nat
  | .atom, x => [x+1]
  | .cut (a := a) l r u, x =>
    (l.moves x ++ r.moves (x+a)) ++ (u.moves x).reverse

def charges {w} : Plan w → Nat → List Nat
  | .atom, c => [2*c+1]
  | .cut l r u, c =>
    (l.charges c ++ r.charges (c+1)) ++ (u.charges (c+1)).reverse

def peak {w} : Plan w → Nat
  | .atom => 1
  | .cut l r u => max (max l.peak (r.peak+1)) (u.peak+1)

theorem width_pos {w} (p : Plan w) : 0 < w := by
  induction p with
  | atom => decide
  | cut l r u hl hr hu => omega

/-- Soundness of the split recurrence for *any* three clean child plans.
The result retains all initial marks and adds only the target. Reported
occupancies include all the pebbles already resident on entry. -/
theorem realizes {w} (p : Plan w) (n x : Nat) (s : Finset Nat)
    (anchor : x = 0 ∨ x ∈ s) (bound : x+w ≤ n)
    (vacant : ∀ j, x < j → j ≤ x+w → j ∉ s) :
    Walk n s (insert (x+w) s) (p.moves x) (p.charges s.card) (s.card+p.peak) := by
  induction p generalizing x s with
  | atom =>
    exact Walk.place anchor bound (vacant (x+1) (by omega) (by omega))
  | @cut a b l r u hl hr hu =>
    have ha := width_pos l
    have hb := width_pos r
    have hm : x+a ∉ s := vacant _ (by omega) (by omega)
    have he : x+(a+b) ∉ s := vacant _ (by omega) (by omega)
    have w₁ := hl x s anchor (by omega) (by
      intro j hj hj'
      exact vacant _ hj (by omega))
    have w₂ := hr (x+a) (insert (x+a) s) (Or.inr (Finset.mem_insert_self ..)) (by omega) (by
      intro j hj hj'
      simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, vacant j (by omega) (by omega)⟩)
    have au : x = 0 ∨ x ∈ insert (x+(a+b)) s :=
      anchor.imp_right (fun h => Finset.mem_insert_of_mem h)
    have w₃ := hu x (insert (x+(a+b)) s) au (by omega) (by
      intro j hj hj'
      simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, vacant j hj (by omega)⟩)
    rw [Finset.card_insert_of_notMem hm, Nat.add_assoc x a b] at w₂
    rw [Finset.card_insert_of_notMem he, Finset.insert_comm] at w₃
    have walk := (w₁.join w₂).join w₃.reverse
    simpa only [moves, charges, peak, Nat.add_max_add_left, Nat.add_assoc,
      Nat.add_left_comm 1, Nat.add_comm 1] using walk

end Plan

/-- Unindexed width recurrence keeps the balanced plan definition transparent;
the theorem below identifies its width with 2^h. -/
def width : Nat → Nat
  | 0 => 1
  | h+1 => width h + width h

def balanced : (h : Nat) → Plan (width h)
  | 0 => .atom
  | h+1 => .cut (balanced h) (balanced h) (balanced h)

theorem balanced_width (h : Nat) : width h = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [width, ih, pow_succ]; omega

theorem balanced_length (h x : Nat) : ((balanced h).moves x).length = 3^h := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    simp only [balanced, Plan.moves, List.length_append, List.length_reverse, ih, pow_succ]
    omega

theorem balanced_peak (h : Nat) : (balanced h).peak = h+1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [balanced, Plan.peak, ih]

/-- Occupancy generating function for balanced recursion. The coefficient of
z^(2c+1+2j) counts the steps spent at midpoint c+j+1/2. -/
def weight {R : Type*} [CommSemiring R] (z : R) (cs : List Nat) : R :=
  (cs.map (fun k => z^k)).sum

theorem weight_append {R : Type*} [CommSemiring R] (z : R) (cs ds : List Nat) :
    weight z (cs++ds) = weight z cs + weight z ds := by
  simp [weight]

theorem weight_reverse {R : Type*} [CommSemiring R] (z : R) (cs : List Nat) :
    weight z cs.reverse = weight z cs := by
  simp [weight, List.map_reverse]

theorem balanced_midpoint_polynomial {R : Type*} [CommSemiring R] (z : R) (h c : Nat) :
    weight z ((balanced h).charges c) = z^(2*c+1) * (1+2*z^2)^h := by
  induction h generalizing c with
  | zero => simp [balanced, Plan.charges, weight]
  | succ h ih =>
    simp only [balanced, Plan.charges, weight_append, weight_reverse, ih]
    rw [show 2*(c+1)+1 = (2*c+1)+2 by omega, pow_add, pow_succ (1+2*z^2)]
    ring

#print axioms balanced_midpoint_polynomial
#print axioms Plan.width_pos
#print axioms weight_append
#print axioms weight_reverse
#print axioms Plan.realizes
#print axioms balanced_width
#print axioms balanced_length
#print axioms balanced_peak

end CleanRecursion

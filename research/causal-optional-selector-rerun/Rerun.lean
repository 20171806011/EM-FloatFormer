import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Rerun

-- Multiplication by 56 clears every denominator.  The all-zero query
-- has constant zero probability and is handled separately in the text.
def post (l d unanimous : Bool) : ℕ :=
  if d then
    if l then (if unanimous then 41 else 35)
    else (if unanimous then 15 else 21)
  else if l then 42 else 14

def report (l d r full full' flip : Bool) : Bool :=
  decide (post l d full ≠ post ((l ^^ r) ^^ (flip && d)) d full')

theorem same_contract :
    ∀ l d r full : Bool, report l d r full full false = r := by decide

theorem reweight :
    ∀ l d r full : Bool, report l d r full (!full) false = (r || d) := by decide

theorem opposite :
    ∀ l d r : Bool, report l d r false false true = (r ^^ d) := by decide

-- A query sensitive only to slot 24 distinguishes counterfactual worlds
-- invisible to a controller that skipped the extra probes.
theorem skipped_ambiguity :
    ∀ l : Bool, report l true false false false false = false ∧
       report l true false false false true = true := by decide

-- A is the old row's action at the high column; B is its action at 24.
-- b toggles the query's coefficient at 24.  The coefficient at the
-- reported column is zero in all four extraction tests.
def stable (A B eps full b : Bool) : Bool :=
  A || ((eps && full) && (b ^^ B))
def moved (A B eps b : Bool) : Bool :=
  A ^^ (eps && (b ^^ B))

theorem stable_from_post :
    ∀ l A B eps full b : Bool,
      report l (b ^^ B) A full (full && !eps) false = stable A B eps full b := by decide

theorem moved_from_post :
    ∀ l A B eps b : Bool,
      report l (b ^^ B) A false false eps = moved A B eps b := by decide

theorem recover_stable :
    ∀ A B eps full : Bool,
      (stable A B eps full false && stable A B eps full true) = A := by decide

theorem recover_moved :
    ∀ A B eps : Bool,
      (moved A B eps false ^^ moved A B eps true) = eps ∧
      moved A B eps false = (A ^^ (eps && B)) := by decide

theorem stable_fibre {X : Type} (A B eps : X → Bool) (full : Bool) (x y : X)
    (same : ∀ b, stable (A x) (B x) (eps x) full b =
                 stable (A y) (B y) (eps y) full b) :
    A x = A y := by
  calc
    A x = _ := (recover_stable _ (B x) (eps x) full).symm
    _ = _ := by rw [same false, same true]
    _ = A y := recover_stable _ _ _ _

theorem moved_fibre {X : Type} (A B eps : X → Bool) (x y : X)
    (same : ∀ b, moved (A x) (B x) (eps x) b =
                 moved (A y) (B y) (eps y) b) :
    eps x = eps y ∧ (A x ^^ (eps x && B x)) = (A y ^^ (eps y && B y)) := by
  have a := recover_moved (A x) (B x) (eps x)
  have b := recover_moved (A y) (B y) (eps y)
  rw [same false, same true] at a
  exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

-- Not enough to recover the *original* action on a mixed turn.
theorem hidden_action :
    (∀ b : Bool, moved false false true b = moved true true true b) ∧
     (15 ^^^ 24:ℕ) = 23 ∧ (24 ^^^ 24:ℕ) = 0 ∧
     ((15 &&& 8 : ℕ) = 8 ∧ (23 &&& 8 : ℕ) = 0 ∧ (24 &&& 8 : ℕ) = 8) := by
  decide

def shifted (g : ℕ) (flag : Bool) : ℕ := if flag then g ^^^ 24 else g
def space (f g : Bool) :=
  let a := shifted 15 f
  let b := shifted 48 g
  [0,a,b,a ^^^ b]
def ambient := [0,15,48,63,24,23,40,39]
theorem witness_cap :
    (2^24+2^21 : ℕ) < 2^27 ∧ (2^25+2^22 : ℕ) < 2^27 ∧
    (2^16*8+2048*4*64 : ℕ)*8 ≤ 2^27 := by decide

theorem two_columns :
    ∀ f g : Bool,
      (space f g).Nodup ∧
      ((space f g).all fun t => ambient.contains t) = true := by decide

theorem generic_joint :
    ((List.range 64).all fun z =>
      decide (z ∈ ambient) ||
      (([false,true].all fun f => [false,true].all fun g =>
          decide (z ∉ space f g) && decide ((z ^^^ 24) ∉ space f g)))) = true := by
  decide

theorem shifted_plane :
    (15 ^^^ 24:ℕ) ∈ space true false ∧ (15 ^^^ 24:ℕ) ∉ space false false := by
  decide

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- Price *only* the three mixed outcomes on the zero class. Each fixed
-- terminal record covering one side consumes a fibre of mass at most 1/8,
-- or 1/64 for both.  This needs no generic third direction.
theorem plane_protection {q k r : R} (nn : 0 ≤ r) (fee : (64*q-k)*3/56 ≤ r) :
    (64*q-k)/28 ≤ r := by linarith

theorem class_zero {q m k u r s v : R} (nn : 0 ≤ q)
    (skip : (64*(1-q)-m)/28 ≤ r)
    (mixed : (192*q-k)/28 ≤ s)
    (unanimous : 0 ≤ v) :
    3*q+(64-(m+k+u))/28+u/28 ≤ r+s+v := by linarith

theorem exclude_zero {u q : R} (nn : 0 ≤ q) (pos : 1 ≤ u)
    (small : 3*q+u/28 ≤ 3/224) : False := by linarith

end Rerun
end

#print axioms Rerun.same_contract
#print axioms Rerun.reweight
#print axioms Rerun.opposite
#print axioms Rerun.skipped_ambiguity
#print axioms Rerun.stable_from_post
#print axioms Rerun.moved_from_post
#print axioms Rerun.recover_stable
#print axioms Rerun.recover_moved
#print axioms Rerun.stable_fibre
#print axioms Rerun.moved_fibre
#print axioms Rerun.hidden_action
#print axioms Rerun.witness_cap
#print axioms Rerun.two_columns
#print axioms Rerun.generic_joint
#print axioms Rerun.shifted_plane
#print axioms Rerun.plane_protection
#print axioms Rerun.class_zero
#print axioms Rerun.exclude_zero

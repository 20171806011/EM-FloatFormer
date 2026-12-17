import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Q16Cube
variable {A T K G : Type*} [AddCommGroup G]
abbrev Tensor (A T K G : Type*) := A → T → K → G

/-- The additive chart, with one anchor for each coordinate. It applies also
to a multiplicative complex group via its additive type synonym, without
choosing/unwrapping real phase angles. -/
def cube (h : Tensor A T K G) (a0 a : A) (t0 t : T) (k0 k : K) : G :=
  h a t k - h a t k0 - h a t0 k - h a0 t k +
    h a t0 k0 + h a0 t k0 + h a0 t0 k - h a0 t0 k0

def lift (g : A → K → G) (x : T → K → G) (b : A → T → G) : Tensor A T K G :=
  fun a t k => g a k + x t k + b a t

theorem cube_add (h p : Tensor A T K G) (a0 a : A) (t0 t : T) (k0 k : K) :
    cube (fun a t k => h a t k + p a t k) a0 a t0 t k0 k =
      cube h a0 a t0 t k0 k + cube p a0 a t0 t k0 k := by
  unfold cube
  simp only [sub_eq_add_neg, neg_add_rev]
  abel

theorem cube_sub (h p : Tensor A T K G) (a0 a : A) (t0 t : T) (k0 k : K) :
    cube (fun a t k => h a t k - p a t k) a0 a t0 t k0 k =
      cube h a0 a t0 t k0 k - cube p a0 a t0 t k0 k := by
  unfold cube
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  abel

/-- The three exact nuisance families: per-chain frequency response, arbitrary
per-emission common spectrum, and frequency-flat per-chain frame state. -/
theorem pairwise_nuisance (g : A → K → G) (x : T → K → G) (b : A → T → G)
    (a0 a : A) (t0 t : T) (k0 k : K) :
    cube (lift g x b) a0 a t0 t k0 k = 0 := by
  unfold cube lift
  abel

theorem invariant (h : Tensor A T K G) (g : A → K → G) (x : T → K → G) (b : A → T → G)
    (a0 a : A) (t0 t : T) (k0 k : K) :
    cube (fun a t k => h a t k + lift g x b a t k) a0 a t0 t k0 k =
      cube h a0 a t0 t k0 k := by
  rw [cube_add, pairwise_nuisance, add_zero]

/-- All anchored cubes form a complete invariant, not merely valid examples:
zero cube difference means an explicitly factorizable pairwise nuisance. -/
theorem complete_gauge (h p : Tensor A T K G) (a0 : A) (t0 : T) (k0 : K) :
    (∀ a t k, cube p a0 a t0 t k0 k = cube h a0 a t0 t k0 k) ↔
      ∃ (g : A → K → G) (x : T → K → G) (b : A → T → G),
        ∀ a t k, p a t k = h a t k + lift g x b a t k := by
  constructor
  · intro eq
    let R := fun a t k => p a t k - h a t k
    have z : ∀ a t k, cube R a0 a t0 t k0 k=0 := by
      intro a t k
      unfold R
      rw [cube_sub, eq, sub_self]
    let g := fun a k => R a t0 k
    let x := fun t k => R a0 t k - R a0 t0 k
    let b := fun a t => R a t k0 - R a t0 k0 - R a0 t k0 + R a0 t0 k0
    refine ⟨g,x,b,?_⟩
    intro a t k
    have e : lift g x b a t k = R a t k := by
      calc
        _ = R a t k - cube R a0 a t0 t k0 k := by
          unfold lift g x b cube
          abel
        _ = _ := by rw [z]; simp
    rw [e]
    unfold R
    abel
  · rintro ⟨g,x,b,H⟩ a t k
    have eq : p = fun a t k => h a t k + lift g x b a t k := by
      funext aa tt kk
      exact H aa tt kk
    rw [eq]
    exact invariant h g x b a0 a t0 t k0 k

/-- An independent repeat of the same nuisance on a reference path separates
the physical cube from data corruption; both are measured in the same chart. -/
theorem cocorrection (h d : Tensor A T K G) (a0 a : A) (t0 t : T) (k0 k : K) :
    cube (fun a t k => h a t k+d a t k) a0 a t0 t k0 k -
      cube d a0 a t0 t k0 k = cube h a0 a t0 t k0 k := by
  rw [cube_add]
  abel

/-- Per-chain CPO may drift arbitrarily; only differential STO drift enters
this cross-time/chain/frequency cube. k is in physical index coordinates. -/
theorem differential_delay (φ τ : A → T → ℝ) (a0 a : A) (t0 t : T) (k0 k : ℝ) :
    cube (fun a t k => φ a t+τ a t*k) a0 a t0 t k0 k =
      (k-k0)*((τ a t-τ a t0)-(τ a0 t-τ a0 t0)) := by
  unfold cube
  ring

/-- Explicit quarter-turn model: turning one receive chain at only one
epoch on the upper tone leaves any old or single-anchor calibration blind. -/
def step (a t k : Bool) : ℤ := if a && t && k then 2 else 0

theorem anchor_invisible (a t : Bool) : step a t false = 0 := by cases a <;> cases t <;> decide
theorem old_invisible (a k : Bool) : step a false k = 0 := by cases a <;> cases k <;> decide
theorem drift_aliased (a t k : Bool) : step a t k + -(step a t k) = 0 := by abel
theorem opposite_cube : cube step false true false true false true = 2 ∧
    cube (fun (_ _ _ : Bool) => (0:ℤ)) false true false true false true = 0 := by decide
theorem opposite_circular_loss (realReadout : ℝ) :
    max (1-realReadout) (1+realReadout) ≥ 1 := by
  rcases le_total realReadout 0 with h|h
  · refine le_max_left _ _ |>.trans' ?_
    linarith
  · refine le_max_right _ _ |>.trans' ?_
    linarith

section Multiplicative
variable {M : Type*} [CommGroup M]

/-- Interpret the abstract additive group lemma on a nonzero multiplicative
group (e.g. units of the complex field), without selecting logarithms. -/
def cubeMul (h : Tensor A T K M) (a0 a : A) (t0 t : T) (k0 k : K) : M :=
  Additive.toMul (cube (fun a t k => Additive.ofMul (h a t k)) a0 a t0 t k0 k)

theorem complete_gauge_mul (h p : Tensor A T K M) (a0 : A) (t0 : T) (k0 : K) :
    (∀ a t k, cubeMul p a0 a t0 t k0 k = cubeMul h a0 a t0 t k0 k) ↔
      ∃ (g : A → K → M) (x : T → K → M) (b : A → T → M),
        ∀ a t k, p a t k = h a t k * (g a k * x t k * b a t) := by
  let h' := fun a t k => Additive.ofMul (h a t k)
  let p' := fun a t k => Additive.ofMul (p a t k)
  have H := complete_gauge h' p' a0 t0 k0
  constructor
  · intro e
    obtain ⟨g,x,b,f⟩ := H.mp (fun a t k => Additive.toMul.injective (e a t k))
    refine ⟨(fun a k => Additive.toMul (g a k)), (fun t k => Additive.toMul (x t k)),
      (fun a t => Additive.toMul (b a t)),?_⟩
    intro a t k
    exact congrArg Additive.toMul (f a t k)
  · rintro ⟨g,x,b,f⟩ a t k
    have hh := H.mpr ⟨(fun a k => Additive.ofMul (g a k)), (fun t k => Additive.ofMul (x t k)),
      (fun a t => Additive.ofMul (b a t)), fun a t k => congrArg Additive.ofMul (f a t k)⟩
    exact congrArg Additive.toMul (hh a t k)
end Multiplicative

end Q16Cube
#print axioms Q16Cube.cube_add
#print axioms Q16Cube.cube_sub
#print axioms Q16Cube.pairwise_nuisance
#print axioms Q16Cube.invariant
#print axioms Q16Cube.complete_gauge
#print axioms Q16Cube.cocorrection
#print axioms Q16Cube.differential_delay
#print axioms Q16Cube.anchor_invisible
#print axioms Q16Cube.old_invisible
#print axioms Q16Cube.drift_aliased
#print axioms Q16Cube.opposite_cube
#print axioms Q16Cube.opposite_circular_loss
#print axioms Q16Cube.complete_gauge_mul

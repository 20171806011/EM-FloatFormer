import Std

namespace PhaseStability

theorem xor_cross_iff (a b a' b' : Bool) :
    ((a ^^ b) = (a' ^^ b')) ↔ ((a ^^ b') = (a' ^^ b)) := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> decide

def code (F : X → I → Bool) (G : Y → I → Bool) (x : X) (y : Y) :
    I → Bool := fun i => F x i ^^ G y i

theorem code_cross_iff (F : X → I → Bool) (G : Y → I → Bool)
    (x x' : X) (y y' : Y) :
    code F G x y = code F G x' y' ↔ code F G x y' = code F G x' y := by
  constructor <;> intro h <;> funext i
  · exact (xor_cross_iff (F x i) (G y i) (F x' i) (G y' i)).mp
      (congrFun h i)
  · exact (xor_cross_iff (F x i) (G y i) (F x' i) (G y' i)).mpr
      (congrFun h i)

theorem cross_phase (x x' y y' : Int) :
    (x + y') - (x' + y) = (x - y) - (x' - y') := by omega

theorem cross_wrapped_phase (x x' y y' period : Int) :
    ((x + y') - (x' + y)) % period = ((x - y) - (x' - y')) % period := by
  rw [cross_phase]

theorem cross_mass_same (a b a' b' : Bool) (p q p' q' : Nat) :
    (if (a ^^ b) = (a' ^^ b') then p*q*p'*q' else 0) =
    (if (a ^^ b') = (a' ^^ b) then p*q'*p'*q else 0) := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp <;> ac_rfl

open scoped Classical in
theorem cross_vector_mass_same {I : Type v} (F : X → I → Bool) (G : Y → I → Bool)
    (x x' : X) (y y' : Y) (wx : X → Nat) (wy : Y → Nat) :
    (if ∀ i, code F G x y i = code F G x' y' i
      then wx x * wy y * wx x' * wy y' else 0) =
    (if ∀ i, code F G x y' i = code F G x' y i
      then wx x * wy y' * wx x' * wy y else 0) := by
  classical
  have h : (∀ i, code F G x y i = code F G x' y' i) ↔
      (∀ i, code F G x y' i = code F G x' y i) := by
    constructor <;> intro e i
    · exact (xor_cross_iff _ _ _ _).mp (e i)
    · exact (xor_cross_iff _ _ _ _).mpr (e i)
  by_cases h0 : ∀ i, code F G x y i = code F G x' y' i
  · simp only [if_pos h0, if_pos (h.mp h0)]
    ac_rfl
  · have h1 : ¬ (∀ i, code F G x y' i = code F G x' y i) := fun e => h0 (h.mpr e)
    simp only [if_neg h0, if_neg h1]

theorem beyond_double_forces_one_failure (lateDist oldErr1 oldErr2 tol : Nat)
    (triangle : lateDist ≤ oldErr1 + oldErr2)
    (far : 2 * tol < lateDist) : tol < oldErr1 ∨ tol < oldErr2 := by omega

theorem two_good_jitter_bounds (error tol jx jy : Nat)
    (triangle : error ≤ 2 * tol + (jx + jy)) : error ≤ 2 * tol + jx + jy := by omega

def cword (x y : Fin 4) : Nat :=
  (if y = 1 ∨ y = 2 then 1 else 0) +
  (if x = 1 ∨ x = 2 then 2 else 0) +
  (if x.val % 2 = y.val % 2 then 0 else 4)

def sphase (x y : Fin 4) : Nat := (x.val + y.val) % 4
def bphase (x y : Fin 4) : Nat := (x.val + 4 - y.val) % 4

def corrMass (x y : Fin 4) : Nat :=
  if cword x y < 4 then (if sphase x y = 0 then 2 else 0) else 1

def allPhases : List (Fin 4) := [0,1,2,3]
def states : List (Fin 4 × Fin 4) :=
  allPhases.flatMap (fun x => allPhases.map (fun y => (x,y)))

def decoderS (c : Nat) : Nat := if c < 4 then 0 else if c = 4 ∨ c = 7 then 3 else 1

theorem correlated_old_exact :
    ∀ x y : Fin 4, corrMass x y > 0 → decoderS (cword x y) = sphase x y := by decide

theorem calibrated_marginal_left :
    ∀ x : Fin 4, (allPhases.map (fun y => corrMass x y)).sum = 4 := by decide

theorem calibrated_marginal_right :
    ∀ y : Fin 4, (allPhases.map (fun x => corrMass x y)).sum = 4 := by decide

theorem cells_balanced_in_both_regimes :
    ∀ c : Fin 8,
      ((states.filter (fun xy => cword xy.1 xy.2 = c.val)).map
        (fun xy => corrMass xy.1 xy.2)).sum = 2 ∧
      (states.filter (fun xy => cword xy.1 xy.2 = c.val)).length = 2 := by decide

theorem late_joint_histogram_unchanged :
    ∀ c : Fin 8, ∀ d : Fin 4,
      ((states.filter (fun xy => cword xy.1 xy.2 = c.val ∧ bphase xy.1 xy.2 = d.val)).map
        (fun xy => corrMass xy.1 xy.2)).sum =
      (states.filter (fun xy => cword xy.1 xy.2 = c.val ∧ bphase xy.1 xy.2 = d.val)).length :=
  by decide

def oldWrong (x y : Fin 4) : Bool := decoderS (cword x y) != sphase x y

theorem old_wrong_product_count :
    (states.filter (fun xy => oldWrong xy.1 xy.2)).length = 4 := by decide

def lateSuccessMass (c : Nat) : Nat :=
  (allPhases.map (fun d =>
    ((states.filter (fun xy => cword xy.1 xy.2 = c ∧ bphase xy.1 xy.2 = d.val)).map
      (fun xy => corrMass xy.1 xy.2)).sum)).foldl max 0

theorem late_map_cell_mass (c : Fin 8) :
    lateSuccessMass c.val = if c.val < 4 then 2 else 1 := by
  have h : ∀ d : Fin 8, lateSuccessMass d.val = if d.val < 4 then 2 else 1 := by decide
  exact h c

def allStatePairs : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  states.flatMap (fun xy => states.map (fun uv => (xy,uv)))

def crossErrMass (bothSides : Bool) : Nat :=
  (allStatePairs.map (fun ((x,y),(u,v)) =>
    if cword x y = cword u v ∧
       ((oldWrong x v) || (bothSides && oldWrong u y)) then
      corrMass x y * corrMass u v else 0)).sum

set_option maxRecDepth 4096 in
theorem cross_old_error_and_union_mass : crossErrMass false = 4 ∧ crossErrMass true = 8 :=
  by decide

end PhaseStability

#print axioms PhaseStability.xor_cross_iff
#print axioms PhaseStability.code_cross_iff
#print axioms PhaseStability.cross_phase
#print axioms PhaseStability.cross_wrapped_phase
#print axioms PhaseStability.cross_mass_same
#print axioms PhaseStability.cross_vector_mass_same
#print axioms PhaseStability.beyond_double_forces_one_failure
#print axioms PhaseStability.two_good_jitter_bounds
#print axioms PhaseStability.correlated_old_exact
#print axioms PhaseStability.calibrated_marginal_left
#print axioms PhaseStability.calibrated_marginal_right
#print axioms PhaseStability.cells_balanced_in_both_regimes
#print axioms PhaseStability.late_joint_histogram_unchanged
#print axioms PhaseStability.old_wrong_product_count
#print axioms PhaseStability.late_map_cell_mass
#print axioms PhaseStability.cross_old_error_and_union_mass

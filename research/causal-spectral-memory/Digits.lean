import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Spectral

abbrev Field (n : ℕ) := Fin n → Bool

/-- A new digit on Y resets all of the older X digits. Index zero is newest. -/
abbrev Split (n : ℕ) := {p : Field n × Field n //
  ∀ i j, i ≤ j → p.2 i = true → p.1 j = false}

variable {n : ℕ}

def peel (p : Split (n+1)) : (Bool × Split n) ⊕ Field n :=
  if p.val.2 0 then Sum.inr (fun i => p.val.2 i.succ)
  else Sum.inl (p.val.1 0, ⟨(fun i => p.val.1 i.succ, fun i => p.val.2 i.succ),
    fun i j h => p.property i.succ j.succ (Fin.succ_le_succ_iff.mpr h)⟩)

def putX (b : Bool) (p : Split n) : Split (n+1) := by
  refine ⟨(Fin.cons b p.val.1,Fin.cons false p.val.2),?_⟩
  intro i j hij hi
  cases i using Fin.cases with
  | zero => simp at hi
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_le.mpr (Fin.succ_pos i) hij).elim
    | succ j =>
      simp only [Fin.cons_succ] at hi ⊢
      exact p.property i j (Fin.succ_le_succ_iff.mp hij) hi

def putY (y : Field n) : Split (n+1) :=
  ⟨(fun _ => false, Fin.cons true y),fun _ _ _ _ => rfl⟩

def assemble : (Bool × Split n) ⊕ Field n → Split (n+1)
  | .inl (b,p) => putX b p
  | .inr y => putY y

theorem assemble_peel (p : Split (n+1)) : assemble (peel p) = p := by
  unfold peel
  split
  next hy =>
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact (p.property 0 i (Fin.zero_le _) hy).symm
    · funext i
      cases i using Fin.cases <;> simp [assemble,putY,hy]
  next hy =>
    apply Subtype.ext
    apply Prod.ext
    · funext i
      cases i using Fin.cases <;> simp [assemble,putX]
    · have h : p.val.2 0 = false := Bool.eq_false_iff.mpr hy
      funext i
      cases i using Fin.cases <;> simp [assemble,putX,h]

theorem peel_assemble (q : (Bool × Split n) ⊕ Field n) : peel (assemble q) = q := by
  rcases q with ⟨b,p⟩ | y
  · simp [assemble,peel,putX]
  · simp [assemble,peel,putY]

def splitEquiv (n : ℕ) : Split (n+1) ≃ (Bool × Split n) ⊕ Field n :=
  ⟨peel, assemble, assemble_peel, peel_assemble⟩

theorem split_step (n : ℕ) :
    Fintype.card (Split (n+1)) = 2 * Fintype.card (Split n) + 2^n := by
  rw [Fintype.card_congr (splitEquiv n)]
  simp [Fintype.card_sum,Fintype.card_prod,Field]

theorem split_exact (n : ℕ) : 2 * Fintype.card (Split n) = (n+2)*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [split_step, ih,pow_succ]
    ring

theorem signatures_exact (n : ℕ) :
    2 * Fintype.card ((Field n × Field n × Field n) × Split n) = (n+2)*2^(4*n) := by
  simp only [Fintype.card_prod, Field, Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [mul_left_comm,split_exact, mul_comm 4 n,pow_mul]
  ring

end Spectral

#print axioms Spectral.assemble_peel
#print axioms Spectral.peel_assemble
#print axioms Spectral.split_step
#print axioms Spectral.split_exact
#print axioms Spectral.signatures_exact

import Latch
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Book J} {P : Process S X O} {q : X → ℕ → J → K}
variable {a : K} {b t T : ℕ}

def modes (a : K) (u : ℕ → J → K) : ℕ → Modes J
  | 0 => fun j => latch a (u 0 j) none
  | t+1 => fun j => latch a (u (t+1) j) (modes a u t j)

def want (a : K) (u : ℕ → J → K) (t : ℕ) := panel (modes a u t)
def debt (a : K) (u : ℕ → J → K) (t : ℕ) :=
  ∑ j, |u t j-level a (modes a u t j)|

omit [DecidableEq J] in
theorem init_modes (h : RangeOK a) (ok : SoftEnd P b T q) (i : X) :
    modes a (q i) 0=fun _ => none := by
  have a0 : 0<a := by have := h.1;linarith
  funext j
  simp [modes,ok.init,latch,not_le.mpr a0]

omit [DecidableEq J] in
theorem first_debt (h : RangeOK a) (ok : SoftEnd P b T q) (i : X) :
    debt a (q i) 0=0 := by
  unfold debt
  rw [init_modes h ok]
  simp [ok.init,level]

omit [DecidableEq J] in
theorem last_modes (h : RangeOK a) (ok : SoftEnd P b T q) (i : X) :
    modes a (q i) T=fun j => some (P.goal i j) := by
  funext j
  cases T <;> rw [modes,ok.done] <;> exact latch_final h _ _

omit [DecidableEq J] in
theorem last_debt (h : RangeOK a) (ok : SoftEnd P b T q) (i : X) :
    debt a (q i) T=(1-a)*Fintype.card J := by
  have hi := h.2
  have e (c : Bool) : |signBit c-level a (some c)|=1-a := by
    cases c
    · rw [signBit,level,ite_eq_right (by decide),abs_of_nonpos (by linarith)]
      ring
    rw [signBit,level,ite_eq_left rfl,abs_of_nonneg (by linarith)]
  unfold debt
  rw [last_modes h ok,ok.done]
  simp [target,e,mul_comm]
  ring

omit [DecidableEq J] in
theorem bounded_debt (h : RangeOK a) (ok : SoftEnd P b T q) (i : X) (le : t≤T) :
    debt a (q i) t ≤ a*Fintype.card J := by
  have count : a*Fintype.card J=∑ _j : J, a := by simp [mul_comm]
  rw [count]
  apply sum_le_sum
  intro j _
  obtain ⟨lo,hi⟩ := ok.within i t le j
  cases t <;> rw [modes] <;> exact latch_near h lo hi _

theorem progress (h : RangeOK a) (ok : SoftEnd P b T q) (i : X) (lt : t<T) :
    a*(dist (want a (q i) t) (want a (q i) (t+1)) : K) + debt a (q i) (t+1)
    ≤ debt a (q i) t+b := by
  apply le_trans _ (add_le_add (le_refl _) (ok.speed i t lt))
  rw [want,want,panel_steps,Nat.cast_sum,mul_sum,debt,debt,gap,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [modes,latch_cost h]
  have e := abs_sub_le (q i (t+1) j) (q i t j) (level a (modes a (q i) t j))
  rw [abs_sub_comm (q i (t+1) j) (q i t j),add_comm |q i t j - q i (t+1) j|] at e
  exact e

omit [DecidableEq J] [IsStrictOrderedRing K] in
theorem causal_modes (a : K) (ok : SoftEnd P b T q) {i k : X} (s : same P t i k) :
    want a (q i) t=want a (q k) t := by
  apply congrArg panel
  induction t with
  | zero => simp only [modes,ok.causal 0 _ _ s]
  | succ t ih =>
    have z := ih (before s (Nat.le_succ _))
    rw [modes,modes,z,ok.causal _ _ _ s]

#print axioms init_modes
#print axioms first_debt
#print axioms last_modes
#print axioms last_debt
#print axioms bounded_debt
#print axioms progress
#print axioms causal_modes
end Reveal

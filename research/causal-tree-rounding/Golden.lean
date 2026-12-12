import Pursuit
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Book J} {P : Process S X O} {q : X → ℕ → J → K}
variable {a : K} {b T D : ℕ}

def StopsReading (P : Process S X O) (T : ℕ) (z : Policy X J) :=
  ∀ t i j, same P (min t T) i j → z i t=z j t

theorem tail_bill (h : RangeOK a) (ok : SoftEnd P b T q) (i : X)
    (shape : a*a≤1-a) (room : (1-a)*T≤a*D) :
    lag a b (q i) T ≤ b*D := by
  have g := amortized h ok i (le_refl T)
  rw [last_debt h ok] at g
  have surplus := mul_le_mul_of_nonneg_right shape (Nat.cast_nonneg (α:=K) (Fintype.card J))
  have paid := mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α:=K) b)
  have lower : 0<a := by have := h.1;linarith
  apply (Nat.cast_le (α:=K)).mp
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ lower
  linarith

/-- Same process, same b. Read on the original clock through T only;
after T the agent uses a path fixed by the already received prefix. -/
theorem causal_rounding (h : RangeOK a) (shape : a*a≤1-a) (room : (1-a)*T≤a*D)
    (ok : SoftEnd P b T q) :
    ∃ z, EndB P b (T+D) z ∧ StopsReading P T z := by
  let A := fun i => pursuit a b (q i)
  let B := fun i => want a (q i) T
  let f := fun i => route (A i T) (B i) (b*D)
  have walk (i : X) : Walk (A i T) (B i) (b*D) (f i) :=
    follows (tail_bill h ok i shape room)
  let z := fun i t => if t≤T then A i t else f i (b*(t-T))
  have early (i : X) {t : ℕ} (e : t≤T) : z i t=A i t := by simp [z,e]
  have late (i : X) {t : ℕ} (e : T≤t) : z i t=f i (b*(t-T)) := by
    by_cases equal : t=T
    · subst t
      simp [z,(walk i).start]
    simp [z,show ¬t≤T by omega]
  have stop : StopsReading P T z := by
    intro t i j same
    by_cases e : t≤T
    · rw [min_eq_left e] at same
      rw [early i e,early j e]
      exact pursuit_causal _ ok same
    have l : T≤t := by omega
    rw [min_eq_right l] at same
    rw [late i l,late j l]
    simp only [f,A,B,pursuit_causal a ok same,causal_modes a ok same]
  refine ⟨z,?_,stop⟩
  constructor
  · exact fun t i j s => stop t i j (before s (min_le_left _ _))
  · intro i
    rw [early i (Nat.zero_le _)]
    rfl
  · intro i t lim
    by_cases e : t<T
    · rw [early i e.le,early i e]
      exact (advance_bounds b (A i t) (want a (q i) (t+1))).1
    rw [late i (show T≤t by omega),late i (show T≤t+1 by omega),
      show t+1-T=t-T+1 by omega]
    exact wide_step (walk i).step (Nat.mul_le_mul_left _ (by omega))
  · intro i
    rw [late i (show T≤T+D by omega),Nat.add_sub_cancel_left,(walk i).finish]
    exact (congrArg panel (last_modes h ok i)).trans (panel_goal _)

theorem five_eighths (time : 5*T≤8*D) (ok : SoftEnd P b T q) :
    ∃ z, EndB P b (T+D) z ∧ StopsReading P T z := by
  have cap : (5:K)*T≤8*D := by exact_mod_cast time
  apply causal_rounding (a:=(8:K)/13) _ _ _ ok
  · constructor <;> norm_num
  · norm_num
  · linarith

#print axioms tail_bill
#print axioms causal_rounding
#print axioms five_eighths
end Reveal

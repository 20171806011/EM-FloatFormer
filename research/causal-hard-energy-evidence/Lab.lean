import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! Hard resource budgets and a compiler for two clocks.
    Fiscal ticks are 5/6 of a normalized energy unit. -/

noncomputable section
namespace Hard

def legal (h t e n b : ℕ) : Prop :=
  n ≤ h ∧ b ≤ n ∧ 2*n+b ≤ t ∧ 3*n+b ≤ e

def count (h t e : ℕ) := min h (min (t/2) (e/3))
def longs (t e n : ℕ) := min n (min (t-2*n) (e-3*n))

theorem clock_units :
    (1/(2:ℝ)+2 = (5/6)*3) ∧ (1/(3:ℝ)+3 = (5/6)*4) := by norm_num

theorem can_legal (h t e : ℕ) :
    legal h t e (count h t e) (longs t e (count h t e)) := by
  unfold legal longs count
  omega

theorem can_max {h t e n b : ℕ} (w : legal h t e n b) :
    n ≤ count h t e ∧ b ≤ longs t e n := by
  unfold legal at w
  unfold count longs
  omega

theorem one_more {h t e n b : ℕ} (w : legal h t e n b) (k : n < count h t e) :
    legal h t e (n+1) (b-3) := by
  unfold legal at w ⊢
  unfold count at k
  omega

/-- X can be the space of pairs of unnormalized prior masses.
    The two updates act on continuation risk functions. R n b means
    terminal risk after n reads, b of them long (used only if b ≤ n). -/
structure Lab (X : Type) where
  S : (X → ℝ) → X → ℝ
  L : (X → ℝ) → X → ℝ
  R : ℕ → ℕ → X → ℝ
  sMono : ∀ {f g}, (∀ x, f x ≤ g x) → ∀ x, S f x ≤ S g x
  lMono : ∀ {f g}, (∀ x, f x ≤ g x) → ∀ x, L f x ≤ L g x
  rS : ∀ n b, b ≤ n → S (R n b) = R (n+1) b
  rL : ∀ n b, b ≤ n → L (R n b) = R (n+1) (b+1)
  nested : ∀ x, R 1 1 x ≤ R 1 0 x

variable {X : Type} (p : Lab X)

def blocks := ∀ j : ℕ, j ≤ 3 → ∀ x, p.R (j+1) 0 x ≤ p.R j j x
def canonical (h t e : ℕ) := p.R (count h t e) (longs t e (count h t e))

/-- Prefix a common word with i reads of which d are long. -/
theorem attach {n b m a : ℕ} (hb : b ≤ n) (ha : a ≤ m)
    (z : ∀ x, p.R n b x ≤ p.R m a x) (i d : ℕ) (hd : d ≤ i) :
    ∀ x, p.R (n+i) (b+d) x ≤ p.R (m+i) (a+d) x := by
  induction i generalizing d with
  | zero =>
    obtain rfl : d = 0 := by omega
    exact z
  | succ i ih =>
    cases d with
    | zero =>
      have z' := p.sMono (ih 0 (by omega))
      rw [p.rS _ _ (by omega),p.rS _ _ (by omega)] at z'
      exact z'
    | succ d =>
      have z' := p.lMono (ih d (by omega))
      rw [p.rL _ _ (by omega),p.rL _ _ (by omega)] at z'
      exact z'

theorem upgrade {n b d : ℕ} (bd : b ≤ d) (dn : d ≤ n) :
    ∀ x, p.R n d x ≤ p.R n b x := by
  induction d, bd using Nat.le_induction with
  | base => exact fun x => le_rfl
  | succ d bd ih =>
    have z := attach p (by decide : 1 ≤ 1) (by decide : 0 ≤ 1) p.nested
      (n-1) d (by omega)
    rw [show 1+(n-1) = n by omega,show 1+d = d+1 by omega,zero_add] at z
    exact fun x => (z x).trans (ih (by omega) x)

theorem trade (ok : blocks p) {n b : ℕ} (bn : b ≤ n) :
    ∀ x, p.R (n+1) (b-3) x ≤ p.R n b x := by
  let j := min b 3
  have z := attach p (Nat.zero_le (j+1)) (le_refl j) (ok j (by unfold j; omega))
    (n-j) (b-3) (by unfold j; omega)
  rw [show j+1+(n-j) = n+1 by unfold j; omega,show j+(n-j) = n by unfold j; omega,
      show j+(b-3) = b by unfold j; omega,zero_add] at z
  exact z

theorem common_word (ok : blocks p) {h t e n b : ℕ}
    (w : legal h t e n b) : ∀ x, canonical p h t e x ≤ p.R n b x := by
  obtain ⟨i,j⟩ := can_max w
  by_cases z : n = count h t e
  · subst n
    exact upgrade p j (can_legal h t e).2.1
  have k := common_word ok (one_more w (by omega))
  exact fun x => (k x).trans (trade p ok w.2.1 x)
termination_by count h t e - n
decreasing_by omega

end Hard
#print axioms Hard.clock_units
#print axioms Hard.can_legal
#print axioms Hard.can_max
#print axioms Hard.one_more
#print axioms Hard.attach
#print axioms Hard.upgrade
#print axioms Hard.trade
#print axioms Hard.common_word

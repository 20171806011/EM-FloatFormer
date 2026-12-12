import Mathlib.Data.Fintype.Prod
import CoinWindows
import CoinThree

noncomputable section
namespace Needle

variable {T g A : ℕ}

open Classical in
def modReport (T A g i : ℕ) : ℝ :=
  if ∃ k ≤ T, Near false T A k ∧ k % g = i then 1/4 else 3/4

def modMachine (T A : ℕ) {g : ℕ} (v : 0 < g) : Device (Tag × Fin g) where
  start := (short.start,⟨0,v⟩)
  write t s b := (short.write t s.1 b,⟨(s.2.val+bit b)%g,Nat.mod_lt _ v⟩)
  read t s := if t = T then modReport T A g s.2.val else short.read t s.1
  valid t s := by
    split
    · unfold modReport
      split <;> norm_num
    exact short.valid _ _

theorem mod_state (T A : ℕ) (v : 0 < g) (x : Word) :
    (state (modMachine T A v) x).1 = state short x ∧
    (state (modMachine T A v) x).2.val = heads x % g := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨rfl,(Nat.zero_mod _).symm⟩
  | append_singleton x b ih =>
    rw [one_write,one_write,heads_append]
    change short.write _ _ _ = _ ∧ ((state (modMachine T A v) x).2.val + bit b)%g = _
    rw [ih.1,ih.2,Nat.mod_add_mod,heads,heads,Nat.add_zero]
    exact ⟨rfl,rfl⟩

theorem mod_final (A : ℕ) (v : 0 < g) (x : Word) (l : x.length = T) :
    out (modMachine T A v) x = modReport T A g (heads x % g) := by
  change (if x.length = T then modReport _ _ _ (state (modMachine T A v) x).2.val
    else short.read _ _) = _
  rw [ite_eq_left l,(mod_state _ _ _ _).2]

theorem mod_early (A : ℕ) (v : 0 < g) {t : ℕ} (h : t < T) :
    risk (modMachine T A v) mix truth t = risk short mix truth t := by
  apply nodes_congr
  intro y l
  simp at l
  have e : out (modMachine T A v) y = out short y := by
    change (if y.length = T then modReport _ _ _ _
      else short.read y.length (state (modMachine T A v) y).1) = _
    rw [ite_eq_right (by omega : y.length ≠ T),(mod_state _ _ _ _).1]
    rfl
  rw [loss,loss,e]

theorem mod_bound (v : 0 < g)
    (u : ∀ i j, Near false T A i → Near true T A j → i % g ≠ j % g) :
    4*(A:ℝ)^2 * risk (modMachine T A v) mix truth T ≤ 6*T := by
  apply windows
  intro x l
  have t := mod_final A v x l
  unfold modReport at t
  split at t
  next e =>
    obtain ⟨i,_,a,f⟩ := e
    exact Or.inl ⟨t,fun k => u _ _ a k f⟩
  next e =>
    exact Or.inr ⟨t,fun k => e ⟨heads x,(heads_le x).trans l.le,k,rfl⟩⟩

end Needle

#print axioms Needle.mod_state
#print axioms Needle.mod_final
#print axioms Needle.mod_early
#print axioms Needle.mod_bound

import GridRisk
import LateQueries

/-!
End-to-end equivalences for a shared encoder, a legal read selected once
per (message, late query), and a decoder seeing that single scalar return.
Risk uses units 1/(2N³), hence the threshold below is (h/N)^2. -/
namespace M5.Threshold
open M5Grid
variable {H Q M A : Type} [DecidableEq H] [Inhabited H]

/-- Strict separation between the pair lower bound and two quadratic budgets. -/
private theorem margin {h N : Nat} (pos : 0<h) (small : 2*h<N) :
    (N+N)*(h*h) + (N+N)*(h*h) < (N*N)*(2*h) := by
  have hN : 0<N := by omega
  have bound := Nat.mul_lt_mul_of_pos_left small (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hN) pos)
  calc
    (N+N)*(h*h) + (N+N)*(h*h) = (2*N*h)*(2*h) := by
      simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    _ < (2*N*h)*N := bound
    _ = (N*N)*(2*h) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Exact classification of all decoder policies for a fixed encoder and
query/action schedule. A bad pair beats the stated finite-radius risk budget
even when the decoder is designed specifically for this radius. -/
theorem risk_iff_gap (j : Q → H → Nat) (m : H → M) {N h : Nat}
    (pos : 0<h) (small : 2*h<N) :
    (∃ d : Q → M → Nat → H × Nat, ∀ q x,
        risk (j q) m N h (d q) x ≤ (N+N)*(h*h)) ↔
      ∀ q, Gap (j q) m 2 := by
  constructor
  · rintro ⟨d, hd⟩ q
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,z,_,pair⟩ := failed_gap_lower (j q) m N h (by omega) (d q) bad
    have both := Nat.add_le_add (hd q x) (hd q z)
    exact Nat.not_le_of_lt (margin pos small) (Nat.le_trans pair both)
  · intro good
    exact ⟨fun q => decoder (j q) m N h h, fun q x =>
      robust_upper (j q) m N h (by omega) (good q) x⟩

/-- Full protocol: every branch of a given message has the same action
for any given q. A distinct action menu can be supplied for each query. -/
theorem menu_threshold (j : Q → A → H → Nat) (legal : Q → A → Prop)
    (k N h : Nat) (pos : 0<h) (small : 2*h<N) :
    (∃ (m : H → Fin k) (act : Fin k → Q → A), (∀ t q, legal q (act t q)) ∧
      ∃ d : Q → Fin k → Nat → H × Nat, ∀ q x,
        risk (fun z => j q (act (m z) q) z) m N h (d q) x ≤ (N+N)*(h*h)) ↔
    (∃ (m : H → Fin k) (act : Fin k → Q → A), (∀ t q, legal q (act t q)) ∧
      ∀ q, Gap (fun z => j q (act (m z) q) z) m 2) := by
  constructor
  · rintro ⟨m,act,ok,d⟩
    exact ⟨m,act,ok,(risk_iff_gap _ m pos small).mp d⟩
  · rintro ⟨m,act,ok,g⟩
    exact ⟨m,act,ok,(risk_iff_gap _ m pos small).mpr g⟩

/-- An actual squared-risk claim for every size of the extremal path family,
with the query revealed only after the memory is written. -/
theorem path_risk_threshold (q k N h : Nat) (queries : 0<q) (pos : 0<h) (small : 2*h<N) :
    (∃ (m : Fin (2*q) → Fin k) (d : Fin q → Fin k → Nat → Fin (2*q) × Nat),
      ∀ a x, risk (M5.LateQueries.pathOffsets a) m N h (d a) x ≤ (N+N)*(h*h)) ↔ 2*q ≤ k := by
  letI : Inhabited (Fin (2*q)) := ⟨⟨0,by omega⟩⟩
  rw [← M5.LateQueries.path_shared_iff]
  constructor
  · rintro ⟨m,d,hd⟩
    exact ⟨m,(risk_iff_gap _ m pos small).mp ⟨d,hd⟩⟩
  · rintro ⟨m,g⟩
    exact ⟨m,(risk_iff_gap _ m pos small).mpr g⟩

#print axioms margin
#print axioms risk_iff_gap
#print axioms menu_threshold
#print axioms path_risk_threshold
end M5.Threshold

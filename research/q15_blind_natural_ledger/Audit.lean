import Score
import Mathlib.Data.Nat.Choose.Basic

namespace Q15BlindLedger

/-- Exact subset-count numerator, with the support conditions checked
separately: the chosen size equals draws and neither count may exceed its
available class. -/
def hyperCount (m u draws x : ℕ) : ℕ :=
  if x≤draws then Nat.choose u x * Nat.choose (m-u) (draws-x) else 0

def pooledCount (m1 m0 u1 u0 draws x : ℕ) : ℕ :=
  hyperCount (m1+m0) (u1+u0) draws x

theorem pooled_equivalence_for_every_quota (m1 m0 u1 u0 v1 v0 n x : ℕ)
    (h : u1+u0=v1+v0) :
    pooledCount m1 m0 u1 u0 n x=pooledCount m1 m0 v1 v0 n x := by
  unfold pooledCount
  rw [h]

theorem same_all_pooled_audit_distributions (n x : ℕ) :
    pooledCount alertPanel.neither quietPanel.neither 5 16 n x =
    pooledCount alertPanel.neither quietPanel.neither 12 9 n x :=
  pooled_equivalence_for_every_quota _ _ _ _ _ _ _ _ rfl

theorem one_linked_stratum_plus_total (u1 u0 v1 v0 : ℕ) (h : u1=v1)
    (s : u1+u0=v1+v0) : u0=v0 := by omega

theorem exact_census_projection (l1 h1 l0 h0 T u1 : ℕ) :
    (∃ u0, l1≤u1 ∧ u1≤h1 ∧ l0≤u0 ∧ u0≤h0 ∧ u1+u0=T) ↔
      max l1 (T-h0)≤u1 ∧ u1≤min h1 (T-l0) ∧ l0≤T := by
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨u0,_,_,_,_,_⟩; omega
  · intro h
    exact ⟨T-u1,by omega⟩

noncomputable def passAll (m u n : ℕ) : ℝ := (Nat.choose u n : ℝ)/(Nat.choose m n : ℝ)

theorem two_reads_conditional_floor : passAll 12 5 2=5/33 := by norm_num [passAll,Nat.choose]
theorem three_reads_conditional_level : passAll 12 5 3=1/22 := by norm_num [passAll,Nat.choose]

theorem fixture_exact_five_percent_gap :
    (1/20:ℝ)<passAll 12 5 2 ∧ passAll 12 5 3≤1/20 ∧ passAll 12 12 3=1 := by
  rw [two_reads_conditional_floor,three_reads_conditional_level]
  norm_num [passAll,Nat.choose]

theorem pooled_membership_changes_without_prevalence (n x : ℕ) :
    pooledCount 12 70 5 16 n x=pooledCount 12 70 12 9 n x ∧
      hyperCount 12 5 1 1≠hyperCount 12 12 1 1 := by
  exact ⟨pooled_equivalence_for_every_quota _ _ _ _ _ _ _ _ rfl,by decide⟩

#print axioms pooled_equivalence_for_every_quota
#print axioms same_all_pooled_audit_distributions
#print axioms one_linked_stratum_plus_total
#print axioms exact_census_projection
#print axioms two_reads_conditional_floor
#print axioms three_reads_conditional_level
#print axioms fixture_exact_five_percent_gap
#print axioms pooled_membership_changes_without_prevalence
end Q15BlindLedger

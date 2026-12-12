import CarryJointCuts

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n : ℕ} [NeZero n] {M : Type} [Fintype M] (A : WindowList)

theorem list_full (n : ℕ) [NeZero n] :
    ReportBudget (geometricRow n) fare 0 A.accepts (target A) (Fin n) := by
  rw [report_equivalent geometric_pos fare_strict]
  refine ⟨pureLaw,pureLaw,?_,?_⟩
  · intro i m j a b
    have u := (pure_pos i m).mp a
    have v := (pure_pos m j).mp b
    rw [u,v,add_zero]
  intro C w _
  have k : outputLaw (geometricRow n) pureLaw pureLaw = geometricRow n := by
    rw [outputLaw,← mix_assoc,mix_pure,mix_pure]
  rw [k,same_prefix]
  obtain ⟨l,h,t⟩ := tilt_spec A C w
  have v : tv C = 1/3 := by rw [t,shift_tv]
  rw [v,target]
  exact le_add_of_nonneg_right (A.funded C w)

/-- Exact common width. The earliest affordable block and the
last affordable singleton can come from different hidden offers. -/
theorem joint_width :
    ReportBudget (geometricRow n) fare 0 A.accepts (target A) M ↔
      listWidth A n ≤ Fintype.card M := by
  have u := list_range A n
  have v (m : ℕ) (a : 0 < m) (b : m < n) :
      ReportBudget (geometricRow n) fare 0 A.accepts (target A) (Fin m) ↔
        listWidth A n ≤ m := by
    have e : n = n-m+m := by omega
    have j : 0 < n-m := by omega
    refine (Iff.intro (list_lower A e a j) (list_upper A e a j)).trans ?_
    unfold listWidth
    omega
  rcases lt_or_ge (Fintype.card M) n with b|b
  · have w : Fintype.card M = Fintype.card (Fin (Fintype.card M)) :=
      (Fintype.card_fin _).symm
    constructor
    · intro k
      have a : 0 < Fintype.card M := by
        obtain ⟨F,_⟩ := k
        obtain ⟨m,_⟩ := positive_member (F (topI (uniform n)))
        exact Fintype.card_pos_iff.mpr ⟨m⟩
      exact (v _ a b).mp (widen_reports geometric_pos fare_strict w.le k)
    intro k
    exact widen_reports geometric_pos fare_strict w.ge ((v _ (by omega) b).mpr k)
  exact ⟨fun _ => u.2.trans b, fun _ =>
    widen_reports geometric_pos fare_strict ((Fintype.card_fin n).le.trans b) (list_full A n)⟩

theorem single_width {C : Pair Bool} (k : A.accepts C) :
    ReportBudget (geometricRow n) fare 0 (fun D => D = C) (target A) M ↔
      offerWidth A n C ≤ Fintype.card M := by
  obtain ⟨l,h,t⟩ := tilt_spec A C k
  have u : (fun D => D = C) (shifted (tilt C) l h) := t.symm
  have w : ∀ D, D = C → InWindow (tilt C) D := by
    rintro D rfl
    exact ⟨_,l,h,le_rfl,t⟩
  apply Iff.trans _ (inverse_curve l h (A.funded C k) u w)
  rw [report_equivalent geometric_pos fare_strict,report_equivalent geometric_pos fare_strict]
  simp [Feasible,target]

end Carry

#print axioms Carry.list_full
#print axioms Carry.joint_width
#print axioms Carry.single_width

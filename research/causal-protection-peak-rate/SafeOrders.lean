import Allowances
namespace Reveal
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {P : Process S X O} {U V : Supply} {t T : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def HardSafe (U V : Supply) (T : ℕ) (O : Type) :=
  ∀ (I Y : Type) [Fintype I] [DecidableEq I] (C : Book I) (R : Process C Y O),
    C.Nonempty → Hard R U T → Limited R V T 0

def SoftSafe (K : Type) [Field K] [LinearOrder K] (U V : Supply) (T : ℕ) (O : Type) :=
  ∀ (I Y : Type) [Fintype I] [DecidableEq I] (C : Book I) (R : Process C Y O),
    C.Nonempty → ∀ q : Y → ℕ → I → K, SoftOn R U T q → Limited R V T 0

def Window (need : ℕ → ℕ → ℕ) (U V : Supply) (T : ℕ) :=
  ∀ t, t≤T → V t+need (U t) (U T-U t)≤V T

theorem hard_width (ok : Hard P U T) (x : X) (le : t≤T) :
    width (cell P x t)≤physicalNeed (U t) (U T-U t) := by
  obtain ⟨q,g⟩ := ok
  rw [←pending_size]
  exact hard_allowance (extract_cut (project_hard (K:=ℚ) g) x le) (physical_three _)

theorem soft_width {q : X → ℕ → J → K} (ok : SoftOn P U T q) (x : X) (le : t≤T) :
    width (cell P x t)≤fractionNeed (U t) (U T-U t) := by
  rw [←pending_size]
  exact soft_allowance (extract_cut ok x le)

theorem soft_implies_hard (h : SoftSafe K U V T O) : HardSafe U V T O := by
  rintro I Y fi de C R live ⟨q,g⟩
  exact h I Y C R live _ (project_hard g)

theorem hard_windows (h : Window physicalNeed U V T) : HardSafe U V T O := by
  intro I Y fi de C R live ok
  obtain ⟨w,m⟩ := live
  obtain ⟨x,_⟩ := R.full _ m
  apply schedule_achieved
  constructor
  · obtain ⟨q,g⟩ := ok
    have count := soft_size (project_hard (K:=ℚ) g) x
    have z := h 0 (by omega)
    simp [U.zero,V.zero,physicalNeed] at z
    exact count.trans z
  intro y i a
  have z := h i a
  have d := hard_width ok y a
  omega

theorem soft_windows (h : Window fractionNeed U V T) : SoftSafe K U V T O := by
  intro I Y fi de C R live q ok
  obtain ⟨w,m⟩ := live
  obtain ⟨x,_⟩ := R.full _ m
  apply schedule_achieved
  constructor
  · have z := h 0 (by omega)
    simp [U.zero,V.zero,fractionNeed] at z
    exact (soft_size ok x).trans z
  intro y i a
  have z := h i a
  have d := soft_width ok y a
  omega

#print axioms hard_width
#print axioms soft_width
#print axioms soft_implies_hard
#print axioms hard_windows
#print axioms soft_windows
end Reveal

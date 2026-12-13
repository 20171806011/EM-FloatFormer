import PeakArithmetic
namespace Reveal
variable {J X O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {S : Book J} {P : Process S X O} {s k r t T c m : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K}

def AtCut (P : Process S X O) (T r c : ℕ) :=
  ∀ x s, s+r=T → width (cell P x s)≤c*r

def HardCut (O : Type) (T r c : ℕ) :=
  ∀ (I Y : Type) [Fintype I] [DecidableEq I] (C : Book I) (R : Process C Y O),
    Hard R (flatSupply 1) T → AtCut R T r c

def SoftCut (K : Type) [Field K] [LinearOrder K] (O : Type) (T r c : ℕ) :=
  ∀ (I Y : Type) [Fintype I] [DecidableEq I] (C : Book I) (R : Process C Y O),
    ∀ z : Y → ℕ → I → K, SoftOn R (flatSupply 1) T z → AtCut R T r c

omit [Fintype O] in
theorem every_cut (ok : S.Nonempty → Limited P (flatSupply c) T 0) (r : ℕ) :
    AtCut P T r c := by
  intro x s h
  have live : S.Nonempty := ⟨_,P.inside x⟩
  have z := (schedule_floor live (ok live)).2 x s (by omega)
  change width (cell P x s)+c*s≤c*T at z
  rw [←h,Nat.mul_add] at z
  omega

theorem cover_by_one (wide : 2≤Fintype.card O)
    (ok : SoftOn P (flatSupply 1) T q) (large : 8≤m) (start : Fintype.card O^m≤T)
    (pay : T-2≤c*(m+2)) (atPeak : AtCut P T (m+1) c) (live : S.Nonempty) :
    Limited P (flatSupply c) T 0 := by
  obtain ⟨w,h⟩ := live
  obtain ⟨x,_⟩ := P.full _ h
  have mass := (square_margin wide large).trans start
  apply schedule_achieved
  constructor
  · have n := soft_size ok x
    simp only [flatSupply,one_mul] at n
    exact n.trans (Nat.le_mul_of_pos_left _ (show 0<c by have := twice large mass pay;omega))
  intro y i le
  let a := T-i
  have total : i+a=T := by unfold a;omega
  have bound : width (cell P y i)≤c*a := by
    rcases le_or_gt a m with short|later
    · exact small_peak wide large start pay short (tightened_width wide ok total y)
    by_cases mid : a=m+1
    · rw [mid] at total ⊢
      exact atPeak _ _ total
    have g := soft_width ok y le
    simp only [flatSupply,one_mul] at g
    have bill := large_peak large mass pay (r:=a) (by omega) (by omega)
    rw [show T-a=i by omega] at bill
    exact g.trans bill
  change width (cell P y i)+c*i≤c*T
  rw [←total,Nat.mul_add]
  omega

theorem peak_hard_exact (wide : 2≤Fintype.card O) (large : 8≤m)
    (band : Band (Fintype.card O) T m) :
    PhysicalAt O T c ↔ T-2≤c*(m+2) ∧ HardCut O T (m+1) c := by
  constructor
  · intro ok
    have b := band_slots wide (show 2≤m by omega)
    refine ⟨rate_lower wide ok (by omega) (b.trans band.1) ?_,?_⟩
    · rw [show m+2-1=m+1 by omega]
      exact (Nat.sub_le _ _).trans band.2.le
    intro I Y fi de C R hard
    exact every_cut (fun live => ok I Y C R live hard) _
  rintro ⟨pay,mid⟩ I Y fi de C R live hard
  obtain ⟨z,g⟩ := hard
  exact cover_by_one wide (project_hard (K:=ℚ) g) large band.1 pay
    (mid I Y C R ⟨z,g⟩) live

theorem peak_soft_exact (wide : 2≤Fintype.card O) (large : 8≤m)
    (band : Band (Fintype.card O) T m) :
    FractionAt K O T c ↔ T-2≤c*(m+2) ∧ SoftCut K O T (m+1) c := by
  constructor
  · intro ok
    refine ⟨((peak_hard_exact wide large band).mp (soft_implies_hard ok)).1,?_⟩
    intro I Y fi de C R z g
    exact every_cut (fun live => ok I Y C R live z g) _
  rintro ⟨pay,mid⟩ I Y fi de C R live z g
  exact cover_by_one wide g large band.1 pay (mid I Y C R z g) live

#print axioms every_cut
#print axioms cover_by_one
#print axioms peak_hard_exact
#print axioms peak_soft_exact
end Reveal

import CarryWindowList

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n m r : ℕ} [NeZero n] (A : WindowList)

theorem list_lower (e : n = r+m) (a : 0 < m) (_b : 0 < r)
    (k : ReportBudget (geometricRow n) fare 0 A.accepts (target A) (Fin m)) :
    2*r ≤ early A n + late A n := by
  rw [report_equivalent geometric_pos fare_strict] at k
  obtain ⟨F,G,y,g⟩ := k
  let p := outputLaw (geometricRow n) F G
  obtain ⟨h,u⟩ := names_needed (q := geometricRow n) (p := p) fare_mono y (fun _ => le_rfl)
  have w (C : Pair Bool) (z : A.accepts C) (i : Fin n) :
      (1/3+tilt C)*cdf (geometricRow n) i-(2/3+tilt C)*cdf p i ≤ A.fee C := by
    obtain ⟨l,q,t⟩ := tilt_spec A C z
    apply shift_forces l q _ i
    rw [premium,shift_tv,← t]
    exact sub_le_iff_le_add'.mpr (g _ z (t.symm ▸ shift_shared l q))
  have v := list_ends A n
  by_cases k₀ : r ≤ early A n
  · omega
  obtain ⟨C,c,D⟩ := early_witness A n
  obtain ⟨E,f,H⟩ := late_witness A n
  obtain ⟨l,_,_⟩ := tilt_spec A C c
  obtain ⟨q,_,_⟩ := tilt_spec A E f
  let s := r - early A n
  have z : 0 < s := by unfold s;omega
  have j : s ≤ r := Nat.sub_le _ _
  have first : A.fee C < frontPrice n (tilt C) (r-s+1) := by
    by_contra! t
    have g' : r-s+1 ≤ firstEnd A n C :=
      (last_iff (front_mono n l) (by omega) (by omega)).mp t
    unfold s at g'
    omega
  obtain ⟨q₁,q₂⟩ := mixed_slots e a z j l u (w C c) first q (w E f)
  have monot : Monotone (fun i => omitPrice n (tilt E) (i-1)) :=
    fun i j k => omit_mono n q (Nat.sub_le_sub_right k _)
  have x : r+s ≤ lastEnd A n E := (last_iff monot (by omega) (by omega)).mp q₂
  unfold s at x
  omega

theorem common_split (e : n = r+m) (a : 0 < m) (b : 0 < r)
    (k : 2*r ≤ early A n + late A n) :
    ∃ s, s < min r m ∧ ∀ C, A.accepts C → splitPrice n r s (tilt C) ≤ A.fee C := by
  have v := list_ends A n
  let s := r - early A n
  have f : s < min r m := by unfold s;omega
  refine ⟨s,f,?_⟩
  intro C z
  obtain ⟨l,_,_⟩ := tilt_spec A C z
  obtain ⟨c,u⟩ := both_cuts A n C z
  have y : Monotone (fun i => omitPrice n (tilt C) (i-1)) :=
    fun i j h => omit_mono n l (Nat.sub_le_sub_right h _)
  have h : r-s ≤ firstEnd A n C := by unfold s;omega
  have j : r+s ≤ lastEnd A n C := by unfold s;omega
  exact max_le ((last_iff (front_mono n l) (by omega) (by omega)).mpr h)
    ((last_iff y (by omega) (by omega)).mpr j)

theorem list_upper (e : n = r+m) (a : 0 < m) (b : 0 < r)
    (k : 2*r ≤ early A n + late A n) :
    ReportBudget (geometricRow n) fare 0 A.accepts (target A) (Fin m) := by
  rw [report_equivalent geometric_pos fare_strict]
  obtain ⟨s,z,t⟩ := common_split A e a b k
  obtain ⟨F,G,y,g⟩ := delay_attain e z
  refine ⟨F,G,y,fun C w _ => ?_⟩
  obtain ⟨l,q,u⟩ := tilt_spec A C w
  have h := (g _ l q).trans (t C w)
  rw [premium,shift_tv,← u] at h
  exact sub_le_iff_le_add'.mp h

end Carry

#print axioms Carry.list_lower
#print axioms Carry.common_split
#print axioms Carry.list_upper

import CarryUnionTest

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D] {ρ : ℝ}

def zeroTrial := trialPair (t := 0) ⟨le_rfl,by norm_num⟩
theorem zero_supported : Shared zeroTrial := trial_shared _

theorem left_diagnosis :
    deficit highOnly (1/2) = 1/4 ∧ deficit (flipPair highOnly) (1/2) = 0 := by
  norm_num [highOnly,deficit,flipPair,tail,Fintype.sum_bool,toss,pp]

theorem middle_diagnosis :
    deficit loneRef (1/2) = 1/5 ∧ deficit (flipPair loneRef) (1/2) = 1/5 := by
  norm_num [loneRef,mirror,deficit,flipPair,tail,Fintype.sum_bool,pp]

theorem right_diagnosis :
    deficit zeroTrial (1/2) = 0 ∧ deficit (flipPair zeroTrial) (1/2) = 1/8 := by
  have w : TinyShift 0 := ⟨le_rfl,by norm_num⟩
  exact ⟨trial_X w,(trial_Y w).trans (add_zero _)⟩

theorem three_caps {C : Pair J} (u : Shared C) :
    advantage highOnly C + advantage loneRef C ≤ 9/20 ∧
    advantage highOnly C + advantage zeroTrial C ≤ 1/4 ∧
    advantage loneRef C + advantage zeroTrial C ≤ 7/20 := by
  have t : Shared loneRef := mirror_shared _
  have rules := And.intro left_diagnosis (And.intro middle_diagnosis right_diagnosis)
  obtain ⟨⟨l,r⟩,⟨a,b⟩,c,d⟩ := rules
  refine ⟨union_ceiling offer_shared t u ?_ ?_ ?_ ?_,
    union_ceiling offer_shared zero_supported u ?_ ?_ ?_ ?_,
    union_ceiling t zero_supported u ?_ ?_ ?_ ?_⟩
  all_goals norm_num [l,r,a,b,c,d]

/-- A finite family certifying every tolerance for every input pair.
Its members may have different finite alphabets. -/
def UniversalProbes (a : Atomic (1/2) ρ) {Z : D → Type} [∀ i, Fintype (Z i)]
    (H : ∀ i, Pair (Z i)) :=
  (∀ i, FloorProbe ρ (H i)) ∧ ∀ (L : Type) [Fintype L] (A : Pair L),
    Shared A → ∀ d : ℝ, 0 ≤ d → (∀ i, advantage A (H i) ≤ d) → ProbeBound a A d

variable {Z : D → Type} [∀ i, Fintype (Z i)] {H : ∀ i, Pair (Z i)} {a : Atomic (1/2) ρ}

theorem must_score (p : UniversalProbes a H) {A : Pair I} (s : Shared A)
    {d : ℝ} (v : 0 < d) (k : ∀ b : ℝ, ProbeBound a A b → d ≤ b) :
    ∃ i, d ≤ advantage A (H i) := by
  by_contra! h
  obtain ⟨t,_,w,u,g⟩ := common_step v (fun i => d-advantage A (H i))
    (fun i => sub_pos.mpr (h i))
  have e := k (d-t) (p.2 I A s _ (sub_nonneg.mpr u.le)
    (fun i => by linarith only [g i]))
  linarith only [w,e]

theorem diagnosis_bounds (p : UniversalProbes a H) :
    (∃ i, 1/4 ≤ advantage highOnly (H i)) ∧
    (∃ i, 4/15 ≤ advantage loneRef (H i)) ∧
    (∃ i, (1-ρ)/8 ≤ advantage zeroTrial (H i)) := by
  have z : Shared loneRef := mirror_shared _
  refine ⟨must_score p offer_shared (by norm_num) ?_,must_score p z (by norm_num) ?_,
    must_score p zero_supported (div_pos (atom_bounds a).2.2.1 (by norm_num)) ?_⟩
  · exact fun _ b => left_diagnosis.1.symm.trans_le ((finite_floor a _ offer_shared).mp b).1
  · intro b h
    have t := ((finite_floor a _ z).mp h).2.1
    rw [middle_diagnosis.1,middle_diagnosis.2] at t
    linarith only [t]
  intro b h
  have t := ((finite_floor a _ zero_supported).mp h).2.2
  have u : 0 ≤ testGap zeroTrial (mirror a.pos) (farPrice (1/2) ρ) := by
    rw [gap_far _ _ a.small.le (atom_bounds a).2.2.2.2]
    exact profile_nonneg _ _
  rw [right_diagnosis.2] at t
  linarith only [t,mul_nonneg a.floor.le u]

end Carry

#print axioms Carry.zero_supported
#print axioms Carry.left_diagnosis
#print axioms Carry.middle_diagnosis
#print axioms Carry.right_diagnosis
#print axioms Carry.three_caps
#print axioms Carry.must_score
#print axioms Carry.diagnosis_bounds

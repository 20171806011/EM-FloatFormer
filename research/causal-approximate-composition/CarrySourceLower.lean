import CarryUnseen

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {t d : ℝ} (w : TinyShift t) {M : Type} [Fintype M]

def trialGoal (w : TinyShift t) (d : ℝ) (p : Law (Fin 3)) :=
  ContextBound (fun _ : Unit => (⟨p,trialSource w⟩ : Pair _)) halfMirror d

theorem trial_bound : trialGoal w (1/8+t) trialOut := by
  have a : 0 ≤ 1/8+t := by linarith [w.nn]
  apply (all_margins a (fun _ => trial_shared w) one_shared).mpr
  refine ⟨1/8+t,a,le_rfl,fun _ => ?_⟩
  rw [sub_self]
  exact (finite_allowance (trial_shared w) one_shared a).mp (trial_afford w)

theorem trial_prefix :
    before (trialSource w) 0 = 0 ∧ cdf (trialSource w) 0 = 1/2 ∧
    before (trialSource w) 1 = 1/2 ∧ cdf (trialSource w) 1 = 7/8+t := by
  norm_num [before,cdf,sum_filter,three_sum,trialSource,threeRow,Fin.lt_def,Fin.le_def]
  ring

theorem trial_forced (a : 0 ≤ d) (f : d < 1/8+t)
    (e : Feasible (trialSource w) fare 0 (trialGoal w d) M) :
    3 ≤ Fintype.card M := by
  obtain ⟨F,G,k,v⟩ := e
  let p := outputLaw (trialSource w) F G
  let A := (⟨p,trialSource w⟩ : Pair _)
  obtain ⟨j,u⟩ := names_needed (q := trialSource w) (p := p) fare_mono k (fun _ => le_rfl)
  obtain ⟨l,r,_⟩ := (mirror_margin A (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (fun i _ => trial_positive w i) a).mp v
  obtain ⟨o,b,g,y⟩ := trial_prefix w
  have rank_need (i : Fin 3) : before (trialSource w) i < cdf p i := by
    have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases e with rfl|rfl|rfl
    · have q := (low_cost p (trialSource w) (1/2) 0).trans l
      linarith [w.lt]
    · have q := (high_cost p (trialSource w) (1/2) 1).trans r
      linarith
    have h : (2 : Fin 3) = topI (uniform 3) := (last_rank _).mpr (by decide)
    have c : cdf p 2 = 1 := by rw [h,cdf_top]
    rw [← prefix_previous _ (1 : Fin 3) 2 (by decide)]
    linarith [w.lt]
  have surj : Function.Surjective j := by
    intro i
    have z := rank_need i
    obtain ⟨m,x,y'⟩ := u i ((before_nn _ _).trans_lt z)
    exact ⟨m,le_antisymm (Nat.le_of_succ_le_succ (fare_rank.mp x))
      (le_of_not_gt fun c => z.not_ge (y'.trans (cdf_before _ c)))⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ surj

theorem width_two_value (d : ℝ) (a : 0 ≤ d) :
    Feasible (trialSource w) fare 0 (trialGoal w d) Bool ↔ 1/8+t ≤ d := by
  constructor
  · intro h
    by_contra! z
    have k := trial_forced w a z h
    simp at k
  intro h
  refine ⟨trialWrite,trialRead,trial_safe,?_⟩
  rw [trial_output]
  intro K N f g C b e T y
  exact (trial_bound w K N C b e T y).trans (add_le_add le_rfl h)

end Carry

#print axioms Carry.trial_bound
#print axioms Carry.trial_prefix
#print axioms Carry.trial_forced
#print axioms Carry.width_two_value

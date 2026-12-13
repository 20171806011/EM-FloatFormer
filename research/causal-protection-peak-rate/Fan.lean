import BinaryEnd
namespace Reveal
open Finset
open scoped Classical
variable {J X O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {S : Book J} {P : Process S X O} {U V : Supply} {s r t T A : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K}

def treeBill (A : ℕ) (U : Supply) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => A*(slots U s+treeBill A U (s+1) r)
termination_by n => n

structure Spread (P : Process S X O) (q : X → ℕ → J → K)
    (x : X) (s : ℕ) (v : J → K) : Prop where
  nonneg : ∀ j, 0≤v j
  travel : ∀ y, same P s x y → ∀ j, |q x s j-target (P.goal y) j|≤v j
  span : ∀ y, same P s x y → ∀ z, same P s x z → ∀ j,
    |target (K:=K) (P.goal y) j-target (P.goal z) j|≤v j

omit [Fintype J] [DecidableEq J] [Fintype O] in
theorem child_reps (P : Process S X O) (s : ℕ) (x : X) :
    ∃ rep : O → X, (∀ b, same P s x (rep b)) ∧
    ∀ y, same P s x y → same P (s+1) (rep (P.signal y s)) y := by
  have point (b : O) : ∃ y, same P s x y ∧
      (∀ z, same P s x z → P.signal z s=b → P.signal y s=b) := by
    by_cases h : ∃ y, same P s x y ∧ P.signal y s=b
    · obtain ⟨y,g,e⟩ := h
      exact ⟨y,g,fun _ _ _ => e⟩
    exact ⟨x,fun _ _ => rfl,fun z g e => (h ⟨z,g,e⟩).elim⟩
  let rep := fun b => (point b).choose
  refine ⟨rep,fun b => (point b).choose_spec.1,?_⟩
  intro y h i le
  by_cases e : i=s
  · subst i
    exact (point _).choose_spec.2 y h rfl
  exact ((point _).choose_spec.1 i (by omega)).symm.trans (h _ (by omega))

omit [DecidableEq J] in
theorem fan_bound (ok : SoftOn P U T q) (stop : s+r=T) (x : X) :
    ∃ v : J → K, Spread P q x s v ∧ ∑ j,v j≤(treeBill (Fintype.card O) U s r:K) := by
  induction r generalizing s x with
  | zero =>
    simp only [add_zero] at stop
    subst s
    refine ⟨fun _ => 0,⟨fun _ => le_refl _,?_,?_⟩,by simp [treeBill]⟩
    · intro y h j
      rw [ok.done,terminal_identifies ok h]
      simp
    intro y h z g j
    rw [←terminal_identifies ok h,←terminal_identifies ok g]
    simp
  | succ r ih =>
    obtain ⟨rep,prev,next⟩ := child_reps P s x
    have leg (b : O) := ih (s:=s+1) (by omega) (rep b)
    let v := fun b => (leg b).choose
    have valid (b : O) : Spread P q (rep b) (s+1) (v b) := (leg b).choose_spec.1
    let w := fun b j => |q x s j-q (rep b) (s+1) j|+v b j
    have pos (b : O) (j : J) : 0≤w b j := add_nonneg (abs_nonneg _) ((valid b).nonneg j)
    have hit (y : X) (e : same P s x y) (j : J) :
        |q x s j-target (P.goal y) j|≤w (P.signal y s) j := by
      exact (abs_sub_le _ _ _).trans
        (add_le_add (le_refl _) ((valid _).travel y (next _ e) j))
    have one (b : O) (j : J) : w b j≤∑ a,w a j :=
      single_le_sum (fun a _ => pos a j) (mem_univ b)
    refine ⟨fun j => ∑ b,w b j,⟨fun j => sum_nonneg (fun b _ => pos b j),
      fun y g j => (hit _ g _).trans (one _ _),?_⟩,?_⟩
    · intro y e z g j
      by_cases i : P.signal y s=P.signal z s
      · have m := next z g
        rw [←i] at m
        exact ((valid _).span _ (next y e) _ m j).trans
          ((le_add_of_nonneg_left (abs_nonneg _)).trans (one _ _))
      have both := sum_le_sum_of_subset_of_nonneg (f:=fun b => w b j)
        (subset_univ ({P.signal y s,P.signal z s} : Finset O)) (fun b _ _ => pos b j)
      rw [sum_pair i] at both
      have a := hit y e j
      rw [abs_sub_comm] at a
      exact (abs_sub_le _ _ _).trans ((add_le_add a (hit z g j)).trans both)
    have unit (b : O) : ∑ j,w b j≤
        (slots U s:K)+(treeBill (Fintype.card O) U (s+1) r:K) := by
      simp only [w,sum_add_distrib]
      rw [ok.causal s _ _ (prev b)]
      exact add_le_add (ok.speed (rep b) s (by omega)) (leg b).choose_spec.2
    rw [sum_comm]
    apply (sum_le_sum (fun b _ => unit b)).trans
    simp [treeBill,nsmul_eq_mul]

#print axioms child_reps
#print axioms fan_bound
end Reveal

import CrossingCharge
namespace Reveal
open Finset
open scoped Classical
variable {J X O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {S : Book J} {P : Process S X O} {s k r t T c m A : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K}

structure Charged (P : Process S X O) (q : X → ℕ → J → K)
    (s : ℕ) (x : X) (v : J → K) : Prop where
  travel : ∀ y, same P s x y → ∀ j, |q x s j-target (P.goal y) j|≤v j
  base : ∀ j, (Fintype.card O:K)*(1-|q x s j|)≤v j
  adverse : ∀ y, same P s x y → ∀ j, 1≤|q x s j-target (P.goal y) j| →
    (Fintype.card O:K)+|q x s j|≤v j

omit [DecidableEq J] in
theorem whole_fan (wide : 2≤Fintype.card O) (ok : SoftOn P (flatSupply 1) T q)
    (stop : s+r=T) (x : X) :
    ∃ v : J → K, Charged P q s x v ∧
      ∑ j,v j≤(treeBill (Fintype.card O) (flatSupply 1) s r:K) := by
  induction r generalizing s x with
  | zero =>
    simp only [add_zero] at stop
    subst s
    refine ⟨fun _ => 0,⟨?_,?_,?_⟩,by simp [treeBill]⟩
    · intro y g j
      rw [ok.done,terminal_identifies ok g]
      simp
    · intro j
      rw [ok.done]
      cases h : P.goal x j <;> simp [target,signBit,h]
    intro y g j z
    rw [ok.done,terminal_identifies ok g] at z
    norm_num at z
  | succ r ih =>
    obtain ⟨rep,prev,next⟩ := child_reps P s x
    have leg (b : O) := ih (s:=s+1) (by omega) (rep b)
    let v := fun b => (leg b).choose
    have valid (b : O) : Charged P q (s+1) (rep b) (v b) := (leg b).choose_spec.1
    let w := fun b j => |q x s j-q (rep b) (s+1) j|+v b j
    have first (b : O) (y : X) (e : same P (s+1) (rep b) y) (j : J) :
        |q x s j-target (P.goal y) j|≤w b j := by
      exact (abs_sub_le _ _ _).trans (add_le_add (le_refl _) ((valid b).travel y e j))
    have pos (b : O) (j : J) : 0≤w b j :=
      (abs_nonneg _).trans (first b (rep b) (fun _ _ => rfl) j)
    have box (j : J) : |q x s j|≤1 := abs_le.mpr (ok.within x s (by omega) j)
    have base (b : O) (j : J) : 1-|q x s j|≤w b j := by
      have h := first b (rep b) (fun _ _ => rfl) j
      rw [target,terminal_distance _ (box j)] at h
      exact (cheap_sign _ _).trans h
    have bill (b : O) : gap (q x s) (q (rep b) (s+1))≤1 := by
      rw [ok.causal s _ _ (prev b)]
      simpa [flat_slots] using ok.speed (rep b) s (by omega)
    refine ⟨fun j => ∑ b,w b j,⟨?_,?_,?_⟩,?_⟩
    · intro y e j
      exact (first _ y (next y e) j).trans
        (single_le_sum (fun b _ => pos b j) (mem_univ _))
    · intro j
      simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun b _ => base b j)
    · intro y e j unfavorable
      let b := P.signal y s
      have step : |q x s j-q (rep b) (s+1) j|≤1 :=
        (single_le_sum (f:=fun i => |q x s i-q (rep b) (s+1) i|)
          (fun i _ => abs_nonneg _) (mem_univ j)).trans (bill b)
      apply collect_charge (fun i => w i j) (q x s j) b (fun i => base i j)
      have hi : 1≤(Fintype.card O:K) := by exact_mod_cast (show 1≤Fintype.card O by omega)
      exact crossing_charge hi (P.goal y j) (box j)
        (abs_le.mpr (ok.within (rep b) (s+1) (by omega) j)) unfavorable step
        ((valid b).base j) ((valid b).adverse y (next y e) j)
    have unit (b : O) : ∑ j,w b j≤1+(treeBill (Fintype.card O) (flatSupply 1) (s+1) r:K) := by
      simp only [w,sum_add_distrib]
      exact add_le_add (bill b) (leg b).choose_spec.2
    rw [sum_comm]
    apply (sum_le_sum (fun b _ => unit b)).trans
    simp [treeBill,nsmul_eq_mul,flat_slots]

#print axioms whole_fan
end Reveal

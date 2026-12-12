import Chronology
namespace Reveal
open Finset
open scoped Classical
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {P : Process S X O} {s t T : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K}

omit [DecidableEq J] in
theorem last_near (ok : SoftOn P (flatSupply 1) T q) (stop : s+1=T)
    {x y z : X} (e : same P s x y) (f : same P s x z) :
    (diff (P.goal y) (P.goal z)).card≤1 := by
  have a := soft_future ok y (show s≤T by omega)
  have b := soft_future ok z (show s≤T by omega)
  simp [flatSupply,show T-s=1 by omega] at a b
  have left : gap (target (P.goal y)) (q x s)=cost (q y s) (P.goal y) := by
    rw [ok.causal _ _ _ e,←target_gap (ok.within y s (by omega))]
    unfold gap
    exact sum_congr rfl (fun j _ => abs_sub_comm _ _)
  have h := gap_triangle (target (P.goal y)) (q x s) (target (P.goal z))
  rw [gap_signs,left,ok.causal _ _ _ f,target_gap (ok.within z s (by omega))] at h
  have g : ((diff (P.goal y) (P.goal z)).card:K)≤1 := by linarith
  exact_mod_cast g

omit [DecidableEq J] in
theorem far_contains {w u v : Truth J} (short : (diff u v).card≤1)
    (far : (diff w u).card≤(diff w v).card) : diff w u⊆diff w v := by
  rcases near (c:=w) short with yes|yes
  · have h := (between_iff w u v).mp (swap.mp yes)
    exact (eq_of_subset_of_card_le h far).ge
  exact (between_iff w v u).mp (swap.mp yes)

omit [DecidableEq J] in
theorem only_one_leaf (ok : SoftOn P (flatSupply 1) T q) (stop : s+1=T)
    (x : X) (w : Truth J) :
    ∃ z, same P s x z ∧ ∀ y, same P s x y → ∀ j,
      |target (K:=K) w j-target (P.goal y) j| ≤
      |target (K:=K) w j-target (P.goal z) j| := by
  obtain ⟨v,m,mx⟩ := exists_max_image (cell P x s) (fun u => (diff w u).card)
    (show (cell P x s).Nonempty from ⟨_,member P x s⟩)
  obtain ⟨z,f,rfl⟩ := (mem_filter.mp m).2
  refine ⟨z,f,?_⟩
  intro y e j
  have h := far_contains (last_near ok stop e f) (mx _ (goal_at_prefix e))
  by_cases a : w j=P.goal y j
  · simp [target,a]
  have b := (in_diff _ _ _).mp (h ((in_diff _ _ _).mpr a))
  have eq : P.goal y j=P.goal z j := by
    cases h1 : w j <;> cases h2 : P.goal y j <;> cases h3 : P.goal z j <;> simp_all
  simp [target,eq]

omit [DecidableEq J] in
theorem price_one_leaf (ok : SoftOn P (flatSupply 1) T q) (stop : s+1=T)
    (x : X) (w : Truth J) :
    ∃ v : J → K, (∀ j, 0≤v j) ∧ ∑ j,v j≤1 ∧
    ∀ y, same P s x y → ∀ j,
      |target (K:=K) w j-target (P.goal y) j| ≤
      |target (K:=K) w j-q x s j| + v j := by
  obtain ⟨z,f,mx⟩ := only_one_leaf ok stop x w
  refine ⟨fun j => |q x s j-target (P.goal z) j|, fun _ => abs_nonneg _,?_,?_⟩
  · change gap (q x s) (target (P.goal z))≤1
    rw [ok.causal _ _ _ f,target_gap (ok.within z s (by omega))]
    have b := soft_future ok z (show s≤T by omega)
    simpa [flatSupply,show T-s=1 by omega] using b
  exact fun y e j => (mx y e j).trans (abs_sub_le _ _ _)

#print axioms last_near
#print axioms far_contains
#print axioms only_one_leaf
#print axioms price_one_leaf
end Reveal

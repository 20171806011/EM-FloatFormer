import PairTags
namespace Reveal
open Finset
open scoped Classical
variable {O : Type} [Fintype O] {p k n s t T L : ℕ}
variable {a b : O} {f : Fin p ↪ PairTags O k L} {x y : Tape O k}

omit [Fintype O] in
theorem no_hits_yet (n : ℕ) (f : Fin p ↪ PairTags O k L) (a : O) (x : Tape O k) :
    committed n f a x 0=filled p n a x := by
  funext j
  cases j with
  | inl i => simp [committed,filled,Hit,show ¬L≤(f i).1.val by omega]
  | inr i => rfl

omit [Fintype O] in
theorem fresh_hit {j : TapeRows p n}
    (m : j∈diff (committed n f a x t) (committed n f a x (t+1))) :
    ∃ i, j=Sum.inl i ∧ (f i).1.val+t+1=L ∧ (f i).2=snippet x (f i).1 := by
  rw [in_diff] at m
  cases j with
  | inr i => exact (m rfl).elim
  | inl i =>
    refine ⟨i,rfl,?_⟩
    by_cases e : (f i).2=snippet x (f i).1
    · simp [committed,Hit,e] at m
      exact ⟨by omega,e⟩
    simp [committed,Hit,e] at m

omit [Fintype O] in
theorem pair_cost (n : ℕ) (f : Fin p ↪ PairTags O k L) (a : O) (x : Tape O k) (t : ℕ) :
    dist (ideal (committed n f a x t)) (ideal (committed n f a x (t+1)))≤2 := by
  rw [doubled]
  suffices h : (diff (committed n f a x t) (committed n f a x (t+1))).card≤1 by omega
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨u,rfl,d,e⟩ := fresh_hit hi
  obtain ⟨v,rfl,h,g⟩ := fresh_hit hj
  have eq : (f u).1=(f v).1 := Fin.ext (by omega)
  have identify (w : Fin p) (tag : (f w).2=snippet x (f w).1) :
      f w=(⟨(f w).1,snippet x (f w).1⟩ : PairTags O k L) :=
    Sigma.ext rfl (heq_of_eq tag)
  refine congrArg Sum.inl (f.injective ?_)
  exact (identify u e).trans
    ((congrArg (fun i => (⟨i,snippet x i⟩ : PairTags O k L)) eq).trans (identify v g).symm)

theorem all_seen (samePrefix : same (pairAddress n s f a) T x y)
    (i : Fin (k+1)) (past : s+i.val<T) : x i=y i := by
  have g := samePrefix _ past
  change codeAt a s x (s+i.val)=codeAt a s y (s+i.val) at g
  rwa [code_reads,code_reads] at g

theorem known_phase (s : ℕ) (f : Fin p ↪ PairTags O k L) (a : O) (t : ℕ)
    (layout : n+2*L=k+1) :
    KnownAfter (pairAddress n s f a) (s+n+2*t)
      (fun x => ideal (committed n f a x (t+1))) := by
  intro T lt x y e
  apply congrArg ideal
  funext j
  cases j with
  | inr i =>
    have z := all_seen e 0 (by simpa using (show s<T by omega))
    simp [committed,z]
  | inl i =>
    by_cases ready : L≤(f i).1.val+(t+1)
    · have tag : snippet x (f i).1=snippet y (f i).1 := by
        funext a
        apply all_seen e
        simp only [Fin.val_castLE]
        omega
      simp [committed,Hit,tag]
    simp [committed,Hit,ready]

#print axioms no_hits_yet
#print axioms fresh_hit
#print axioms pair_cost
#print axioms all_seen
#print axioms known_phase
end Reveal

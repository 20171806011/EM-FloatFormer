import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Reveal
open Finset
variable {X : Type} [DecidableEq X]

def dist (q v : Finset X) := (q \ v).card+(v \ q).card

theorem self_dist (q : Finset X) : dist q q=0 := by simp [dist]

theorem symmetry (q v : Finset X) : dist q v=dist v q := by
  unfold dist
  exact Nat.add_comm _ _

theorem accounting (q v : Finset X) :
    dist q v+q.card=v.card+2*(q \ v).card := by
  have a := card_sdiff_add_card_inter q v
  have b := card_sdiff_add_card_inter v q
  rw [inter_comm] at b
  unfold dist
  omega

theorem triangle (q v w : Finset X) : dist q w≤dist q v+dist v w := by
  have via (a b c : Finset X) : (a \ c).card ≤ (a \ b).card+(b \ c).card := by
    refine le_trans (card_le_card ?_) (card_union_le (a \ b) (b \ c))
    intro i h
    obtain ⟨g,f⟩ := mem_sdiff.mp h
    by_cases yes : i∈b
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨yes,f⟩))
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨g,yes⟩))
  have a := via q v w
  have b := via w v q
  unfold dist
  omega

theorem bounded_path {n : ℕ} (p : ℕ → Finset X)
    (h : ∀ t, t<n → dist (p t) (p (t+1))≤1)
    {i k : ℕ} (a : i≤k) (b : k≤n) : dist (p i) (p k)≤k-i := by
  induction k, a using Nat.le_induction with
  | base => simp [self_dist]
  | succ j g ih =>
    have x := ih (by omega)
    have y := h j b
    have z := triangle (p i) (p j) (p (j+1))
    omega

structure Walk (a b : Finset X) (n : ℕ) (p : ℕ → Finset X) : Prop where
  start : p 0=a
  finish : p n=b
  step : ∀ t, t<n → dist (p t) (p (t+1))≤1
  guard : ∀ v t, t≤n → (p t \ v).card ≤ max (a \ v).card (b \ v).card

theorem delete_step (a : Finset X) (i : X) : dist a (a.erase i)≤1 := by
  have g : (a.erase i \ a)=∅ := sdiff_eq_empty_iff_subset.mpr (erase_subset _ _)
  have m : a \ a.erase i ⊆ {i} := by
    intro j h
    obtain ⟨x,y⟩ := mem_sdiff.mp h
    exact mem_singleton.mpr (by by_contra no;exact y (mem_erase.mpr ⟨no,x⟩))
  simpa [dist,g] using card_le_card m

theorem rise (a b v : Finset X) (h : a⊆b) : (a \ v).card≤(b \ v).card :=
  card_le_card (fun _ m => mem_sdiff.mpr ⟨h (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩)

/-- Erase before inserting, so every fixed target sees no more collateral
damage at any internal time than at the worse of the two endpoints. -/
theorem possible_walk (a b : Finset X) (n : ℕ) (cost : dist a b≤n) :
    ∃ p, Walk a b n p := by
  induction n generalizing a with
  | zero =>
    have m : a=b := by
      unfold dist at cost
      exact Subset.antisymm
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
    subst a
    exact ⟨fun _ => b,rfl,rfl,fun t g => by omega,fun _ _ _ => le_max_left _ _⟩
  | succ n ih =>
    have go : ∃ c : Finset X, dist a c≤1 ∧ dist c b≤n ∧
        (c⊆a ∨ c⊆b) := by
      by_cases sub : a⊆b
      · by_cases back : b⊆a
        · have eq := Subset.antisymm sub back
          subst b
          exact ⟨a,by simp [self_dist],by simp [self_dist],Or.inl (Subset.refl _)⟩
        obtain ⟨i,h⟩ := sdiff_nonempty.mpr back
        have x := mem_sdiff.mp h
        refine ⟨insert i a,?_,?_,Or.inr (insert_subset x.1 sub)⟩
        · have g := delete_step (insert i a) i
          rw [erase_insert x.2] at g
          rwa [symmetry]
        · have u := sdiff_eq_empty_iff_subset.mpr (insert_subset x.1 sub)
          unfold dist at *
          rw [u,sdiff_insert,card_erase_of_mem h,card_empty]
          omega
      · obtain ⟨i,h⟩ := sdiff_nonempty.mpr sub
        have x := mem_sdiff.mp h
        refine ⟨a.erase i,delete_step _ _,?_,Or.inl (erase_subset _ _)⟩
        have eq : b \ a.erase i=b \ a := by
          ext j
          simp only [mem_sdiff,mem_erase]
          by_cases g : j=i
          · subst j;simp [x.2]
          · simp [g]
        have pos := card_pos.mpr (show (a \ b).Nonempty from ⟨i,h⟩)
        unfold dist at *
        rw [eq,erase_sdiff_comm,card_erase_of_mem h]
        omega
    obtain ⟨c,dist1,rest,sub⟩ := go
    obtain ⟨q,w⟩ := ih c rest
    let p := fun t => if t=0 then a else q (t-1)
    refine ⟨p,by simp [p],by simp [p,w.finish],?_,?_⟩
    · rintro (_|t) h
      · simpa [p,w.start] using dist1
      · simpa [p] using w.step t (by omega)
    · intro v t h
      by_cases e : t=0
      · simp [p,e]
      rw [show p t=q (t-1) by simp [p,e]]
      apply (w.guard v (t-1) (by omega)).trans
      rcases sub with g|g
      · exact max_le_max (rise _ _ _ g) (le_refl _)
      · exact max_le ((rise _ _ _ g).trans (le_max_right _ _)) (le_max_right _ _)

#print axioms self_dist
#print axioms symmetry
#print axioms accounting
#print axioms triangle
#print axioms bounded_path
#print axioms delete_step
#print axioms rise
#print axioms possible_walk
end Reveal

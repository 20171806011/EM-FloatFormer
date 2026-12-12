import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Spectral

variable {M I : Type} {k D : ℕ}

/-- A name can have many count vectors at the same date. D bounds terminal span. -/
structure Counting (I M : Type) (k D : ℕ) where
  atCut : ℕ → M → (I → ℕ) → Prop
  next : M → (I → ℕ) → M
  start : ∀ p : I → ℕ, (∀ i, p i ≤ k) → ∃ m, atCut 0 m p
  carry : ∀ {t m x}, t < k → atCut t m x → ∀ b : I → ℕ, (∀ i, b i ≤ 1) →
    atCut (t+1) (next m b) (x+b)
  age : ∀ {t u m x y}, atCut t m x → atCut u m y → t = u
  finish : ∀ {m x y}, atCut k m x → atCut k m y → ∀ i, x i ≤ y i + D

variable (C : Counting I M k D)

def values (m : M) (i : I) : Set ℕ := {n | ∃ t x, C.atCut t m x ∧ x i = n}
def floorVec (m : M) (i : I) : ℕ := sInf (values C m i)

theorem floor_below {t : ℕ} {m : M} {x : I → ℕ} (h : C.atCut t m x) (i : I) :
    floorVec C m i ≤ x i :=
  Nat.sInf_le (show x i ∈ values C m i from ⟨t,x,h,rfl⟩)

theorem floor_attained {t : ℕ} {m : M} {x : I → ℕ} (h : C.atCut t m x) (i : I) :
    ∃ y, C.atCut t m y ∧ y i = floorVec C m i := by
  have hn : (values C m i).Nonempty := ⟨x i,t,x,h,rfl⟩
  obtain ⟨u, y, hy, he⟩ := Nat.sInf_mem hn
  rw [C.age hy h] at hy
  exact ⟨y,hy,he⟩

theorem floor_update {t : ℕ} {m : M} {x : I → ℕ} (ht : t < k) (h : C.atCut t m x)
    (b : I → ℕ) (hb : ∀ i, b i ≤ 1) (i : I) :
    floorVec C (C.next m b) i ≤ floorVec C m i + b i := by
  obtain ⟨y, hy, he⟩ := floor_attained C h i
  rw [← he]
  exact floor_below C (C.carry ht hy b hb) i

variable [Fintype I]

/-- Follow one true prefix per starting grid point. Spend one unit of count when
possible. A step without a spend marks a new name whose entire lower corner is p. -/
theorem marks (p : I → ℕ) (hp : ∀ i, p i ≤ k) (t : ℕ) (ht : t ≤ k) :
    ∃ (m : M) (x : I → ℕ) (S : Finset M), C.atCut t m x ∧
      (∀ i, floorVec C m i ≤ p i) ∧
      (∀ n ∈ S, floorVec C n = p ∧ ∃ u < t, ∃ y, C.atCut u n y) ∧
      S.card + (∑ i, x i) = t + ∑ i, p i := by
  classical
  induction t with
  | zero =>
    obtain ⟨m, hm⟩ := C.start p hp
    exact ⟨m,p,∅,hm,floor_below C hm,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨m, x, S, h, hl, hs, he⟩ := ih (by omega)
    by_cases hz : floorVec C m = p
    · have hn : m ∉ S := by
        intro hm
        obtain ⟨u, hu, y, hy⟩ := (hs m hm).2
        exact (ne_of_lt hu) (C.age hy h)
      refine ⟨_, x+0, insert m S, C.carry ht h 0 (by simp), ?_, ?_, ?_⟩
      · intro i
        simpa [hz] using floor_update C ht h 0 (by simp) i
      · intro n hmem
        rcases mem_insert.mp hmem with hn'|hn'
        · subst n
          exact ⟨hz,t,by omega,x,h⟩
        · obtain ⟨hnp,u,hu,y,hy⟩ := hs n hn'
          exact ⟨hnp,u,by omega,y,hy⟩
      · rw [card_insert_of_notMem hn, add_zero]
        omega
    · obtain ⟨j, hj⟩ : ∃ j, floorVec C m j < p j := by
        by_contra! hge
        exact hz (funext fun j => le_antisymm (hl j) (hge j))
      let b := fun i => if i = j then 1 else 0
      have hb : ∀ i, b i ≤ 1 := by intro i; unfold b; split <;> omega
      refine ⟨_,x+b,S,C.carry ht h b hb,?_,?_,?_⟩
      · intro i
        refine (floor_update C ht h b hb i).trans ?_
        by_cases heq : i = j
        · subst i; simp [b]; omega
        · simpa [b,heq] using hl i
      · intro n hn
        obtain ⟨hnp,u,hu,y,hy⟩ := hs n hn
        exact ⟨hnp,u,by omega,y,hy⟩
      · have hb1 : ∑ i, b i = 1 := by simp [b]
        simp only [Pi.add_apply,sum_add_distrib,hb1]
        omega

theorem many_marks (p : I → ℕ) (hp : ∀ i, p i ≤ k) :
    ∃ S : Finset M, (∀ m ∈ S, floorVec C m = p) ∧ k - Fintype.card I * D ≤ S.card := by
  obtain ⟨m, x, S, h, hl, hs, he⟩ := marks C p hp k le_rfl
  refine ⟨S, fun n hn => (hs n hn).1, ?_⟩
  have hf : (∑ i, x i) ≤ ∑ i, (p i + D) := by
    apply sum_le_sum
    intro i _
    obtain ⟨y, hy, hiy⟩ := floor_attained C h i
    have hbound := C.finish h hy i
    rw [hiy] at hbound
    exact hbound.trans (Nat.add_le_add_right (hl i) D)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,Nat.cast_id] at hf
  omega

include C in
theorem count_lower [Fintype M] :
    (k+1) ^ Fintype.card I * (k - Fintype.card I * D) ≤ Fintype.card M := by
  classical
  let P := I → Fin (k+1)
  let val := fun p : P => fun i => (p i).val
  choose S hs hcard using fun p : P => many_marks C (val p) (fun i => Nat.le_of_lt_succ (p i).isLt)
  have hd : (↑(univ : Finset P) : Set P).PairwiseDisjoint S := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro m hm hn
    have h := (hs p m hm).symm.trans (hs q m hn)
    exact hpq (funext fun i => Fin.ext (congrFun h i))
  have h0 := sum_le_sum (s := (univ : Finset P)) (fun p _ => hcard p)
  rw [← card_biUnion hd, sum_const,card_univ,nsmul_eq_mul] at h0
  have he : Fintype.card P = (k+1)^Fintype.card I := by simp [P]
  rw [he] at h0
  exact h0.trans (card_le_univ _)

end Spectral

#print axioms Spectral.floor_below
#print axioms Spectral.floor_attained
#print axioms Spectral.floor_update
#print axioms Spectral.marks
#print axioms Spectral.many_marks
#print axioms Spectral.count_lower

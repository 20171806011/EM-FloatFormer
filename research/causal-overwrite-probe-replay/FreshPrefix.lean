import ClearPath
namespace Revise.Replay
open Finset
noncomputable section
variable {d t r h n : ℕ} {U : Type}
  {F : Table d U} {q : U → Tree d} {p : State d U}

/-- One new slot plus the guard of the support immediately *before* adding it. -/
def spend (h r : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => spend h r m+m*h+r+1

theorem twice_spend (h r n : ℕ) :
    2*spend h r n = 2*n*(r+1)+n*(n-1)*h := by
  induction n with
  | zero => simp [spend]
  | succ m ih =>
    rw [spend]
    cases m with
    | zero => simp [spend,Nat.mul_add]
    | succ a =>
      simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ,Nat.mul_add,
        Nat.add_mul] at ih ⊢
      omega

/-- Old names cannot reappear after adding *any* support off the accumulated guard.
K omits the current name, which is excluded by testing the empty extra support. -/
def Rich (F : Table d U) (p : State d U) (h r n : ℕ) :=
  ∃ (u : U) (X C : Bits d) (K : Finset U),
    Reach F p u X ∧ X.card=n ∧ X⊆C ∧ C.card≤spend h r n ∧ K.card=n ∧
    ∀ H : Bits d, Disjoint H C → ∀ z∈K, ¬Reach F p z (X∪H)

theorem fresh_route (ok : solves F q p) (cap : outside F p h) (b : budget q r)
    (room : spend h r n≤d) : Rich F p h r n := by
  classical
  induction n with
  | zero =>
    obtain ⟨v,g⟩ := init_zero F p
    exact ⟨v,∅,∅,∅,g,by simp [spend]⟩
  | succ m ih =>
    rw [spend] at room
    obtain ⟨u,X,C,K,a,s,sub,c,l,no⟩ := ih (by omega)
    have newName : u∉K := fun e => no ∅ (by simp) u e (by simpa using a)
    obtain ⟨B,e,block⟩ := guard ok cap b a
    have bound : (C∪B).card≤spend h r m+m*h+r := by
      rw [s] at e
      exact (card_union_le ..).trans (by omega)
    obtain ⟨i,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show (C∪B).card<(univ : Bits d).card from by rw [card_fin];omega)
    have f : i∉C := fun v => free (mem_union_left _ v)
    have j : i∉B := fun v => free (mem_union_right _ v)
    have ne : i∉X := fun v => f (sub v)
    refine ⟨_, insert i X,insert i (C∪B), insert u K,a.step i true,
      by rw [card_insert_of_notMem ne,s],?_,?_,by rw [card_insert_of_notMem newName,l],?_⟩
    · intro v m
      simp only [mem_insert,mem_union] at *
      exact m.imp_right (fun w => Or.inl (sub w))
    · rw [card_insert_of_notMem free,spend]
      omega
    · intro H g z hz
      have old : Disjoint (insert i H) C := by
        apply disjoint_left.mpr
        intro k q₁ q₂
        rcases mem_insert.mp q₁ with rfl|w
        · exact f q₂
        · exact disjoint_left.mp g w (mem_insert_of_mem (mem_union_left _ q₂))
      have ext : Disjoint (insert i H) B := by
        apply disjoint_left.mpr
        intro k q₁ q₂
        rcases mem_insert.mp q₁ with rfl|w
        · exact j q₂
        · exact disjoint_left.mp g w (mem_insert_of_mem (mem_union_right _ q₂))
      rw [show insert i X∪H=X∪insert i H by ext k;simp]
      rcases mem_insert.mp hz with rfl|zK
      · exact block _ (by simp) (disjoint_left.mpr fun _ w v =>
          disjoint_left.mp old w (sub v)) ext
      · exact no _ old _ zK

theorem rich_count [Fintype U] (a : Rich F p h r n) : n<Fintype.card U := by
  classical
  obtain ⟨u,X,C,K,g,_,_,_,l,no⟩ := a
  have free : u∉K := fun e => no ∅ (by simp) u e (by simpa using g)
  have c := card_le_univ (insert u K)
  rw [card_insert_of_notMem free,l] at c
  exact c

theorem prefix_obstruction [Fintype U] (ok : solves F q p) (cap : outside F p h)
    (b : budget q r) : d<spend h r (Fintype.card U) := by
  by_contra! room
  exact Nat.lt_irrefl _ (rich_count (fresh_route ok cap b room))

theorem quadratic [Fintype U] (ok : solves F q p) (cap : paid F p t) (b : budget q r)
    (W : ℕ) (size : Fintype.card U=W) :
    2*(d+1)≤2*W*(r+1)+W*(W-1)*t := by
  have c := prefix_obstruction ok (raw_bound cap) b
  rw [size] at c
  rw [←twice_spend]
  exact Nat.mul_le_mul_left _ c

theorem quadratic_own [Fintype U] (ok : solves F q p) (cap : paid F p t)
    (own : ownOnClear F p) (b : budget q r) (W : ℕ) (size : Fintype.card U=W) :
    2*(d+1)≤2*W*(r+1)+W*(W-1)*(t-1) := by
  have c := prefix_obstruction ok (own_bound cap own) b
  rw [size] at c
  rw [←twice_spend]
  exact Nat.mul_le_mul_left _ c

theorem one_without_terminal [Fintype U] (ok : solves F q p) (cap : paid F p 1)
    (b : budget q 0) (W : ℕ) (size : Fintype.card U=W) :
    2*(d+1)≤W*(W+1) := by
  have c := quadratic ok cap b W size
  cases W with
  | zero => simp at c
  | succ m =>
    simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ,Nat.mul_zero,
      Nat.add_zero] at c ⊢
    omega

#print axioms twice_spend
#print axioms fresh_route
#print axioms rich_count
#print axioms prefix_obstruction
#print axioms quadratic
#print axioms quadratic_own
#print axioms one_without_terminal
end
end Revise.Replay

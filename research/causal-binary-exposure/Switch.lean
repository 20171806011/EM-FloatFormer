import Deterministic

noncomputable section
namespace Gate

variable {H : Type} [DecidableEq H] (S : Finset H)
variable (u : ℝ) (a : 0 < u) (b : u < 1/2)

def switched : Game (↥S) (H × Bool) where
  u := u
  pos := a
  interior := b
  hit := fun r p i => if r=p.2 then decide (i.val=p.1) else decide (i.val≠p.1)
  key := fun r i => (i.val,r)
  exclusive := by
    intro r i h
    simp only [ite_true,decide_eq_true_eq]
    exact Subtype.ext_iff.symm

theorem balanced_input (p : H × Bool) (i : ↥S) :
    (level (switched S u a b) false p i)^2+(level (switched S u a b) true p i)^2=u^2 := by
  rcases p with ⟨h,r⟩
  cases r <;> by_cases t : i.val=h <;> simp [level,switched,t]

theorem full_atoms (p : H × Bool) (i : ↥S) (r : Bool) :
    0 < 1/2-level (switched S u a b) r p i ∧
    0 < 1/2+level (switched S u a b) r p i := by
  unfold level
  split
  · change 0 < 1/2-u ∧ 0 < 1/2+u
    constructor <;> linarith
  constructor <;> norm_num

variable [Fintype H]

def cost (n : ℕ) := u^2*(1-1/(n:ℝ)^2)

theorem subgame (p : S.Nonempty) (ε : ℝ) :
    mixed (switched S u a b) ε ↔ cost u S.card ≤ ε := by
  let T := switched S u a b
  have d : Fintype.card (↥S) = S.card := by simp
  have n : 0 < S.card := Finset.card_pos.mpr p
  by_cases y : 2 ≤ Fintype.card (↥S)
  · have w := mixed_threshold T y ε
    rw [d] at w
    exact w
  have e : Fintype.card (↥S)=1 := by omega
  constructor
  · intro h
    have w := random_lower T (by exact_mod_cast (show 0 < Fintype.card (↥S) by omega)) h
    rw [d] at w
    exact w
  intro h
  have q : S.card=1 := by omega
  rw [q,cost] at h
  norm_num at h
  intro c
  obtain ⟨L,v⟩ := include_pure T (pure_isolated T e) c
  exact ⟨L,fun i => (v i).trans h⟩

theorem deterministic_block (p : 3 ≤ S.card) (ε : ℝ) :
    pure (switched S u a b) ε ↔ u^2 ≤ ε :=
  pure_threshold _ (by simpa using p) _

include a in
omit [Fintype H] [DecidableEq H] in
theorem cost_strict {m n : ℕ} (p : 0 < m) (q : m < n) :
    cost u m < cost u n := by
  have y : (0:ℝ)< m := by exact_mod_cast p
  have z : (m:ℝ)<n := by exact_mod_cast q
  apply mul_lt_mul_of_pos_left _ (pow_pos a _)
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (pow_pos y _) (by nlinarith)) _

theorem all_proper (h : 3 ≤ Fintype.card H) :
    (∀ T : Finset H, T.Nonempty → T.card < Fintype.card H →
      mixed (switched T u a b) (cost u (Fintype.card H-1))) ∧
    ¬mixed (switched (Finset.univ : Finset H) u a b) (cost u (Fintype.card H-1)) := by
  constructor
  · intro T p x
    rw [subgame T u a b p]
    rcases (show T.card ≤ Fintype.card H-1 by omega).eq_or_lt with e|e
    · rw [e]
    exact (cost_strict u a (Finset.card_pos.mpr p) e).le
  have p : (Finset.univ : Finset H).Nonempty := by rw [← Finset.card_pos,Finset.card_univ];omega
  rw [subgame _ u a b p,Finset.card_univ]
  exact (cost_strict u a (m:=Fintype.card H-1) (n:=Fintype.card H) (by omega) (by omega)).not_ge

end Gate
end

#print axioms Gate.balanced_input
#print axioms Gate.full_atoms
#print axioms Gate.subgame
#print axioms Gate.deterministic_block
#print axioms Gate.cost_strict
#print axioms Gate.all_proper

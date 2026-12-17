import Reach
namespace FlipBudget

variable {d b : Nat} {p q u v w : Reg b}

/-- For a coordinate of disagreement between p and q, a common neighbor
must spend the entire flip budget there on one side of the fork. -/
theorem common_at (k : Fin b) (e : p k≠q k) (a : Sparse p u) (c : Sparse q u) :
    u=flip p (k.val+1) ∨ u=flip q (k.val+1) := by
  by_cases z : p k=u k
  · right
    obtain ⟨i,_,t⟩ := (hamming q u).mpr c
    have hi : k.val+1=i := by
      by_cases hi : k.val+1=i
      · exact hi
      · rw [t] at z
        simp [flip,hi] at z
        exact False.elim (e z)
    rw [hi,t]
  · left
    obtain ⟨i,_,t⟩ := (hamming p u).mpr a
    have hi : k.val+1=i := by
      by_cases hi : k.val+1=i
      · exact hi
      · rw [t] at z
        simp [flip,hi] at z
    rw [hi,t]

theorem at_most_two (e : p≠q) (a : Sparse p u) (a' : Sparse q u)
    (c : Sparse p v) (c' : Sparse q v) (g : Sparse p w) (g' : Sparse q w) :
    u=v ∨ u=w ∨ v=w := by
  have diff : ∃ k : Fin b, p k≠q k := by
    by_cases h : ∃ k : Fin b, p k≠q k
    · exact h
    · apply False.elim
      apply e
      funext i
      by_cases h' : p i=q i
      · exact h'
      · exact False.elim (h ⟨i,h'⟩)
  obtain ⟨k,eq⟩ := diff
  rcases common_at k eq a a' with a₁|a₁ <;> rcases common_at k eq c c' with c₁|c₁ <;>
    rcases common_at k eq g g' with g₁|g₁ <;> grind

/-- Exact finite prefix used both for the alias obstruction and the
incidence bound. The order in this source file is newest first. -/
def old (l j : Nat) : Word := [l,j,0]
def new (l j k : Nat) : Word := k::old l j

theorem old_legal (s : Size d) {l j : Nat} (a : l<4) (c : j<d) :
    Legal d (old l j) := by
  have := s.big
  exact ⟨⟨⟨trivial,by omega⟩,c⟩,by omega⟩

theorem old_value {l : Nat} (a : l<4) (j : Nat) : X (old l j)=4*j+l := by
  simp [old,X,Xstep]
  omega

theorem new_value {l : Nat} (a : l<4) (j k : Nat) : X (new l j k)=4*k+l := by
  rw [new,X,old_value a j]
  simp [Xstep,old]
  omega

theorem new_ne {tag : Word → Reg b} (s : Size d) (sep : Separates d X tag)
    {l i j u v : Nat} (a : l<4) (c : i<d) (g : j<d) (x : u<d) (y : v<d) (e : u≠v) :
    tag (new l i u) ≠ tag (new l j v) := by
  intro eq
  have h := sep (new l i u) (new l j v) ⟨old_legal s a c,x⟩ ⟨old_legal s a g,y⟩ rfl eq
  rw [new_value a,new_value a] at h
  omega

/-- For *each* pair of distinct old high entries in the same low slice,
at most two new high entries can use the same representatives on both
rows. Hence aliases cannot be avoided even with unbounded bit width. -/
theorem aliases_forced {tag : Word → Reg b} (s : Size d) (sep : Separates d X tag)
    (mob : ∀ w i, Legal d w → i<d → Sparse (tag w) (tag (i::w)))
    {l i j a c g : Nat} (lo : l<4) (hi : i<d) (hj : j<d) (ne : i≠j)
    (ha : a<d) (hc : c<d) (hg : g<d) (ac : a≠c) (ag : a≠g) (cg : c≠g) :
    tag (new l i a) ≠ tag (new l j a) ∨
    tag (new l i c) ≠ tag (new l j c) ∨
    tag (new l i g) ≠ tag (new l j g) := by
  have different : tag (old l i) ≠ tag (old l j) := by
    intro eq
    have h := sep (old l i) (old l j) (old_legal s lo hi) (old_legal s lo hj) rfl eq
    rw [old_value lo,old_value lo] at h
    omega
  have step (j u : Nat) (e : j<d) (hu : u<d) :
      Sparse (tag (old l j)) (tag (new l j u)) := mob _ _ (old_legal s lo e) hu
  by_cases x : tag (new l i a) = tag (new l j a)
  · by_cases y : tag (new l i c) = tag (new l j c)
    · right; right
      intro z
      have r := at_most_two different (step _ _ hi ha) (x.symm ▸ step _ _ hj ha)
        (step _ _ hi hc) (y.symm ▸ step _ _ hj hc) (step _ _ hi hg) (z.symm ▸ step _ _ hj hg)
      rcases r with r|r|r
      · exact new_ne s sep lo hi hi ha hc ac r
      · exact new_ne s sep lo hi hi ha hg ag r
      · exact new_ne s sep lo hi hi hc hg cg r
    · exact .inr (.inl y)
  · exact .inl x

end FlipBudget

#print axioms FlipBudget.common_at
#print axioms FlipBudget.at_most_two
#print axioms FlipBudget.old_legal
#print axioms FlipBudget.old_value
#print axioms FlipBudget.new_value
#print axioms FlipBudget.new_ne
#print axioms FlipBudget.aliases_forced

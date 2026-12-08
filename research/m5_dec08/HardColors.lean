import Std

/-!
A diamond is K₄ with the edge between its two ports deleted. The
helpers are adjacent to each other and to both ports. The three-color
restriction therefore propagates a color through an incidence chain,
while all three choices of endpoint color admit a concrete extension.
-/
namespace M5.Diamond

def aux₁ (c : Fin 3) : Fin 3 := ⟨(c.val + 1) % 3, by omega⟩
def aux₂ (c : Fin 3) : Fin 3 := ⟨(c.val + 2) % 3, by omega⟩

theorem extend (c : Fin 3) : c ≠ aux₁ c ∧ c ≠ aux₂ c ∧ aux₁ c ≠ aux₂ c := by
  exact (by decide : ∀ t : Fin 3, t ≠ aux₁ t ∧ t ≠ aux₂ t ∧ aux₁ t ≠ aux₂ t) c

theorem force {x y a b : Fin 3} (xa : x ≠ a) (xb : x ≠ b)
    (ya : y ≠ a) (yb : y ≠ b) (ab : a ≠ b) : x = y := by
  have all : ∀ (x y a b : Fin 3), x ≠ a → x ≠ b → y ≠ a → y ≠ b → a ≠ b → x = y := by decide
  exact all x y a b xa xb ya yb ab

end M5.Diamond

namespace M5.HardColors

abbrev Color := Fin 3
abbrev next := M5.Diamond.aux₁
abbrev other := M5.Diamond.aux₂

def Diamond (p q u v : Color) : Prop :=
  u ≠ v ∧ p ≠ u ∧ p ≠ v ∧ q ≠ u ∧ q ≠ v

theorem ports_equal {p q u v : Color} (ok : Diamond p q u v) : p = q := by
  obtain ⟨uv,pu,pv,qu,qv⟩ := ok
  exact M5.Diamond.force pu pv qu qv uv

theorem fill (p : Color) : Diamond p p (next p) (other p) := by
  obtain ⟨pn,po,no⟩ := M5.Diamond.extend p
  exact ⟨no,pn,po,pn,po⟩

theorem exists_diamond_iff (p q : Color) : (∃ u v, Diamond p q u v) ↔ p = q := by
  constructor
  · rintro ⟨_,_,ok⟩
    exact ports_equal ok
  · rintro rfl
    exact ⟨_,_,fill p⟩

/-- Helper colors are attached to the earlier incidence. No edge is
imposed after the last port, and no dummy port is needed for degree zero. -/
def Chain {d : Nat} (p u v : Fin d → Color) : Prop :=
  ∀ i j, i.val + 1 = j.val → Diamond (p i) (p j) (u i) (v i)

theorem chain_ports_equal {d : Nat} {p u v : Fin d → Color} (ok : Chain p u v)
    (i j : Fin d) : p i = p j := by
  have zero : 0 < d := Nat.zero_lt_of_lt i.isLt
  have fixed (k : Nat) (hk : k < d) : p ⟨k,hk⟩ = p ⟨0,zero⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have prev : k < d := Nat.lt_trans (Nat.lt_succ_self _) hk
      have same := ports_equal (ok ⟨k,prev⟩ ⟨k+1,hk⟩ rfl)
      exact same.symm.trans (ih prev)
  exact (fixed _ i.isLt).trans (fixed _ j.isLt).symm

/-- Every constant chain of port colors extends by two periodic helper colors
per site. Conversely every legal coloring of the helpers fixes all ports. -/
theorem chain_iff_constant {d : Nat} (p : Fin d → Color) :
    (∃ u v, Chain p u v) ↔ ∀ i j, p i = p j := by
  constructor
  · rintro ⟨u,v,ok⟩
    exact chain_ports_equal ok
  · intro same
    refine ⟨fun i => next (p i), fun i => other (p i), ?_⟩
    intro i j _
    rw [←same i j]
    exact fill _

#print axioms M5.Diamond.extend
#print axioms M5.Diamond.force
#print axioms ports_equal
#print axioms fill
#print axioms exists_diamond_iff
#print axioms chain_ports_equal
#print axioms chain_iff_constant


end M5.HardColors

import TestPair
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {k b n : Nat} {u v : Word} {E : Writer b} {out : Report b} {c : Rat → Bool → Rat}

def Cheap (k : Nat) (E : Writer b) (out : Report b) (c : Rat → Bool → Rat) (u : Word) :=
  ∀ j, j<3*k → 3*scored k E out c u j < (↑((96:Nat)^j) : Rat)

theorem agree_up_to (p : 0<k) (f : 3*k≤12) (a : Legal 8 u) (d : Legal 8 v) (l : u.length=v.length)
    (eq : atW E u=atW E v) (s : Separating c) (x : Cheap k E out c u)
    (y : Cheap k E out c v) (n : Nat) (g : n≤3*k) :
    ∀ i, i<n → (track (hard k) u).testBit i=(track (hard k) v).testBit i := by
  induction n with
  | zero => intro i h;omega
  | succ n ih =>
    intro i h
    have q := ih (by omega)
    by_cases z : i=n
    · subst i
      apply Decidable.byContradiction
      intro e
      have x1 := x n (by omega)
      have y1 := y n (by omega)
      have t := differing p a d l eq out s (by omega : n<3*k) e
      have r := Rat.natCast_lt_natCast.mpr (common_law p a d (by omega : n≤3*k) (by omega) q)
      rw [Rat.natCast_mul,Rat.natCast_mul 3] at r
      grind
    · exact q i (by omega)

theorem one_cheap (p : 0<k) (f : 3*k≤12) (a : Legal 8 u) (d : Legal 8 v)
    (l : u.length=k) (r : v.length=k)
    (eq : atW E u=atW E v) (s : Separating c) (x : Cheap k E out c u)
    (y : Cheap k E out c v) : u=v := by
  have z := agree_up_to p f a d (l.trans r.symm) eq s x y (3*k) (Nat.le_refl _)
  have t := three_spaced p
  exact spaced_injection t a d (l.trans r.symm) (Nat.le_of_eq l)
    (eq_bits (legal_shift t.positive t.bound a) (legal_shift t.positive t.bound d) z)

theorem cheap_count (p : 0<k) (f : 3*k≤12) (ad : Limit k E n) (out : Report b) (s : Separating c) :
    total (8^k) (fun i => hit (Cheap k E out c (digits 8 k i))) ≤ ball b n := by
  apply ball_count (initial b) (fun i => atW E (digits 8 k i)) _ (Nat.le_refl _)
  · intro i j a d e f' n' h t
    omega
  · intro i j l r a d eq
    have u := digits_ok (by decide :0<8) i k
    have v := digits_ok (by decide :0<8) j k
    exact digits_diff (by decide) l r (one_cheap p f u.1 v.1 u.2 v.2 eq s a d)
  · intro i _ _
    obtain ⟨a,t⟩ := digits_ok (by decide :0<8) i k
    have z := Nat.le_trans (cost_dominates E [] (digits 8 k i)) (ad _ a t)
    rw [List.append_nil,atW] at z
    rw [weighted_dist,Nat.one_pow,Nat.one_mul,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Nine

#print axioms Nine.agree_up_to
#print axioms Nine.one_cheap
#print axioms Nine.cheap_count

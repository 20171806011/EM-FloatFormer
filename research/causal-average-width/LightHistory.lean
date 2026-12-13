import AtDisagreement
namespace Window
open Rolling Bridge Beacon

variable {k b : Nat} {u v : Word} {E : Encoder b} {out : Report b} {c : Rat → Bool → Rat}

def Light (k : Nat) (E : Encoder b) (out : Report b) (c : Rat → Bool → Rat) (u : Word) :=
  ∀ j, j<3*k → 2*hitTime k E out c u j < (↑((36:Nat)^j) : Rat)

theorem light_bits (p : 0<k) (a : Legal 8 u) (d : Legal 8 v) (l : u.length=v.length)
    (eq : run E u=run E v) (s : Separating c) (x : Light k E out c u)
    (y : Light k E out c v) (n : Nat) (g : n≤3*k) :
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
      have t := disagree p a d l eq out s (by omega : n<3*k) q e
      grind
    · exact q i (by omega)

theorem one_light (p : 0<k) (a : Legal 8 u) (d : Legal 8 v) (l : u.length=k) (r : v.length=k)
    (eq : run E u=run E v) (s : Separating c) (x : Light k E out c u)
    (y : Light k E out c v) : u=v := by
  have z := light_bits p a d (l.trans r.symm) eq s x y (3*k) (Nat.le_refl _)
  have t := three_spaced p
  exact spaced_injection t a d (l.trans r.symm) (Nat.le_of_eq l)
    (eq_bits (legal_shift t.positive t.bound a) (legal_shift t.positive t.bound d) z)

end Window

#print axioms Window.light_bits
#print axioms Window.one_light

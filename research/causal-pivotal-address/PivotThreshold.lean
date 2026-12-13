import PivotUpper
namespace Pivotal

theorem low_grid {G : Game} {s r a q : Nat}
    (p : G.H>0) (e : G.N=(2^s)^r) (n : G.m+1=2^r) (k : G.m+1=8*a)
    (wide : 4*G.m≤s) (rows : G.A=low (2^s) r)
    (u : 32*G.m*sigma G.H (fun h => (G.bad h).toNat) ≤ G.H) :
    feasible G (2^(G.m+q*s)) ↔ r≤q := by
  constructor
  · intro f
    have h := low_bits p e n k rows u f
    apply Nat.le_of_not_gt
    intro d
    have l := Nat.mul_le_mul_left s (show q+1≤r from d)
    rw [Nat.mul_succ,Nat.mul_comm s q] at l
    omega
  · exact low_suffices e

theorem high_grid {G : Game} {s r a q : Nat}
    (p : G.H>0) (e : G.N=(2^s)^G.m) (n : G.m+1=2^r) (k : G.m+1=8*a)
    (wide : 4*G.m≤s) (rows : G.A=digit (2^s))
    (u : 32*G.m*sigma G.H (fun h => (G.bad h).toNat) ≤ G.H) :
    feasible G (2^(G.m+q*s)) ↔ 7*a≤q := by
  constructor
  · intro f
    have h := high_bits p e n k rows u f
    have t : r<2^r := Nat.lt_two_pow_self
    apply Nat.le_of_not_gt
    intro d
    have l := Nat.mul_le_mul_left s (show q+1≤7*a from d)
    rw [Nat.mul_succ,Nat.mul_comm s q] at l
    omega
  · exact high_suffices k rows

theorem both_grids {G F : Game} {s r a q : Nat}
    (p : G.H>0) (p' : F.H>0) (e : G.N=(2^s)^r) (e' : F.N=(2^s)^F.m)
    (common : G.m=F.m) (n : G.m+1=2^r) (k : G.m+1=8*a) (wide : 4*G.m≤s)
    (rows : G.A=low (2^s) r) (cols : F.A=digit (2^s))
    (u : 32*G.m*sigma G.H (fun h => (G.bad h).toNat) ≤ G.H)
    (u' : 32*F.m*sigma F.H (fun h => (F.bad h).toNat) ≤ F.H) :
    (feasible G (2^(G.m+q*s)) ↔ r≤q) ∧ (feasible F (2^(G.m+q*s)) ↔ 7*a≤q) := by
  refine ⟨low_grid p e n k wide rows u,?_⟩
  rw [common]
  exact high_grid p' e' (common ▸ n) (common ▸ k) (common ▸ wide) cols u'

end Pivotal

#print axioms Pivotal.low_grid
#print axioms Pivotal.high_grid
#print axioms Pivotal.both_grids

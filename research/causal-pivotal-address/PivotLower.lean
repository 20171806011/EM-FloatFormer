import PivotCount
namespace Pivotal

theorem price_bound {H N m bad t M L R : Nat}
    (p : H>0) (n : N>0) (u : R>0)
    (s : 32*m*bad ≤ H) (l : 8*t+R≤7*m)
    (h : H*(N*(19*m))≤H*(N*(m*12))+8*((N*m)*bad+H*(N*t+m*(M*L)))) :
    R*N < 16*m*(M*L) := by
  apply Decidable.byContradiction
  intro e
  have z := Nat.mul_le_mul_left N s
  have k := Nat.mul_le_mul_left (H*N) l
  have y := Nat.mul_le_mul_left H (Nat.le_of_not_gt e)
  have j := Nat.mul_le_mul_left (H*N) (show 1≤R from u)
  have w := Nat.mul_pos p n
  grind

theorem price_necessary {G : Game} {M t L R : Nat}
    (p : G.H>0) (n : G.N>0) (u : R>0)
    (s : 32*G.m*sigma G.H (fun h => (G.bad h).toNat) ≤ G.H)
    (l : 8*t+R≤7*G.m) (c : Sparse G.N G.m (t+1) L G.A)
    (f : feasible G M) : R*G.N < 16*G.m*(M*L) := by
  obtain ⟨P,fp,_,a⟩ := f
  exact price_bound p n u s l (Nat.le_trans a (audit_cap fp c))

theorem pow_lt_pow_inv {a b : Nat} (e : 2^a<2^b) : a<b := by
  apply Decidable.byContradiction
  intro h
  exact Nat.not_le_of_lt e (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))

theorem low_bits {G : Game} {s r a b : Nat}
    (p : G.H>0) (e : G.N=(2^s)^r) (n : G.m+1=2^r) (k : G.m+1=8*a)
    (rows : G.A=low (2^s) r)
    (u : 32*G.m*sigma G.H (fun h => (G.bad h).toNat) ≤ G.H)
    (f : feasible G (2^b)) : s*r < b+4 := by
  have c : Sparse G.N G.m (6*a-1+1) 1 G.A := by
    rw [e,rows];apply low_sparse (Nat.pow_pos (by decide)) n;omega
  have l := price_necessary (R:=G.m) p (by rw [e];exact Nat.pow_pos (Nat.pow_pos (by decide)))
    (by omega) u (by omega) c f
  rw [Nat.mul_one,Nat.mul_comm 16,Nat.mul_assoc,e,←Nat.pow_mul] at l
  apply pow_lt_pow_inv
  rw [Nat.add_comm,Nat.pow_add]
  exact Nat.lt_of_mul_lt_mul_left l

theorem high_bits {G : Game} {s r a b : Nat}
    (p : G.H>0) (e : G.N=(2^s)^G.m) (n : G.m+1=2^r) (k : G.m+1=8*a)
    (rows : G.A=digit (2^s))
    (u : 32*G.m*sigma G.H (fun h => (G.bad h).toNat) ≤ G.H)
    (f : feasible G (2^b)) : s*(7*a) < b+G.m+r+4 := by
  have c : Sparse G.N G.m (7*a-1+1) (2^G.m*(2^s)^(G.m-7*a)) G.A := by
    rw [e,rows,show 7*a-1+1=7*a by omega]
    apply high_sparse (Nat.pow_pos (by decide));omega
  have l := price_necessary (R:=1) p (by rw [e];exact Nat.pow_pos (Nat.pow_pos (by decide)))
    (by decide) u (by omega) c f
  rw [Nat.one_mul,e] at l
  have q := Nat.le_of_lt (show G.m<2^r by omega)
  have w := Nat.lt_of_lt_of_le l (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 q))
  have t : (2^s)^G.m = (2^s)^(G.m-7*a)*2^(s*(7*a)) := by
    rw [Nat.pow_mul,←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  rw [t] at w
  apply pow_lt_pow_inv
  apply Nat.lt_of_mul_lt_mul_left (a:=(2^s)^(G.m-7*a))
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,show 2^4=16 by decide]
  exact Nat.lt_of_lt_of_eq w (by ac_rfl)

end Pivotal

#print axioms Pivotal.price_bound
#print axioms Pivotal.price_necessary
#print axioms Pivotal.pow_lt_pow_inv
#print axioms Pivotal.low_bits
#print axioms Pivotal.high_bits

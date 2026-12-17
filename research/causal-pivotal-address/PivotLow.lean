import PivotHigh
namespace Pivotal

def parityRows (d : Nat) : Nat → Table
  | 0,_,_ => 0
  | r+1,x,i => (if i%2=0 then 0 else x%d) ^^^ parityRows d r (x/d) (i/2)

def low (d r : Nat) (x i : Nat) := parityRows d r x (i+1)

theorem xcancel (x y k : Nat) : (x ^^^ k=y ^^^ k) ↔ x=y := by
  constructor
  · intro e
    have w := congrArg (fun n => n ^^^ k) e
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using w
  · intro e;rw [e]

theorem xcLeft (x y k : Nat) : (k ^^^ x=k ^^^ y) ↔ x=y := by
  rw [Nat.xor_comm k x,Nat.xor_comm k y,xcancel]

theorem pair_sum (d r x y i : Nat) :
    sigma 2 (fun j => matchBit (parityRows d (r+1) x (2*i+j)) (parityRows d (r+1) y (2*i+j))) =
    matchBit (parityRows d r (x/d) i) (parityRows d r (y/d) i) +
    matchBit (x%d ^^^ parityRows d r (x/d) i) (y%d ^^^ parityRows d r (y/d) i) := by
  simp only [sigma,parityRows,Nat.mul_add_mod,Nat.mul_add_div (by decide : 0<2),
    Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mod_eq_of_lt (by decide : 1<2),
    Nat.div_eq_of_lt (by decide : 1<2),Nat.add_zero,Nat.zero_add,
    ite_true,ite_eq_right (by decide : (1:Nat)≠0),Nat.zero_xor]

theorem two_rows {d r x y : Nat} (p : 0<d) (a : x<d^r) (b : y<d^r) (n : x≠y) :
    2*hits (2^r) (parityRows d r x) (parityRows d r y) ≤ 2^r := by
  induction r generalizing x y with
  | zero => simp at a b;omega
  | succ r ih =>
    rw [hits,Nat.pow_succ',rectangle]
    simp only [pair_sum]
    by_cases q : x%d=y%d
    · have t : x/d≠y/d := by
        intro z
        have w := Nat.mod_add_div x d
        rw [q,z,Nat.mod_add_div] at w;omega
      have v := ih ((Nat.div_lt_iff_lt_mul p).mpr (by rw [←Nat.pow_succ];exact a))
        ((Nat.div_lt_iff_lt_mul p).mpr (by rw [←Nat.pow_succ];exact b)) t
      simp only [q,matchBit,xcLeft,unionSum]
      unfold hits matchBit at v
      omega
    · have u (i : Nat) (_ : i<2^r) :
          matchBit (parityRows d r (x/d) i) (parityRows d r (y/d) i) +
          matchBit (x%d ^^^ parityRows d r (x/d) i) (y%d ^^^ parityRows d r (y/d) i) ≤ 1 := by
        unfold matchBit;split
        · rename_i e;rw [e,ite_eq_right (fun s => q ((xcancel _ _ _).mp s))];decide
        · split <;> decide
      have := mono u
      rw [constant,Nat.mul_one] at this
      omega

theorem low_sparse {d r m T : Nat} (p : 0<d) (a : m+1=2^r)
    (l : 3*m+1<4*T) : Sparse (d^r) m T 1 (low d r) := by
  apply one_list l
  intro x y hx hy ne
  have z := two_rows p hx hy ne
  rw [←a,hits,leading] at z
  unfold hits low
  omega

end Pivotal

#print axioms Pivotal.xcancel
#print axioms Pivotal.xcLeft
#print axioms Pivotal.pair_sum
#print axioms Pivotal.two_rows
#print axioms Pivotal.low_sparse

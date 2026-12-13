import PivotThreshold
namespace Pivotal

def Full (G : Game) (M : Nat) := ∃ P, fits G P M ∧
  ∀ x h i, x<G.N → h<G.H → i<G.m →
  P.report (P.tag x h) i=chance (baseline G x h i) ∧
  changes G x h i (P.cite (P.tag x h) i)=true

def Rich (G : Game) := ∃ idx : Nat → Nat → Nat, ∀ x w, x<G.N → w<2^G.m →
  idx x w<G.H ∧ G.bad (idx x w)=false ∧ G.word x (idx x w)=w

def Separated (G : Game) := ∀ x y, x<G.N → y<G.N →
  (∀ i, i<G.m → G.A x i=G.A y i) → x=y

theorem inj_size {N M : Nat} (f : Nat → Nat) (range : ∀ i, i<N → f i<M)
    (inj : ∀ i j, i<N → j<N → f i=f j → i=j) : N≤M := by
  have col (z : Nat) (_ : z<M) : sigma N (fun i => matchBit (f i) z) ≤ 1 := by
    apply atMostOne
    · intro i _;unfold matchBit;split <;> decide
    · intro i j a b p q
      apply inj i j a b
      unfold matchBit at p q;split at p <;> split at q <;> omega
  have row (i : Nat) (l : i<N) : 1 ≤ sigma M (fun z => matchBit (f i) z) := by
    have z := item (range _ l) (fun z => matchBit (f i) z)
    simpa only [matchBit,ite_true] using z
  have s := mono row
  have t := mono col
  rw [constant,Nat.mul_one,exchange] at s
  rw [constant,Nat.mul_one] at t
  exact Nat.le_trans s t

theorem implied_address (G : Game) (x h i : Nat) (s : Site) (clean : G.bad h=false)
    (c : changes G x h i s=true) : G.A x i=guess s := by
  cases s with
  | pay j a => simp only [guess];simp [changes] at c;exact c.2
  | sel _ => simp [changes,clean] at c

theorem distinct_price {a b : Bool} (h : chance a=chance b) : a=b := by
  cases a <;> cases b <;> revert h <;> decide +kernel

theorem word_decode {m w v : Nat} (x : w<2^m) (y : v<2^m)
    (e : ∀ i, i<m → chance (w.testBit i) = chance (v.testBit i)) : w=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i<m
  · exact distinct_price (e i z)
  · have t := Nat.pow_le_pow_right (show 0<2 by decide) (Nat.le_of_not_gt z)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x t),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y t)]

theorem factored_size {N W M : Nat} (p : 0<W) (f : Nat → Nat → Nat)
    (r : ∀ x w, x<N → w<W → f x w<M)
    (e : ∀ x w y v, x<N → w<W → y<N → v<W → f x w=f y v → x=y ∧ w=v) :
    W*N ≤ M := by
  let a := fun t => f (t/W) (t%W)
  have d (t : Nat) (l : t<W*N) : t/W<N := by
    rw [Nat.div_lt_iff_lt_mul p,Nat.mul_comm];exact l
  apply inj_size a
  · intro i l;exact r _ _ (d i l) (Nat.mod_lt i p)
  · intro i j l m z
    obtain ⟨v,w⟩ := e _ _ _ _ (d i l) (Nat.mod_lt i p) (d j m) (Nat.mod_lt j p) z
    have q := Nat.mod_add_div i W
    rw [v,w,Nat.mod_add_div] at q;omega

end Pivotal

#print axioms Pivotal.inj_size
#print axioms Pivotal.implied_address
#print axioms Pivotal.distinct_price
#print axioms Pivotal.word_decode
#print axioms Pivotal.factored_size

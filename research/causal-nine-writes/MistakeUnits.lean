import StoredProxy
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {w v : Word} {a : Nat}

def metric (sq : Bool) := if sq then se else ae
def unitsPer (sq : Bool) : Rat := if sq then 1024 else 64
def halfUnit (sq : Bool) := if sq then 1 else 2
def cutMark (sq : Bool) (w : Word) (a : Nat) :=
  if sharedCell w a then halfUnit sq else 0

def upperBits (a r : Nat) :=
  ((a.testBit 1) ^^ (r.testBit 1)).toNat + ((a.testBit 2) ^^ (r.testBit 2)).toNat

def actualDiff (a r n : Nat) := ((three 4 a).testBit n ^^ (three 4 r).testBit n)

def chargeTick (sq : Bool) (w : Word) (a n : Nat) :=
  if n=0 then cutMark sq w a else 4 * (actualDiff a (rep w a) n).toNat

def invoice (sq : Bool) (w : Word) (a : Nat) :=
  cutMark sq w a + 4*upperBits a (rep w a)

theorem rate_tick (sq x y : Bool) :
    unitsPer sq * metric sq (prob y) x= (↑(4*(x ^^ y).toNat:Nat):Rat) := by
  cases sq <;> cases x <;> cases y <;> decide +kernel

theorem midpoint_tick (sq x : Bool) :
    unitsPer sq*metric sq (1/8) x=(↑(halfUnit sq):Rat) := by
  cases sq <;> cases x <;> decide +kernel

theorem difference (h : Legal 8 w) (l : w.length=3) (s : a<8) (c : Legal 8 v)
    (q : v.length<12) :
    (lowX 4 (v++a::w) ^^ lowX 4 (v++rep w a::w)) = actualDiff a (rep w a) v.length := by
  have z := exposed (k:=4) (by decide) (u:=a::w) (v:=rep w a::w)
    ⟨h,s⟩ ⟨h,(last_facts l s).2.2.1⟩ c q
  unfold lowX
  rw [z,track,track]
  simp only [hard,shift,Nat.testBit_xor,actualDiff]
  cases (turn (3*4) (track (shift (3*4) (three 4)) w)).testBit v.length <;>
    cases (three 4 a).testBit v.length <;> cases (three 4 (rep w a)).testBit v.length <;> rfl

theorem diff_sum : ∀ i j : Fin 8,
    total 12 (fun n => if n=0 then 0 else 4 * (actualDiff i.val j.val n).toNat) =
      4*upperBits i.val j.val := by decide +kernel

theorem invoice_sum (sq : Bool) (h : w.length=3) (s : a<8) :
    total 12 (chargeTick sq w a)=invoice sq w a := by
  have add (j : Nat) (_ : j<12) :
      chargeTick sq w a j = (if j=0 then cutMark sq w a else 0) +
          (if j=0 then 0 else 4*(actualDiff a (rep w a) j).toNat) := by
    by_cases t : j=0 <;> simp [chargeTick,t]
  have single (n : Nat) : total (n+1) (fun j => if j=0 then cutMark sq w a else 0)=cutMark sq w a := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total,ih,ite_eq_right (by omega),Nat.add_zero]
  rw [eq_sum add,sum_add,single 11,diff_sum ⟨a,s⟩ ⟨rep w a,(last_facts h s).2.2.1⟩]
  rfl

end Nine

#print axioms Nine.rate_tick
#print axioms Nine.midpoint_tick
#print axioms Nine.difference
#print axioms Nine.diff_sum
#print axioms Nine.invoice_sum

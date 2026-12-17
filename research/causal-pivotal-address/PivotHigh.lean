import PivotLists
namespace Pivotal

def digit (d : Nat) : Table
  | x,0 => x%d
  | x,i+1 => digit d (x/d) i

theorem kept_digit (d x q i : Nat) (l : i<q) :
    digit d (x%d^q) i = digit d x i := by
  induction i generalizing x q with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [digit,digit,Nat.pow_succ',Nat.mod_mod_of_dvd x (Nat.dvd_mul_right _ _)]
  | succ i ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [digit,digit,Nat.pow_succ',Nat.mod_mul_right_div_self]
      apply ih;omega

theorem tail_hits {d j : Nat} (p : 0<d) (l : j<d) (m x : Nat) (g : Answers) :
    hits (m+1) (digit d (d*x+j)) g =
    matchBit j (g 0)+hits m (digit d x) (fun i => g (i+1)) := by
  rw [hits,leading,hits]
  simp only [digit,Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.mul_add_div p,
    Nat.div_eq_of_lt l,Nat.add_zero]

theorem single_exp (d v : Nat) : sigma d (fun j => d^matchBit j v)≤2*d := by
  have z : sigma d (fun j => matchBit j v)≤1 := by
    apply atMostOne
    · intro j _;unfold matchBit;split <;> decide
    · intro i j _ _ hi hj
      unfold matchBit at hi hj
      split at hi <;> split at hj <;> omega
  have h (j : Nat) (_ : j<d) : d^matchBit j v ≤ 1+d*matchBit j v := by
    unfold matchBit;split <;> simp
  have b := mono h
  rw [unionSum,constant,linear] at b
  have := Nat.mul_le_mul_left d z
  omega

theorem exp_total {d : Nat} (p : 0<d) (m : Nat) (g : Answers) :
    sigma (d^m) (fun x => d^hits m (digit d x) g) ≤ (2*d)^m := by
  induction m generalizing g with
  | zero => simp [sigma,hits]
  | succ m ih =>
    let k := fun i => g (i+1)
    have a (x : Nat) (_ : x<d^m) :
        sigma d (fun j => d^hits (m+1) (digit d (d*x+j)) g) ≤ 2*d * d^hits m (digit d x) k := by
      have e (j : Nat) (l : j<d) :
          d^hits (m+1) (digit d (d*x+j)) g =
          d^hits m (digit d x) k * d^matchBit j (g 0) := by
        rw [tail_hits p l,Nat.pow_add,Nat.mul_comm]
      rw [same e,linear,Nat.mul_comm (2*d)]
      exact Nat.mul_le_mul_left _ (single_exp _ _)
    rw [Nat.pow_succ',rectangle,Nat.pow_succ']
    have t := mono a
    rw [linear] at t
    exact Nat.le_trans t (Nat.mul_le_mul_left _ (ih k))

theorem high_sparse {m T d : Nat} (p : 0<d) (l : T≤m) :
    Sparse (d^m) m T (2^m*d^(m-T)) (digit d) := by
  intro g
  have e (x : Nat) (_ : x<d^m) : d^T * near m T (digit d x) g ≤ d^hits m (digit d x) g := by
    unfold near;split
    · rw [Nat.mul_one];apply Nat.pow_le_pow_right p;assumption
    · simp
  have z := Nat.le_trans (mono e) (exp_total p m g)
  rw [linear,Nat.mul_pow] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos p (n:=T))
  rw [←Nat.mul_assoc,Nat.mul_comm (d^T) (2^m),Nat.mul_assoc,←Nat.pow_add,
    Nat.add_sub_of_le l]
  exact z

end Pivotal

#print axioms Pivotal.kept_digit
#print axioms Pivotal.tail_hits
#print axioms Pivotal.single_exp
#print axioms Pivotal.exp_total
#print axioms Pivotal.high_sparse

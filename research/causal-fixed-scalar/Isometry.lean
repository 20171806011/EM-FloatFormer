import Transit
namespace Beacon
open Rolling

variable {d n t x y : Nat} {A B : Rule}

def label (A : Rule) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => 2 * label A t (A x 0) + x%2

def Coding (A : Rule) (n : Nat) :=
  (∀ x, label A n x<2^n) ∧
  (∀ x y, x<2^n → y<2^n → label A n x=label A n y → x=y) ∧
  (∀ u, u<2^n → ∃ x, x<2^n ∧ label A n x=u)

theorem label_bound (A : Rule) (n x : Nat) : label A n x<2^n := by
  induction n generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have z := ih (A x 0)
    rw [label,Nat.pow_succ]
    omega

theorem label_at (A : Rule) (x : Nat) (h : t<n) :
    (label A n x).testBit t=(zeros A t x).testBit 0 := by
  induction n generalizing x t with
  | zero => omega
  | succ n ih =>
    rw [label]
    cases t with
    | zero =>
      rw [zeros,Nat.testBit_zero,Nat.testBit_zero,Nat.mul_add_mod_self_left,Nat.mod_mod]
    | succ t =>
      rw [Nat.testBit_succ,show (2*label A n (A x 0)+x%2)/2=label A n (A x 0) by omega,
        ih _ (by omega),zeros_right]

theorem same_label (p : 0<d) (A : Rule) (e : label A n x=label A n y) : Agree d A n x y := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    rw [label,label] at e
    exact ⟨by rw [Nat.testBit_zero,Nat.testBit_zero,show x%2=y%2 by omega],
      0,p,ih (by omega)⟩

theorem code_full (p : 0<d) (scan : Scans d A n) : Coding A n := by
  have h (x y : Nat) (u : x<2^n) (v : y<2^n) (e : label A n x=label A n y) : x=y :=
    scan x y u v (same_label p A e)
  refine ⟨label_bound A n,h,?_⟩
  intro u l
  apply Classical.byContradiction
  intro f
  have m : Marks (2^n) (2^n) (label A n) := by
    refine ⟨fun i _ => label_bound _ _ i,?_⟩
    intro i j a b eq
    exact (Nat.ne_of_lt a) (h i j (by omega) b eq)
  exact pigeon (extend m l (fun i b z => f ⟨i,b,z.symm⟩))

theorem period_bit (p : Period A n) (pn : 0<n) (A0 : Nat) (x : Nat) :
    (zeros A A0 x).testBit 0=(label A n x).testBit (A0%n) := by
  rw [label_at A x (Nat.mod_lt _ pn)]
  induction A0 using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : t<n
    · rw [Nat.mod_eq_of_lt l]
    · have k := ih (t-n) (by omega)
      have f : (t-n)%n=t%n := by
        have c := Nat.add_mod_right (t-n) n
        rw [show t-n+n=t by omega] at c
        exact c.symm
      rw [←f,←k]
      have g := add_zeros A x (t-n) n
      rw [show t-n+n=t by omega] at g
      rw [g,p _]

theorem discrepancy (p : 0<d) (pn : 0<n) (lin : Linear d A) (per : Period A n)
    (x y : Nat) {w : Word} (l : Legal d w) :
    ((through A x w).testBit 0 ^^ (through A y w).testBit 0) =
    ((label A n x).testBit (w.length%n) ^^ (label A n y).testBit (w.length%n)) := by
  rw [←Nat.testBit_xor,common_word lin _ _ l,←common_zeros p lin,
    Nat.testBit_xor,period_bit per pn,period_bit per pn]

def gap (x y : Nat) : Rat :=
  if forecast x≤forecast y then forecast y-forecast x else forecast x-forecast y

theorem dichotomy (x y : Nat) :
    gap x y = if (x.testBit 0 ^^ y.testBit 0) then 1/4 else 0 := by
  unfold gap forecast
  cases x.testBit 0 <;> cases y.testBit 0 <;> simp <;> grind

theorem pairwise (p : 0<d) (pn : 0<n) (la : Linear d A) (lb : Linear d B)
    (pa : Period A n) (pb : Period B n) (x y u v : Nat)
    (xu : label A n x=label B n u) (yv : label A n y=label B n v)
    {w z : Word} (l : Legal d w) (h : Legal d z) (len : w.length=z.length) :
    gap (through A x w) (through A y w) = gap (through B u z) (through B v z) := by
  rw [dichotomy,dichotomy,discrepancy p pn la pa _ _ l,
    discrepancy p pn lb pb _ _ h,len,xu,yv]

end Beacon

#print axioms Beacon.label_bound
#print axioms Beacon.label_at
#print axioms Beacon.same_label
#print axioms Beacon.code_full
#print axioms Beacon.period_bit
#print axioms Beacon.discrepancy
#print axioms Beacon.dichotomy
#print axioms Beacon.pairwise

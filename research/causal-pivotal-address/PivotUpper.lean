import PivotLower
namespace Pivotal

def writer (G : Game) (U : Nat) : Policy where
  tag x h := 2^G.m*(x%U)+G.word x h%2^G.m
  report z i := chance ((z%2^G.m).testBit i)
  cite z i := .pay i (G.A (z/2^G.m) i)

theorem writer_fits (G : Game) {U : Nat} (p : 0<U) :
    fits G (writer G U) (2^G.m*U) := by
  intro x h _ _
  have a := Nat.mod_lt (G.word x h) (Nat.pow_pos (by decide : 0<2) (n:=G.m))
  have q := Nat.mul_le_mul_left (2^G.m) (show x%U+1≤U from Nat.mod_lt x p)
  rw [Nat.mul_succ] at q
  simp only [writer];omega

theorem writer_zero (G : Game) (U : Nat) : risk G (writer G U)=0 := by
  apply calibrated
  intro x h i _ _ l
  simp only [writer,Nat.mul_add_mod,Nat.mod_mod]
  simp only [Nat.testBit_mod_two_pow,
    decide_eq_true l,Bool.true_and,baseline]

theorem writer_score (G : Game) (U x h i : Nat) :
    score G x h i ((writer G U).cite ((writer G U).tag x h) i) =
    12+8*matchBit (G.A x i) (G.A (x%U) i) := by
  have p : 0<2^G.m := Nat.pow_pos (by decide)
  rw [audit]
  simp only [writer,changes,Nat.mul_add_div p,Nat.div_eq_of_lt (Nat.mod_lt _ p),
    Nat.add_zero,matchBit]
  split <;> rename_i e <;> simp [e]

theorem by_prefix {G : Game} {U T : Nat}
    (p : 0<U) (lowT : 7*G.m≤8*T) (topT : T≤G.m)
    (e : ∀ x i, x<G.N → i<T → G.A x i=G.A (x%U) i) :
    feasible G (2^G.m*U) := by
  refine ⟨writer G U,writer_fits G p,?_,?_⟩
  · rw [writer_zero,Rat.mul_zero];exact Rat.natCast_nonneg
  · have q (x h : Nat) (l : x<G.N) :
        19*G.m≤sigma G.m (fun i => score G x h i ((writer G U).cite ((writer G U).tag x h) i)) := by
      have z := hit_witness G.m (G.A x) (G.A (x%U)) topT (fun i h' => e x i l h')
      simp only [writer_score,unionSum,constant,linear]
      unfold hits at z
      omega
    have w := mono (n:=G.H) (fun h _ => mono (n:=G.N) (fun x l => q x h l))
    rw [constant,constant] at w
    exact w

theorem grid_price (m q s : Nat) : 2^(m+q*s)=2^m*(2^s)^q := by
  rw [Nat.mul_comm q,Nat.pow_add,Nat.pow_mul]

theorem low_suffices {G : Game} {s r q : Nat}
    (e : G.N=(2^s)^r) (u : r≤q) : feasible G (2^(G.m+q*s)) := by
  rw [grid_price]
  have p : 0<2^s := Nat.pow_pos (by decide)
  apply by_prefix (T:=G.m) (Nat.pow_pos p) (by omega) (by omega)
  intro x _ t _
  rw [e] at t
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right p u))]

theorem high_suffices {G : Game} {s a q : Nat}
    (k : G.m+1=8*a) (rows : G.A=digit (2^s)) (u : 7*a≤q) :
    feasible G (2^(G.m+q*s)) := by
  rw [grid_price]
  apply by_prefix (T:=7*a) (Nat.pow_pos (Nat.pow_pos (by decide))) (by omega) (by omega)
  intro x i _ l
  rw [rows,kept_digit _ _ _ _ (by omega)]

end Pivotal

#print axioms Pivotal.writer_fits
#print axioms Pivotal.writer_zero
#print axioms Pivotal.writer_score
#print axioms Pivotal.by_prefix
#print axioms Pivotal.grid_price
#print axioms Pivotal.low_suffices
#print axioms Pivotal.high_suffices

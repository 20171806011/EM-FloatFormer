import EchoPhysical
open Finset
noncomputable section
namespace Echo
open scoped Classical

abbrev Pair := Bool × Bool

def pre (y m : Pair) : Bool :=
  (y.1 && y.2) ^^ (m.1 && y.1) ^^ (m.2 && y.2) ^^ (m.1 && m.2)

def post (x m : Pair) : Bool :=
  (x.1 && x.2) ^^ (x.1 && m.2) ^^ (x.2 && m.1)

def pairDot (x y : Pair) : Bool :=
  (x.1 && y.1) ^^ (x.2 && y.2)

def pairScore (x y m : Pair) :=
  sgn (pairDot x y) * (sgn (pre y m) * sgn (post x m))

theorem pair_average (x y : Pair) :
    ∑ m, pairScore x y m = 2 := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,pairScore,pairDot,pre,post,sgn]

variable {r a c : ℕ}
abbrev Pairs (r : ℕ) := Fin r → Pair
abbrev Blocks (a r c : ℕ) := Bits a × Pairs r × Bits c

def parity (w : Bits r) : Bool := decide ((∏ i, sgn (w i)) < 0)

theorem parity_sign (w : Bits r) : sgn (parity w) = ∏ i, sgn (w i) := by
  apply unit_sign
  simp only [← prod_mul_distrib,sgn_sq,prod_const_one]

def goal (x y : Blocks a r c) (b : Bool) :=
  b ^^ partBit univ x.1 y.1 ^^ parity (fun i => pairDot (x.2.1 i) (y.2.1 i))
    ^^ partBit univ x.2.2 y.2.2

def early (x : Blocks a r c) : Bits a := x.1

def late (m : Pairs r) (first : Bits a) (y : Blocks a r c) (b : Bool) :
    Bool × Bits c :=
  (b ^^ partBit univ first y.1 ^^ parity (fun i => pre (y.2.1 i) (m i)), y.2.2)

def last (m : Pairs r) (saved : Bool × Bits c) (z : Blocks a r c) :=
  saved.1 ^^ partBit univ z.2.2 saved.2 ^^ parity (fun i => post (z.2.1 i) (m i))

def guess (m : Pairs r) (x y : Blocks a r c) (b : Bool) (z : Blocks a r c) :=
  last m (late m (early x) y b) z

theorem mask_factor (m : Pairs r) (x y : Blocks a r c) (b : Bool) :
    sgn (goal x y b) * sgn (guess m x y b x) =
      ∏ i, pairScore (x.2.1 i) (y.2.1 i) (m i) := by
  have kill (u v w : Bool) (A B C : ℝ) :
      sgn u * sgn v * A * sgn w * (sgn u * sgn v * B * sgn w * C) =
      A * (B * C) := by
    calc
      _ = (sgn u * sgn u) * (sgn v * sgn v) * (sgn w * sgn w) * (A * (B * C)) := by ring
      _ = _ := by rw [sgn_sq,sgn_sq,sgn_sq]; ring
  simp only [goal,guess,last,late,early,sgn_xor,parity_sign,pairScore,prod_mul_distrib]
  rw [kill]

theorem mask_sum (x y : Blocks a r c) (b : Bool) :
    (∑ m, sgn (goal x y b) * sgn (guess m x y b x)) = 2 ^ r := by
  simp only [mask_factor]
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Pair)
    (fun i u => pairScore (x.2.1 i) (y.2.1 i) u)]
  simp only [pair_average,prod_const,card_univ,Fintype.card_fin]

theorem mask_card (r : ℕ) : Fintype.card (Pairs r) = 4 ^ r := by
  simp only [Pairs,Pair,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin]

theorem block_card (a r c : ℕ) :
    Fintype.card (Blocks a r c) = 2 ^ (a + 2 * r + c) := by
  rw [show Fintype.card (Blocks a r c) =
      Fintype.card (Bits a) * (Fintype.card (Pairs r) * Fintype.card (Bits c)) by
      rw [← Fintype.card_prod,← Fintype.card_prod]]
  rw [mask_card]
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [pow_add,pow_add,pow_mul,mul_assoc]
  norm_num

theorem sharp_bias (a r c : ℕ) :
    2 * (Fintype.card (Blocks a r c) : ℝ) * (1 / (2 : ℝ)^r)^2 =
      (Fintype.card (Bits a) : ℝ) * Fintype.card (Bool × Bits c) := by
  rw [block_card]
  simp only [Bits,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_add,pow_add,mul_comm 2 r,pow_mul]
  field_simp

def maskedRisk (g k : ℝ) (x y : Blocks a r c) (b : Bool) (z : Blocks a r c) :=
  (∑ m, if guess m x y b z = goal x y b then 0 else if x = z then g else k) /
    (Fintype.card (Pairs r) : ℝ)

theorem diagonal_risk (g k : ℝ) (x y : Blocks a r c) (b : Bool) :
    maskedRisk g k x y b x = g * (1 - 1 / 2 ^ r) / 2 := by
  have he (m : Pairs r) : (if guess m x y b x = goal x y b then 0 else g) =
      g / 2 * (1 - sgn (goal x y b) * sgn (guess m x y b x)) := by
    cases guess m x y b x <;> cases goal x y b <;> norm_num [sgn]
  unfold maskedRisk
  simp only [ite_true,he]
  rw [← mul_sum,sum_sub_distrib,mask_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,mask_card]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [show (4 : ℝ)^r = ((2 : ℝ)^r)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
  field_simp

theorem off_risk (g k : ℝ) (hk : 0 ≤ k) (x y z : Blocks a r c)
    (b : Bool) (hne : x ≠ z) : maskedRisk g k x y b z ≤ k := by
  have h : (∑ m, if guess m x y b z = goal x y b then 0 else k) ≤
      ∑ _ : Pairs r, k := by
    apply sum_le_sum; intro m _
    split
    · exact hk
    · exact le_rfl
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at h
  unfold maskedRisk
  simp only [ite_eq_right hne]
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr h

theorem all_risk (g k : ℝ) (hk : 0 ≤ k) (hkg : k ≤ g/4) (hr : 1 ≤ r)
    (x y z : Blocks a r c) (b : Bool) :
    maskedRisk g k x y b z ≤ g * (1 - 1 / 2 ^ r) / 2 := by
  by_cases h : x = z
  · subst z; exact (diagonal_risk g k x y b).le
  apply (off_risk g k hk x y z b h).trans
  have hp : 1 / (2 : ℝ) ^ r ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hr
  have hg : 0 ≤ g := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hp hg]

end Echo

#print axioms Echo.pair_average
#print axioms Echo.parity_sign
#print axioms Echo.mask_factor
#print axioms Echo.mask_sum
#print axioms Echo.mask_card
#print axioms Echo.block_card
#print axioms Echo.sharp_bias
#print axioms Echo.diagonal_risk
#print axioms Echo.off_risk
#print axioms Echo.all_risk

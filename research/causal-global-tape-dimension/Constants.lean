import Geometry

namespace Dimension
noncomputable section

def slack (W : ℕ) : ℝ := 1/((W:ℝ)+2)
def peak (W : ℕ) : ℝ := 1-slack W
def key (W : ℕ) : ℝ := 1/((W:ℝ)+1)
def bulk (W : ℕ) (e : ℝ) := (1-e)^(horizon W+2)
def safe (W : ℕ) : ℝ := 1/((horizon W:ℝ)+(W:ℝ)+5)

structure Budget (W : ℕ) (e : ℝ) : Prop where
  size : 2≤W
  nn : 0≤e
  small : e≤1
  gap : ((W:ℝ)+2)*e < bulk W e

variable {W : ℕ} {e a b : ℝ}

theorem bernoulli (en : 0≤e) (es : e≤1) (n : ℕ) :
    1-(n:ℝ)*e ≤ (1-e)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have p := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr es)
    have t := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mul_nonneg en en)
    linarith

theorem closed_bound (sz : 2 ≤ W) (en : 0≤e) (es : e≤safe W) : Budget W e := by
  have hn : (0:ℝ) ≤ horizon W := Nat.cast_nonneg _
  have wn : (0:ℝ) ≤ W := Nat.cast_nonneg _
  have denom : 0 < (horizon W:ℝ)+W+5 := by linarith
  have l := (le_div_iff₀ denom).mp es
  have bound : e≤1 := by
    linarith [mul_nonneg en hn,mul_nonneg en wn]
  refine ⟨sz,en,bound,lt_of_lt_of_le ?_ (bernoulli en bound (horizon W+2))⟩
  rw [Nat.cast_add,Nat.cast_ofNat]
  rcases eq_or_lt_of_le en with a|a
  · rw [←a]; norm_num
  · linarith

theorem slack_pos (W : ℕ) : 0<slack W :=
  one_div_pos.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) W])

theorem key_pos (W : ℕ) : 0<key W :=
  one_div_pos.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) W])

theorem key_card (W : ℕ) : (W:ℝ)*key W < 1 := by
  unfold key
  rw [mul_one_div]
  exact (div_lt_one (by linarith [Nat.cast_nonneg (α:=ℝ) W])).mpr (by linarith)

theorem slack_eq (W : ℕ) : ((W:ℝ)+2)*slack W=1 :=
  mul_one_div_cancel (by linarith [Nat.cast_nonneg (α:=ℝ) W])

theorem peak_key (W : ℕ) : peak W * key W = slack W := by
  have eq : peak W = slack W*((W:ℝ)+1) := by unfold peak; linarith [slack_eq W]
  rw [eq,mul_assoc,show ((W:ℝ)+1)*key W=1 from
    mul_one_div_cancel (by linarith [Nat.cast_nonneg (α:=ℝ) W]),mul_one]

#print axioms bernoulli
#print axioms closed_bound
#print axioms slack_pos
#print axioms key_pos
#print axioms key_card
#print axioms slack_eq
#print axioms peak_key

namespace Budget
theorem hi (u : Budget W e) : 3/4≤peak W := by
  have sz : (2:ℝ)≤W := by exact_mod_cast u.size
  have t := mul_le_mul_of_nonneg_right sz (slack_pos W).le
  unfold peak
  linarith [slack_eq W]

theorem tiny (u : Budget W e) : e<1/4 := by
  have sz : (2:ℝ)≤W := by exact_mod_cast u.size
  have b : bulk W e≤1 := pow_le_one₀ (sub_nonneg.mpr u.small) (sub_le_self _ u.nn)
  linarith [u.gap,mul_le_mul_of_nonneg_right sz u.nn]

theorem pay (u : Budget W e) : e < slack W * bulk W e := by
  have k := mul_lt_mul_of_pos_left u.gap (slack_pos W)
  rw [←mul_assoc,mul_comm (slack W),slack_eq,one_mul] at k
  exact k

theorem matchMode (u : Budget W e) (p : peak W < a) (q : key W < b) :
    1-a*b < peak W := by
  have m : 0<peak W := by linarith [u.hi]
  have f : slack W<a*b := by
    rw [←peak_key]
    exact lt_trans (mul_lt_mul_of_pos_left q m) (mul_lt_mul_of_pos_right p (lt_trans (key_pos W) q))
  unfold peak
  linarith

theorem noCold (u : Budget W e) (p : peak W < a) (q : bulk W e ≤ b) : e<a*b := by
  have s : slack W ≤ a := by
    have high := u.hi
    unfold peak at p high
    linarith
  have k : 0≤bulk W e := pow_nonneg (sub_nonneg.mpr u.small) _
  exact lt_of_lt_of_le u.pay (mul_le_mul s q k ((slack_pos W).le.trans s))

theorem fit (u : Budget W e) (p : peak W < a) (q : peak W < b) : e<a*b :=
  lt_of_lt_of_le u.tiny (by nlinarith [u.hi])

theorem window (u : Budget W e) {p : ℕ → ℝ}
    (grow : ∀ k, (1-e)*p k ≤ p (k+1)) {n i : ℕ} (start : 1-e ≤ p n)
    (l : n≤i) (v : i≤n+horizon W+1) : bulk W e ≤ p i := by
  have climb (b : ℕ) : (1-e)^(b+1) ≤ p (n+b) := by
    induction b with
    | zero => simpa using start
    | succ b ih =>
      rw [pow_succ' _ (b+1),← Nat.add_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr u.small)) (grow _)
  have bound := pow_le_pow_of_le_one (sub_nonneg.mpr u.small) (sub_le_self 1 u.nn)
    (show i-n+1≤horizon W+2 by omega)
  have c := climb (i-n)
  rw [Nat.add_sub_of_le l] at c
  exact bound.trans c

#print axioms hi
#print axioms tiny
#print axioms pay
#print axioms matchMode
#print axioms noCold
#print axioms fit
#print axioms window
end Budget
end
end Dimension

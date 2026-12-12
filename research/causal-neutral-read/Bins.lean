import Envelope
noncomputable section
namespace Gate
variable {h z B C x : ℝ}

def cargo (h z : ℝ) (u v w : ℕ) := (u:ℝ)+v*h+w*z
def plane (h z B C : ℝ) (u v w : ℕ) :=
  C+u*(1-C)+v*(1/h-C)-B*(w*z)

theorem append_units (hp : 0 < h) (hq : h ≤ 1) (c : 3/(2*h) ≤ C)
    (l y : ℝ) (hy : h ≤ y) (g : l ≤ 1/y) (n : ℕ) :
    l+n*(1-C) ≤ 1/(y+n) := by
  induction n with
  | zero => simpa using g
  | succ n ih =>
    have d := add_large hp (x:=y+n) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hq c
    rw [Nat.cast_succ]
    rw [← add_assoc y]
    linarith only [d,ih]

theorem heavy_only (hp : 0 < h) (c : 3/(2*h) ≤ C) (n : ℕ) :
    C+((n:ℝ)+1)*(1/h-C) ≤ 1/(((n:ℝ)+1)*h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have y : h ≤ ((n:ℝ)+1)*h :=
      le_mul_of_one_le_left hp.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have d := add_large hp y le_rfl c
    rw [Nat.cast_succ,add_mul ((n:ℝ)+1) 1 h,one_mul]
    linarith only [d,ih]

theorem charged (hp : 0 < h) (hq : h ≤ 1) (c : 3/(2*h) ≤ C)
    (u v : ℕ) (n : 0 < u+v) :
    h ≤ (u:ℝ)+v*h ∧ C+u*(1-C)+v*(1/h-C) ≤ 1/((u:ℝ)+v*h) := by
  cases v with
  | zero =>
    cases u with
    | zero => omega
    | succ u =>
      have r := append_units hp hq c 1 1 hq (by norm_num) u
      simp only [Nat.cast_succ,Nat.cast_zero,zero_mul,add_zero]
      rw [add_comm (u:ℝ) 1]
      constructor
      · linarith [Nat.cast_nonneg (α:=ℝ) u]
      linarith only [r]
  | succ v =>
    have b : h ≤ ((v:ℝ)+1)*h :=
      le_mul_of_one_le_left hp.le (by linarith [Nat.cast_nonneg (α:=ℝ) v])
    have g := append_units hp hq c _ _ b (heavy_only hp c v) u
    rw [Nat.cast_succ,add_comm (u:ℝ)]
    constructor
    · linarith [Nat.cast_nonneg (α:=ℝ) u]
    linarith only [g]

theorem bin_price (l : Line h z x B C) (hp : 0 < h) (zp : 0 < z) (e : h+z=1)
    {j : ℕ} (knot : x=j*z) (u v w : ℕ) (nonempty : 0 < u+v+w) :
    plane h z B C u v w ≤ 1/cargo h z u v w := by
  unfold plane cargo
  by_cases a : 0 < u+v
  · obtain ⟨y,b⟩ := charged hp (by linarith) l.intercept u v a
    clear nonempty
    induction w with
    | zero => simpa using b
    | succ w ih =>
      have t : h ≤ (u:ℝ)+v*h+w*z :=
        y.trans (le_add_of_nonneg_right (by positivity))
      have d := add_small hp zp e t l.slope
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc ((u:ℝ)+v*h)]
      linarith only [d,ih]
  have b : u=0 := by omega
  have c : v=0 := by omega
  have m : 0 < w := by omega
  simp only [b,c,Nat.cast_zero,zero_mul,zero_add,add_zero]
  apply light_support l hp zp (by positivity)
  rw [knot]
  rcases lt_trichotomy w j with p|p|p
  · left
    have r : (w:ℝ)+1 ≤ j := by exact_mod_cast (show w+1 ≤ j by omega)
    linarith only [mul_le_mul_of_nonneg_right r zp.le]
  · exact .inr (.inl (by rw [p]))
  right;right
  have r : (j:ℝ)+1 ≤ w := by exact_mod_cast (show j+1 ≤ w by omega)
  linarith only [mul_le_mul_of_nonneg_right r zp.le]

theorem reciprocal_certificate {I : Type} [Fintype I] (l : Line h z x B C)
    (hp : 0 < h) (zp : 0 < z) (e : h+z=1)
    {j : ℕ} (knot : x=j*z) (u v w : I → ℕ) (nonempty : ∀ i, 0 < u i+v i+w i) :
    (Fintype.card I:ℝ)*C+(∑ i,u i : ℕ)*(1-C)+(∑ i,v i : ℕ)*(1/h-C)-B*((∑ i,w i : ℕ)*z)
    ≤ ∑ i,1/cargo h z (u i) (v i) (w i) := by
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    bin_price l hp zp e knot (u i) (v i) (w i) (nonempty i)
  simpa only [plane,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_sum] using b

end Gate
end

#print axioms Gate.append_units
#print axioms Gate.heavy_only
#print axioms Gate.charged
#print axioms Gate.bin_price
#print axioms Gate.reciprocal_certificate

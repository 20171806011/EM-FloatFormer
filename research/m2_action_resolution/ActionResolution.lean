import Std
namespace M2ActionResolution

/- Pointwise completion of the square. Here x is the response-slope
   displacement, z is the intercept displacement, t is a query, m is its
   group mean. Integer score arithmetic; the corresponding real identity
   is used in the written projection proof. -/
theorem shifted_sq (x z t m : Int) :
    (z - t*x)*(z - t*x) =
     (z - m*x)*(z - m*x) + ((t - m)*x)*((t - m)*x)
       - 2*(z - m*x)*((t - m)*x) := by
  have h : z-t*x = z-m*x-(t-m)*x := by
    simp [Int.sub_mul]
    omega
  rw [h]
  -- Rename the two residuals before expanding their product.
  generalize z - m*x = A
  generalize (t-m)*x = B
  have ht : 2*A*B = A*B + A*B := by
    calc
      2*A*B = (1+1)*A*B := rfl
      _ = A*B + A*B := by simp only [Int.add_mul, Int.one_mul]
  rw [ht]
  simp only [Int.sub_mul, Int.mul_sub]
  rw [Int.mul_comm B A]
  omega

/- The exact normalized log-likelihood ratio polynomial is
   2*l = 2*u*d + d*d for |u|<=B, |d|<=1. Divisor-free integer version. -/
theorem likelihood_exponent_bound (u d B Q : Int)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hu₀ : -B ≤ u) (hu₁ : u ≤ B)
    (hd₀ : -Q ≤ d) (hd₁ : d ≤ Q) :
    2*u*d + d*d ≤ 2*B*Q + Q*Q := by
  have helper (v w : Int) (hv₀ : -B ≤ v) (hv₁ : v ≤ B)
      (hw₀ : 0 ≤ w) (hw₁ : w ≤ Q) :
      2*v*w + w*w ≤ 2*B*Q + Q*Q := by
    have h₁ := Int.mul_le_mul_of_nonneg_right hv₁ hw₀
    have h₂ := Int.mul_le_mul_of_nonneg_left hw₁ hB
    have h₃ := Int.mul_le_mul_of_nonneg_left hw₁ hw₀
    have h₄ := Int.mul_le_mul_of_nonneg_right hw₁ hQ
    simpa [Int.mul_assoc] using (show 2*(v*w)+w*w ≤ 2*(B*Q)+Q*Q by omega)
  by_cases d0 : 0 ≤ d
  · exact helper u d hu₀ hu₁ d0 hd₁
  · have h := helper (-u) (-d) (by omega) (by omega) (by omega) (by omega)
    have hneg : 2*(-u)*(-d) = 2*u*d := by
      rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rw [hneg, Int.neg_mul_neg] at h
    exact h

/- Clear denominators in the Markov-plus-volume balance. Here g is the
   guaranteed central retained mass, H=h^2, R is the comparison-weighted
   risk, and volume coefficient factors as C times budget P=N K. -/
theorem balance_after_cut (g H R C P : Int)
    (hg : 0 ≤ g) (hH : 0 ≤ H)
    (hCut : 2*R = g*H)
    (hBal : g*H ≤ R + C*P*H*H) :
    g*g ≤ 4*C*P*R ∨ H = 0 := by
  by_cases h0 : H = 0
  · exact Or.inr h0
  left
  have hp : 0 < H := by omega
  have hb : g*H ≤ (2*(C*P*H))*H := by rw [Int.mul_assoc]; omega
  have hcancel : g ≤ 2*(C*P*H) :=
    Int.le_of_mul_le_mul_right hb hp
  have hsq := Int.mul_le_mul_of_nonneg_left hcancel hg
  have hs : g*(2*(C*P*H)) = 4*C*P*R := by
    calc
      g*(2*(C*P*H)) = (2*C*P)*(g*H) := by ac_rfl
      _ = (2*C*P)*(2*R) := by rw [hCut]
      _ = 4*C*P*R := by
        calc
          (2*C*P)*(2*R) = (2*2)*C*P*R := by ac_rfl
          _ = 4*C*P*R := rfl
  rw [hs] at hsq
  exact hsq

/- Centered interval swaps only large square distances out of the
   competing set, and only small square distances into it. This is the
   pointwise input to the real equal-mass integral rearrangement. -/
def indicator (b : Bool) : Int := if b then 1 else 0

theorem centered_interval_swap (inSet inInterval : Bool) (q cutoff : Int)
    (inner : inInterval = true → q ≤ cutoff)
    (outer : inInterval = false → cutoff ≤ q) :
    0 ≤ (indicator inSet - indicator inInterval)*(q-cutoff) := by
  cases inInterval <;> cases inSet <;> simp [indicator] at * <;> omega

theorem gaussian_ratio_polynomial (u d : Int) :
    (u+d)*(u+d)-u*u = 2*u*d+d*d := by
  have h : (2:Int)*u*d = u*d+u*d := by
    calc
      (2:Int)*u*d = (1+1)*u*d := rfl
      _ = u*d+u*d := by simp only [Int.add_mul, Int.one_mul]
  rw [h]
  simp only [Int.add_mul, Int.mul_add]
  rw [Int.mul_comm d u]
  omega

#print axioms centered_interval_swap
#print axioms gaussian_ratio_polynomial
#print axioms shifted_sq
#print axioms likelihood_exponent_bound
#print axioms balance_after_cut
end M2ActionResolution

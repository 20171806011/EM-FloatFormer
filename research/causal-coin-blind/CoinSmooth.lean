import CoinBinomial

noncomputable section
namespace Needle

/-- Any bounded test of a binomial count becomes insensitive to one extra
head. The free parameter allows a quadratic rather than exponential scale. -/
theorem tangent (p : Bool) (n : ℕ) (F : ℕ → ℝ)
    (r : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (a : ℝ) :
    0 ≤ 3*((n:ℝ)+1) + a^2/4 +
        (2*a)*(3/4*((n:ℝ)+1)*(mass p n (fun i => F (i+1)) - mass p n F)) := by
  let N := n+1
  have h (i : ℕ) : (0:ℝ) ≤ (dev p N i ^ 2 + a^2/4 * 1) +
      (2*a) * (dev p N i * (F i-1/2)) := by
    have u : 0 ≤ F i * (1-F i) := mul_nonneg (r i).1 (sub_nonneg.mpr (r i).2)
    linarith only [sq_nonneg (dev p N i + a*(F i-1/2)),mul_nonneg (sq_nonneg a) u]
  have q := mass_mono p N (F := fun _ => 0)
    (G := fun i => (dev p N i ^ 2 + a^2/4 * 1) +
      (2*a) * (dev p N i * (F i-1/2))) (fun i _ => h i)
  rw [mass_const,mass_linear,mass_linear,variance,mass_const] at q
  have t := stein p n (fun i => F i-1/2)
  rw [bias] at t
  unfold N at q
  rw [t] at q
  simp only [mass,avg_sub,avg_const,Nat.cast_add,Nat.cast_one] at q ⊢
  linarith only [q]

theorem smooth {p : Bool} {n : ℕ} (F : ℕ → ℝ)
    (r : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (b : ℝ) (h : b^2 ≤ (3/4)*((n:ℝ)+1)) :
    |b * (mass p n (fun i => F (i+1)) - mass p n F)| ≤ 1 := by
  have q : 0 < (n:ℝ)+1 := by positivity
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ q
    linarith only [tangent p n F r (4*b),h]
  apply le_of_mul_le_mul_left _ q
  linarith only [tangent p n F r (-4*b),h]

theorem smooth_many {p : Bool} {n : ℕ} (F : ℕ → ℝ)
    (r : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (b : ℝ) (h : b^2 ≤ (3/4)*((n:ℝ)+1)) (i d : ℕ) :
    |b * (mass p n (fun k => F (i+d+k)) - mass p n (fun k => F (i+k)))| ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e := smooth (p := p) (fun k => F (i+d+k)) (fun k => r _) b h
    simp only [Nat.add_assoc] at e ih ⊢
    simp only [Nat.add_comm 1] at e ⊢
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp ih).1,(abs_le.mp ih).2,
      (abs_le.mp e).1,(abs_le.mp e).2]

theorem smooth_pair {p : Bool} {n i j w : ℕ} (F : ℕ → ℝ)
    (r : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (b : ℝ) (h : b^2 ≤ (3/4)*((n:ℝ)+1))
    (u : i ≤ j+w) (v : j ≤ i+w) :
    b * (mass p n (fun k => F (i+k)) - mass p n (fun k => F (j+k))) ≤ w := by
  rcases le_total i j with e|e
  · have q := (abs_le.mp (smooth_many (p := p) F r b h i (j-i))).1
    rw [Nat.add_sub_of_le e] at q
    have t : ((j-i:ℕ):ℝ) ≤ w := by exact_mod_cast (show j-i ≤ w by omega)
    linarith
  have q := (abs_le.mp (smooth_many (p := p) F r b h j (i-j))).2
  rw [Nat.add_sub_of_le e] at q
  exact q.trans (by exact_mod_cast (show i-j ≤ w by omega))

end Needle

#print axioms Needle.tangent
#print axioms Needle.smooth
#print axioms Needle.smooth_many
#print axioms Needle.smooth_pair

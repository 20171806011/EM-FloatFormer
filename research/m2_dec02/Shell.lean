import Std

/-! Algebra and finite-grid variance used in the flat-shell comparison.
All statements use arbitrary linearly ordered commutative rings; factors
6 and 12 clear denominators in the shell and variance bounds. -/
namespace M2Shell
open Lean.Grind Std
attribute [local instance] Semiring.natCast

section Algebra
variable {R : Type} [CommRing R]

def sum (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | j+1 => sum j f + f j

theorem sum_const (n : Nat) (a : R) : sum n (fun _ => a) = (n : R)*a := by
  induction n with
  | zero => simp [sum, Semiring.natCast_zero, Semiring.zero_mul]
  | succ n ih => simp only [sum, ih, Semiring.natCast_succ]; grind

theorem sum_add (n : Nat) (f g : Nat → R) :
    sum n (fun i => f i+g i) = sum n f + sum n g := by
  induction n with
  | zero => simp [sum, AddCommMonoid.zero_add]
  | succ n ih => simp only [sum, ih]; grind

theorem sum_sub (n : Nat) (f g : Nat → R) :
    sum n (fun i => f i-g i) = sum n f - sum n g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_scale (n : Nat) (a : R) (f : Nat → R) :
    sum n (fun i => a*f i) = a*sum n f := by
  induction n with
  | zero => simp [sum, Semiring.mul_zero]
  | succ n ih => simp only [sum, ih]; grind

theorem sum_indices (n : Nat) :
    2*sum n (fun i => (i : R)) = (n : R)*((n : R)-1) := by
  induction n with
  | zero => simp only [sum, Semiring.natCast_zero]; grind
  | succ n ih => simp only [sum, Semiring.natCast_succ]; grind

theorem sum_index_squares (n : Nat) :
    6*sum n (fun i => (i : R)^2) = (n : R)*((n : R)-1)*(2*(n : R)-1) := by
  induction n with
  | zero => simp only [sum, Semiring.natCast_zero]; grind
  | succ n ih => simp only [sum, Semiring.natCast_succ]; grind

/-- Double-sum variance identity about any center (absorbed into f). -/
theorem pairwise_variance (n : Nat) (f : Nat → R) :
    sum n (fun i => sum n (fun j => (f i-f j)^2)) =
    2*(n : R)*sum n (fun i => (f i)^2) - 2*(sum n f)^2 := by
  have row (i : Nat) : sum n (fun j => (f i-f j)^2) =
      (n : R)*(f i)^2-(2*f i)*sum n f+sum n (fun j => (f j)^2) := by
    have h : (fun j => (f i-f j)^2) =
        (fun j => ((f i)^2-(2*f i)*f j)+(f j)^2) := by funext j; grind
    rw [h, sum_add, sum_sub, sum_const, sum_scale]
  simp only [row]
  have mid : (fun i => 2*f i*sum n f) = (fun i => (2*sum n f)*f i) := by funext i; grind
  rw [sum_add, sum_sub, sum_scale, sum_const, mid, sum_scale]
  grind

end Algebra

section Order
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

theorem sum_mono (n : Nat) (f g : Nat → R) (h : ∀ i, i < n → f i ≤ g i) :
    sum n f ≤ sum n g := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [sum]
    grind

/-- A sorted list of distinct grid indices has pairwise separation
    at least the corresponding rank separation. -/
theorem rank_spacing (n : Nat) (q : Nat → Nat)
    (h : ∀ j, j+1 < n → q j < q (j+1))
    (i j : Nat) (hij : i ≤ j) (hj : j < n) : q i+j ≤ q j+i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hij' : i ≤ j
    · have hleft := ih hij' (by omega)
      have hright := h j hj
      omega
    · have : i = j+1 := by omega
      subst i; omega

theorem variance_transfer (k a b u v : R) (hk : 0 < k)
    (h₁ : 2*a = k*(k-1)) (h₂ : 6*b = k*(k-1)*(2*k-1))
    (hp : 2*k*b-2*a^2 ≤ 2*k*v-2*u^2) : k^3-k ≤ 12*v := by
  have hkey : 6*(2*k*b-2*a^2) = (k^3-k)*k := by
    calc
      _ = 2*k*(6*b)-3*(2*a)^2 := by grind
      _ = _ := by rw [h₂, h₁]; grind
  have hu := OrderedRing.sq_nonneg (a := u)
  by_cases h : k^3-k ≤ 12*v
  · exact h
  · have bad : 12*v < k^3-k := by grind
    have hb := OrderedRing.mul_lt_mul_of_pos_right bad hk
    have hscaled := OrderedRing.mul_le_mul_of_nonneg_left hp
      (show (0 : R) ≤ 6 by grind)
    rw [hkey] at hscaled
    grind

/-- Uniform grid lower bound, in index units: the sum of squared
    distances to ANY center is at least (n³-n)/12.  Empty and
    singleton subsets are included. -/
theorem grid_variance (n : Nat) (q : Nat → Nat) (t : R)
    (h : ∀ j, j+1 < n → q j < q (j+1)) :
    (n : R)^3-(n : R) ≤ 12*sum n (fun j => ((q j : R)-t)^2) := by
  let f : Nat → R := fun i => (q i : R)-t
  let idx : Nat → R := fun i => (i : R)
  have sorted (i j : Nat) (hij : i ≤ j) (hj : j < n) :
      (idx i-idx j)^2 ≤ (f i-f j)^2 := by
    have h0 := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ hij
    have h1 := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (rank_spacing n q h i j hij hj)
    simp only [Semiring.natCast_add] at h1
    dsimp [f, idx]
    have hp : 0 ≤ ((q j : R)-(q i : R))-((j : R)-(i : R)) := by grind
    have hp' : 0 ≤ ((q j : R)-(q i : R))+((j : R)-(i : R)) := by grind
    have := OrderedRing.mul_nonneg hp hp'
    grind
  have pairs (i j : Nat) (hi : i < n) (hj : j < n) :
      (idx i-idx j)^2 ≤ (f i-f j)^2 := by
    by_cases o : i ≤ j
    · exact sorted i j o hj
    · have := sorted j i (by omega) hi
      grind
  have hs := sum_mono n _ _ (fun i hi => sum_mono n _ _ (fun j hj => pairs i j hi hj))
  simp only [pairwise_variance] at hs
  have h0 := sum_indices (R := R) n
  have h1 := sum_index_squares (R := R) n
  have h2 := OrderedRing.sq_nonneg (a := sum n f)
  change (n : R)^3-(n : R) ≤ 12 * sum n (fun j => (f j)^2)
  dsimp [idx] at hs
  cases n with
  | zero => simp only [Semiring.natCast_zero, sum]; grind
  | succ n =>
    have hn : (0 : R) < ((n+1 : Nat) : R) := by
      have := OrderedRing.natCast_nonneg (R := R) (a := n)
      rw [Semiring.natCast_succ]
      grind
    exact variance_transfer _ _ _ _ _ hn h0 h1 hs

/-- 3x-2 ≤ x³ for x≥0, sharp at unit density x=1. -/
theorem screen_cubic (x : R) (hx : 0 ≤ x) : 3*x-2 ≤ x^3 := by
  have hp : 0 ≤ x+2 := by grind
  have := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := x-1)) hp
  grind

/-- Two individually screened states can spend at most twice the
    cube of the same scaled mass x=m/A. -/
theorem two_risks (x n n' : R) (hx : 0 ≤ x)
    (h : 2+n ≤ 3*x) (h' : 2+n' ≤ 3*x) : n+n' ≤ 2*x^3 := by
  have := screen_cubic x hx
  grind

/-- u is (m/A)^3. The compactness argument supplies an error term
err; the algebra gives (k² d³ A³-6J)u ≤ err. -/
theorem shell_margin (k d A J x m n n' err : R)
    (hm : m = A*x) (hx : 0 ≤ x) (hJ : 0 ≤ J)
    (h : 2+n ≤ 3*x) (h' : 2+n' ≤ 3*x)
    (collision : k^2*d^3*m^3 ≤ 3*J*(n+n')+err) :
    (k^2*d^3*A^3-6*J)*x^3 ≤ err := by
  have hrs := two_risks x n n' hx h h'
  have := OrderedRing.mul_le_mul_of_nonneg_left hrs hJ
  subst m
  grind

/-- S3 permits two screen discrepancies; S5 carries a grid/flatness
error. Here their contributions to S6 are kept separate. -/
theorem shell_margin_approx (k d A J x m n n' e e' err : R)
    (hm : m = A*x) (hx : 0 ≤ x) (hJ : 0 ≤ J)
    (h : 2+n ≤ 3*x+e) (h' : 2+n' ≤ 3*x+e')
    (collision : k^2*d^3*m^3 ≤ 3*J*(n+n')+err) :
    (k^2*d^3*A^3-6*J)*x^3 ≤ err+3*J*(e+e') := by
  apply shell_margin k d A J x m (n-e) (n'-e') _ hm hx hJ <;> grind

/-- Explicit positive lower density and strict margin exclude every
    collision with error below margin * xmin³, uniformly over x. -/
theorem shell_exclusion (k d A J x m n n' err xmin : R)
    (hm : m = A*x) (hxmin : 0 < xmin) (hx : xmin ≤ x) (hJ : 0 ≤ J)
    (h : 2+n ≤ 3*x) (h' : 2+n' ≤ 3*x)
    (hmargin : 6*J < k^2*d^3*A^3)
    (herr : err < (k^2*d^3*A^3-6*J)*xmin^3) :
    ¬ (k^2*d^3*m^3 ≤ 3*J*(n+n')+err) := by
  intro collision
  have xpos : 0 ≤ x := by grind
  have lhs := shell_margin k d A J x m n n' err hm xpos hJ h h' collision
  have prod : 0 ≤ x*xmin := OrderedRing.mul_nonneg xpos (Preorder.le_of_lt hxmin)
  have pos : 0 ≤ x^2+x*xmin+xmin^2 := by
    have := OrderedRing.sq_nonneg (a := x)
    have := OrderedRing.sq_nonneg (a := xmin)
    grind
  have ord := OrderedRing.mul_nonneg (show 0 ≤ x-xmin by grind) pos
  have cubes : xmin^3 ≤ x^3 := by grind
  have hw : 0 ≤ k^2*d^3*A^3-6*J := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left cubes hw
  grind


/-- Product of two points of [0,B], useful for the divided difference
of x³ on the common density range. -/
theorem bounded_product (a b B : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (aB : a ≤ B) (bB : b ≤ B) : 0 ≤ a*b ∧ a*b ≤ B^2 := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left bB ha
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right aB (show 0 ≤ B by grind)
  exact ⟨OrderedRing.mul_nonneg ha hb, by grind⟩

/-- One-sided consequence of |M-y| ≤ ξ, valid even at M=0. -/
theorem cube_discrepancy (y M B ξ : R)
    (hy : 0 ≤ y) (hM : 0 ≤ M) (yB : y ≤ B) (MB : M ≤ B)
    (hξ : 0 ≤ ξ) (hclose : y-M ≤ ξ) :
    y^3-M^3 ≤ 3*ξ*B^2 := by
  obtain ⟨ha, ha'⟩ := bounded_product y y B hy hy yB yB
  obtain ⟨hb, hb'⟩ := bounded_product y M B hy hM yB MB
  obtain ⟨hc, hc'⟩ := bounded_product M M B hM hM MB MB
  have hlow : 0 ≤ y^2+y*M+M^2 := by grind
  have hhi : y^2+y*M+M^2 ≤ 3*B^2 := by grind
  have he := OrderedRing.mul_le_mul_of_nonneg_right hclose hlow
  have hbnd := OrderedRing.mul_le_mul_of_nonneg_left hhi hξ
  grind

/-- Cleared S3--S5 comparison. K=k², M=λ μ(B_d), x=p/A,
g=λ²/P², w is the additive error of the inverse-overlap weighted
risk estimate, and e,e' are the errors in the two cleared screens.
The factor eight comes from (2dp)³. -/
theorem finite_shell_margin (K d A J x p M B ξ g w e e' n n' : R)
    (hx : 0 ≤ x) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hg : 0 ≤ g)
    (hp : p = A*x) (p0 : 0 ≤ 2*d*p) (pB : 2*d*p ≤ B)
    (M0 : 0 ≤ M) (MB : M ≤ B)
    (hξ : 0 ≤ ξ) (close : M-2*d*p ≤ ξ ∧ 2*d*p-M ≤ ξ)
    (s₁ : 2+n ≤ 3*x+e) (s₂ : 2+n' ≤ 3*x+e')
    (s₅ : K*(M^3-g*M) ≤ 24*J*(n+n')+12*w) :
    8*(K*d^3*A^3-6*J)*x^3 ≤
      12*w + K*(g*B+3*ξ*B^2) + 24*J*(e+e') := by
  have hdev := cube_discrepancy (2*d*p) M B ξ p0 M0 pB MB hξ close.2
  have hgrid := OrderedRing.mul_le_mul_of_nonneg_left MB hg
  have hpert : (2*d*p)^3 - (M^3-g*M) ≤ g*B+3*ξ*B^2 := by grind
  have hweighted := OrderedRing.mul_le_mul_of_nonneg_left hpert hK
  have hpair := two_risks x (n-e) (n'-e') hx (by grind) (by grind)
  have hcost := OrderedRing.mul_le_mul_of_nonneg_left hpair hJ
  subst p
  grind

/-- Direct quantitative exclusion. A nonnegative risk and e ≤ 1
in the first screen force 3x ≥ 1, hence 27x³ ≥ 1. The threshold
margin 8(Kd³A³-6J) must exceed 27 times the displayed error budget.
All constants are independent of the particular colliding pair. -/
theorem finite_shell_exclusion (K d A J x p M B ξ g w e e' n n' : R)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hg : 0 ≤ g)
    (hp : p = A*x) (p0 : 0 ≤ 2*d*p) (pB : 2*d*p ≤ B)
    (M0 : 0 ≤ M) (MB : M ≤ B)
    (hξ : 0 ≤ ξ) (close : M-2*d*p ≤ ξ ∧ 2*d*p-M ≤ ξ)
    (s₁ : 2+n ≤ 3*x+e) (s₂ : 2+n' ≤ 3*x+e') (hn : 0 ≤ n) (he : e ≤ 1)
    (margin : 6*J < K*d^3*A^3)
    (small : 27*(12*w+K*(g*B+3*ξ*B^2)+24*J*(e+e')) < 8*(K*d^3*A^3-6*J)) :
    ¬ (K*(M^3-g*M) ≤ 24*J*(n+n')+12*w) := by
  intro collision
  have hx : 0 ≤ x := by grind
  have hcube := screen_cubic (3*x) (show 0 ≤ 3*x by grind)
  have hlo : 1 ≤ 27*x^3 := by grind
  have gain : 0 ≤ 8*(K*d^3*A^3-6*J) := by grind
  have hlow := OrderedRing.mul_le_mul_of_nonneg_left hlo gain
  have hbound := finite_shell_margin K d A J x p M B ξ g w e e' n n'
    hx hK hJ hg hp p0 pB M0 MB hξ close s₁ s₂ collision
  grind

end Order

/-- Final rational threshold comparison. The analytic enclosure of J
    preceding this arithmetic check is in shell_certificate.py. -/
theorem rational_threshold :
    6 * ((224317133072661453965919 : Rat)/12800000000000000000000) <
      ((162130 : Rat)/100000)^2 * ((171 : Rat)/50)^3 := by decide +kernel

#print axioms bounded_product
#print axioms cube_discrepancy
#print axioms finite_shell_margin
#print axioms finite_shell_exclusion
#print axioms rational_threshold
#print axioms sum_const
#print axioms sum_add
#print axioms sum_sub
#print axioms sum_scale
#print axioms sum_indices
#print axioms sum_index_squares
#print axioms pairwise_variance
#print axioms sum_mono
#print axioms rank_spacing
#print axioms variance_transfer
#print axioms grid_variance
#print axioms screen_cubic
#print axioms two_risks
#print axioms shell_margin
#print axioms shell_margin_approx
#print axioms shell_exclusion
end M2Shell

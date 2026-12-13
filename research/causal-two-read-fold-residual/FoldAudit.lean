import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace FoldAudit

/- A side is the subset chosen among the seven +y or the seven -y branches. -/
structure Side where
  l3 : Bool
  l2 : Bool
  l1 : Bool
  c : Bool
  r1 : Bool
  r2 : Bool
  r3 : Bool
  deriving DecidableEq

instance : Finite Side := by
  let f : Side → Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
    fun a => (a.l3,a.l2,a.l1,a.c,a.r1,a.r2,a.r3)
  exact Finite.of_injective f (by rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩; simp [f])

def none7 : Side := ⟨false,false,false,false,false,false,false⟩
def two7 : Side := ⟨false,true,false,false,false,true,false⟩
def five7 : Side := ⟨true,false,true,true,true,false,true⟩
def all7 : Side := ⟨true,true,true,true,true,true,true⟩

def N (a : Side) : ℤ := a.l3.toInt + a.l2.toInt + a.l1.toInt + a.c.toInt +
  a.r1.toInt + a.r2.toInt + a.r3.toInt

def M (a : Side) : ℤ := 3*(a.r3.toInt - a.l3.toInt) + 2*(a.r2.toInt - a.l2.toInt)
  + a.r1.toInt - a.l1.toInt

def V (a : Side) : ℤ := 5*(a.l3.toInt + a.r3.toInt) - 3*(a.l1.toInt + a.r1.toInt)
  - 4*a.c.toInt

def pattern (a : Side) : Prop :=
  (N a = 0 ∧ V a = 0 ∧ a = none7) ∨
  (N a = 1 ∧ V a = -4) ∨
  (N a = 2 ∧ (V a = -6 ∨ V a = 10 ∨ (V a = 0 ∧ a = two7))) ∨
  (N a = 3 ∧ (V a = -10 ∨ V a = -4 ∨ V a = 2 ∨ V a = 6)) ∨
  (N a = 4 ∧ (V a = 10 ∨ V a = 4 ∨ V a = -2 ∨ V a = -6)) ∨
  (N a = 5 ∧ (V a = 6 ∨ V a = -10 ∨ (V a = 0 ∧ a = five7))) ∨
  (N a = 6 ∧ V a = 4) ∨
  (N a = 7 ∧ V a = 0 ∧ a = all7)

instance (a : Side) : Decidable (pattern a) := by unfold pattern; infer_instance

set_option maxHeartbeats 1800000 in
theorem centered_patterns (a : Side) (hma : M a = 0) : pattern a := by
  have h : ∀ i j k l m n o : Bool, M ⟨i,j,k,l,m,n,o⟩ = 0 →
      pattern ⟨i,j,k,l,m,n,o⟩ := by decide
  exact h a.l3 a.l2 a.l1 a.c a.r1 a.r2 a.r3 hma

def validSide (a : Side) := a = none7 ∨ a = two7 ∨ a = five7 ∨ a = all7

theorem variance_rigidity (a b : Side) (l : M a = 0) (r : M b = 0) (n : N a = N b)
    (v : V a + V b = 0) : a = b ∧ validSide a := by
  have aa := centered_patterns a l
  have bb := centered_patterns b r
  unfold pattern at aa bb
  have va : V a = 0 := by omega
  have vb : V b = 0 := by omega
  have xa : (N a = 0 ∧ a = none7) ∨ (N a = 2 ∧ a = two7) ∨
      (N a = 5 ∧ a = five7) ∨ (N a = 7 ∧ a = all7) := by
    simp only [va] at aa
    norm_num at aa
    exact aa
  have xb : (N b = 0 ∧ b = none7) ∨ (N b = 2 ∧ b = two7) ∨
      (N b = 5 ∧ b = five7) ∨ (N b = 7 ∧ b = all7) := by
    simp only [vb] at bb
    norm_num at bb
    exact bb
  unfold validSide
  clear aa bb
  rcases xa with xa|xa|xa|xa <;> rcases xb with xb|xb|xb|xb <;>
    first | exfalso; omega | simp [xa.2,xb.2]


/- Raw density, sign mass primitives and the folded pair equations. -/
def A (x : ℝ) := (1 + 3*x^2) / 2
def B (x : ℝ) := 2*x
def density (s x : ℝ) := (A x + s*B x)/2

theorem density_floor {s x : ℝ} (lo : -(3/4) ≤ s) (hi : s ≤ 3/4) :
    (1:ℝ)/16 ≤ density s x := by
  unfold density A B
  nlinarith [sq_nonneg (x + 2*s/3), mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]

theorem density_sym (s x : ℝ) : density s (-x) = density (-s) x := by
  unfold density A B
  ring

theorem density_even_part (s x : ℝ) : density s x + density s (-x) = A x := by
  unfold density A B
  ring

theorem density_unequal (x y : ℝ) (a : x < y) (b : 0 ≤ x) {s : ℝ} (hs : 0 ≤ s) :
    density s x < density s y := by
  unfold density A B
  nlinarith [mul_nonneg hs (sub_nonneg.mpr a.le)]

theorem tilt_separate {u v x y : ℝ} (hne : u ≠ v)
    (h : x + u*y = 0) (g : x + v*y = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := (mul_eq_zero.mp
    (show (u-v)*y = 0 by linarith)).resolve_left (sub_ne_zero.mpr hne)
  simp [hy] at h
  exact ⟨h,hy⟩

theorem quadratic_identity {a b c x y z : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : a*(x+y)+b = 0 := (mul_eq_zero.mp
    (show (x-y)*(a*(x+y)+b)=0 by linarith)).resolve_left (sub_ne_zero.mpr hxy)
  have h2 : a*(x+z)+b = 0 := (mul_eq_zero.mp
    (show (x-z)*(a*(x+z)+b)=0 by linarith)).resolve_left (sub_ne_zero.mpr hxz)
  have ha : a = 0 := (mul_eq_zero.mp
    (show (y-z)*a=0 by linarith)).resolve_left (sub_ne_zero.mpr hyz)
  simp [ha] at h1
  simp [ha,h1] at hx
  exact ⟨ha,h1,hx⟩

def node (i y : ℝ) := (7+2*i+y)/14
def residual (a : Side) (p : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  (a.l3.toInt-p)*f (node (-3) y) + (a.l2.toInt-p)*f (node (-2) y) +
  (a.l1.toInt-p)*f (node (-1) y) + (a.c.toInt-p)*f (node 0 y) +
  (a.r1.toInt-p)*f (node 1 y) + (a.r2.toInt-p)*f (node 2 y) +
  (a.r3.toInt-p)*f (node 3 y)

def H (a b : Side) (p s y : ℝ) :=
  residual a p (density s) y + residual b p (density s) (-y)

def n (a : Side) (p : ℝ) := (N a : ℝ) - 7*p

theorem side_formula (a : Side) (p s y : ℝ) :
    784 * residual a p (density s) y =
      12*(V a : ℝ)+(12*(7+y)+112*s)*(M a : ℝ)+
        (244+3*(7+y)^2+56*s*(7+y))*n a p := by
  unfold residual density A B node n V N M
  push_cast
  ring

def C₂ (a b : Side) (p : ℝ) := 3 * (n a p+n b p)
def C₁ (a b : Side) (p s : ℝ) :=
  12*((M a : ℝ)-M b) + 42*(n a p-n b p) + s*(56*(n a p-n b p))
def C₀ (a b : Side) (p s : ℝ) :=
  12*((V a : ℝ)+V b)+84*((M a : ℝ)+M b)+391*(n a p+n b p)+
  s*(112*((M a : ℝ)+M b)+392*(n a p+n b p))

theorem pair_formula (a b : Side) (p s y : ℝ) :
    784 * H a b p s y = C₂ a b p * y^2+C₁ a b p s * y + C₀ a b p s := by
  unfold H C₂ C₁ C₀
  rw [mul_add,side_formula,side_formula]
  ring

def triple (a b : Side) (p s x y z : ℝ) :=
  H a b p s x = 0 ∧ H a b p s y = 0 ∧ H a b p s z = 0

theorem triple_coefficients {a b : Side} {p s x y z : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : triple a b p s x y z) :
    C₂ a b p = 0 ∧ C₁ a b p s = 0 ∧ C₀ a b p s = 0 := by
  apply quadratic_identity hxy hxz hyz
  · rw [← pair_formula,h.1,mul_zero]
  · rw [← pair_formula,h.2.1,mul_zero]
  · rw [← pair_formula,h.2.2,mul_zero]

theorem row_equations {a b : Side} {p u v x y z : ℝ}
    (hne : u ≠ v) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hu : triple a b p u x y z) (hv : triple a b p v x y z) :
    n a p = 0 ∧ n b p = 0 ∧ (M a : ℝ) = 0 ∧ (M b : ℝ) = 0 ∧ (V a : ℝ)+V b=0 := by
  obtain ⟨h₂,h₁,h₀⟩ := triple_coefficients hxy hxz hyz hu
  obtain ⟨_,k₁,k₀⟩ := triple_coefficients hxy hxz hyz hv
  unfold C₂ at h₂
  unfold C₁ at h₁ k₁
  unfold C₀ at h₀ k₀
  obtain ⟨s₁,t₁⟩ := tilt_separate hne h₁ k₁
  obtain ⟨s₀,t₀⟩ := tilt_separate hne h₀ k₀
  clear h₁ k₁ h₀ k₀ hu hv
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

def allowed (a b : Side) (p : ℝ) :=
  (a = none7 ∧ b = none7 ∧ p = 0) ∨ (a = two7 ∧ b = two7 ∧ p = 2/7) ∨
  (a = five7 ∧ b = five7 ∧ p = 5/7) ∨ (a = all7 ∧ b = all7 ∧ p = 1)

theorem classify {a b : Side} {p u v x y z : ℝ}
    (hne : u ≠ v) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hu : triple a b p u x y z) (hv : triple a b p v x y z) :
    allowed a b p := by
  obtain ⟨na,nb,ma,mb,vab⟩ := row_equations hne hxy hxz hyz hu hv
  unfold n at na nb
  have hn : N a = N b := Int.cast_inj (α:=ℝ) |>.mp (by linarith)
  have hV : V a + V b = 0 := Int.cast_eq_zero (α:=ℝ) |>.mp (by rw [Int.cast_add,vab])
  obtain ⟨e,g⟩ := variance_rigidity a b (Int.cast_eq_zero.mp ma) (Int.cast_eq_zero.mp mb) hn hV
  subst b
  unfold allowed
  rcases g with rfl|rfl|rfl|rfl
  · exact Or.inl ⟨rfl,rfl,by norm_num [N,none7] at na; linarith⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl,by norm_num [N,two7] at na; linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by norm_num [N,five7] at na; linarith⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,by norm_num [N,all7] at na; linarith⟩))

theorem allowed_works {a b : Side} {p : ℝ} (c : allowed a b p) (s y : ℝ) :
    H a b p s y = 0 := by
  suffices 784 * H a b p s y = 0 by linarith
  rw [pair_formula]
  rcases c with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    norm_num [C₂,C₁,C₀,n,M,N,V,none7,two7,five7,all7]


def accidental (a b : Side) (p u v : ℝ) :=
  {y : ℝ | H a b p u y = 0 ∧ H a b p v y = 0 ∧ ¬ allowed a b p}

theorem accidental_finite (a b : Side) (p : ℝ) {u v : ℝ} (hne : u ≠ v) :
    (accidental a b p u v).Finite := by
  by_contra ha
  have h : (accidental a b p u v).Infinite := ha
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨y,hy,ne⟩ := h.exists_notMem_finite (Set.finite_singleton x)
  obtain ⟨z,hz,nn⟩ := h.exists_notMem_finite ((Set.finite_singleton x).insert y)
  simp only [Set.mem_singleton_iff] at ne
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at nn
  exact hx.2.2 (classify hne (Ne.symm ne) (Ne.symm nn.2) (Ne.symm nn.1)
    ⟨hx.1,hy.1,hz.1⟩ ⟨hx.2.1,hy.2.1,hz.2.1⟩)

theorem varying_subsets (p : ℝ) {u v : ℝ} (hne : u ≠ v) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, ∀ a b : Side,
      H a b p u y = 0 → H a b p v y = 0 → allowed a b p := by
  refine ⟨⋃ a, ⋃ b, accidental a b p u v, ?_, ?_⟩
  · exact Set.finite_iUnion fun a => Set.finite_iUnion fun b => accidental_finite a b p hne
  · intro y ny a b h₁ h₂
    by_contra hn
    exact ny (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,h₁,h₂,hn⟩⟩)

def price (p : ℝ) := p = 0 ∨ p = 2/7 ∨ p = 5/7 ∨ p = 1

theorem allowed_price {a b : Side} {p : ℝ} (h : allowed a b p) : price p := by
  rcases h with h|h|h|h
  · exact Or.inl h.2.2
  · exact Or.inr (Or.inl h.2.2)
  · exact Or.inr (Or.inr (Or.inl h.2.2))
  · exact Or.inr (Or.inr (Or.inr h.2.2))

theorem both_prices {p₁ p₂ : ℝ} (h₁ : price p₁) (h₂ : price p₂) (h : p₁+p₂ = 10/7) :
    p₁ = 5/7 ∧ p₂ = 5/7 := by
  rcases h₁ with rfl|rfl|rfl|rfl <;> rcases h₂ with rfl|rfl|rfl|rfl <;> norm_num at *

theorem rigid_five {a b : Side} (h : allowed a b (5/7)) : a = five7 ∧ b = five7 := by
  rcases h with h|h|h|h
  · norm_num at h
  · norm_num at h
  · exact ⟨h.1,h.2.1⟩
  · norm_num at h


/- Quantities below already include the 1/14 branch Jacobian on 0<y<1.
   No division by the mass of q is used. -/
def J (g : ℝ → ℝ) (y : ℝ) :=
   (residual five7 (5/7) g y + residual five7 (5/7) g (-y))/14

theorem J_add (g h : ℝ → ℝ) (y : ℝ) :
    J (fun t => g t + h t) y = J g y + J h y := by
  unfold J residual
  ring

theorem J_mul (a : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    J (fun t => a * g t) y = a * J g y := by
  unfold J residual
  ring

theorem J_congr (f g : ℝ → ℝ) (e : ∀ t, f t = g t) (y : ℝ) :
    J f y = J g y := by rw [funext e]

theorem J_zero (y : ℝ) : J (fun _ => 1) y = 0 := by
  norm_num [J,residual,five7]

theorem J_one (y : ℝ) : J (fun t => t) y = 0 := by
  norm_num [J,residual,five7,node]
  ring

theorem J_two (y : ℝ) : J (fun t => t^2) y = 0 := by
  norm_num [J,residual,five7,node]
  ring

theorem J_three (y : ℝ) : J (fun t => t^3) y = 0 := by
  norm_num [J,residual,five7,node]
  ring

theorem J_four (y : ℝ) : J (fun t => t^4) y = 24/16807 := by
  norm_num [J,residual,five7,node]
  ring

theorem quartic (a b c d e y : ℝ) :
    J (fun t => a*t^4+b*t^3+c*t^2+d*t+e) y = a * (24/16807) := by
  rw [J_congr _ (fun t => a*t^4+b*t^3+c*t^2+d*t+e*1) (by intro; ring)]
  rw [J_add,J_add,J_add,J_add,J_mul,J_mul,J_mul,J_mul,J_mul,
    J_zero,J_one,J_two,J_three,J_four]
  ring

theorem joint_quadratic (a b c s y : ℝ) :
    J (fun t => density s t * (a*t^2+b*t+c)) y = a * (18/16807) := by
  rw [J_congr _ (fun t => (3*a/4)*t^4+(3*b/4+s*a)*t^3+
       (3*c/4+s*b+a/4)*t^2+(s*c+b/4)*t+c/4)
       (by intro; unfold density A B; ring)]
  rw [quartic]
  ring

theorem one_affine (a b s y : ℝ) : J (fun t => density s t * (a*t+b)) y = 0 := by
  simpa using joint_quadratic 0 a b s y

theorem two_affine (a b c d s y : ℝ) :
    J (fun t => density s t * ((a*t+b)*(c*t+d))) y = a*c*(18/16807) := by
  rw [J_congr _ (fun t => density s t * (a*c*t^2+(a*d+b*c)*t+b*d)) (by intro; ring)]
  exact joint_quadratic _ _ _ _ _

theorem two_affine_break {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (b d s y : ℝ) :
    J (fun t => density s t * ((a*t+b)*(c*t+d))) y ≠ 0 := by
  rw [two_affine]
  exact mul_ne_zero (mul_ne_zero ha hc) (by norm_num)

theorem two_ordered (q e f s y : ℝ) (hq : q^2 = 1) :
    J (fun t => density (s*q) t * ((1/2+e*q*t/4)*(1/2+f*q*t/4))) y =
    e*f*18/(16*16807) := by
  rw [J_congr _ (fun t => density (s*q) t * ((e*q/4*t+1/2)*(f*q/4*t+1/2)))
    (by intro; ring),two_affine]
  linear_combination e*f*18/(16*16807)*hq

theorem quadratic_bit (e s y : ℝ) :
    J (fun t => density s t * (1/2+e*t^2/4)) y = e*18/(4*16807) := by
  rw [J_congr _ (fun t => density s t * (e/4*t^2+0*t+1/2)) (by intro; ring),
      joint_quadratic]
  ring

theorem two_tv : 2*4*((18:ℝ)/(16*16807)) = 9/16807 := by norm_num
theorem quadratic_tv : 2*2*((18:ℝ)/(4*16807)) = 18/16807 := by norm_num


/- Infinite family, not degree enumeration. The variable here is y, not y². -/
theorem shift_origin (g : ℝ → ℝ) (y : ℝ) :
    J g y = (J (fun t => g (y/14+t)) 0 + J (fun t => g (-y/14+t)) 0)/2 := by
  have hi (a b : ℝ) : a/14 + node b 0 = node b a := by unfold node; ring
  simp only [J,residual,neg_zero,hi]
  ring

theorem J_sum (f : ℕ → ℝ → ℝ) (k : ℕ) (y : ℝ) :
    J (fun t => ∑ i ∈ Finset.range k, f i t) y =
      ∑ i ∈ Finset.range k, J (f i) y := by
  induction k with
  | zero => simp [J,residual]
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    rw [J_add,ih]

def rawCoeff (k i : ℕ) :=
  ((k.choose i : ℝ) * J (fun t => t^(k-i)) 0)/14^i

def momentCoeff (k i : ℕ) := ((1+(-1:ℝ)^i)/2) * rawCoeff k i

theorem shift_poly (k : ℕ) (y : ℝ) :
    J (fun t => (y/14+t)^k) 0 =
      ∑ i ∈ Finset.range (k+1), y^i * rawCoeff k i := by
  simp only [add_pow]
  rw [J_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [J_congr _ (fun t => ((y/14)^i*(k.choose i:ℝ))*t^(k-i)) (by intro; ring),J_mul]
  unfold rawCoeff
  rw [div_pow]
  ring

theorem power_expansion (k : ℕ) (y : ℝ) :
    J (fun t => t^k) y =
      ∑ i ∈ Finset.range (k+1), y^i * momentCoeff k i := by
  rw [shift_origin,shift_poly,shift_poly,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold momentCoeff
  rw [show -y = (-1)*y by ring, mul_pow]
  ring

theorem parity_cancel (k i : ℕ) (h : Odd i) : momentCoeff k i = 0 := by
  simp [momentCoeff,h.neg_pow]

theorem low_lag (k i : ℕ) (h : k < i+4) : momentCoeff k i = 0 := by
  have hs : k-i = 0 ∨ k-i = 1 ∨ k-i = 2 ∨ k-i = 3 := by omega
  rcases hs with h₀|h₁|h₂|h₃
  · simp [momentCoeff,rawCoeff,h₀,J_zero]
  · simp [momentCoeff,rawCoeff,h₁,J_one]
  · simp [momentCoeff,rawCoeff,h₂,J_two]
  · simp [momentCoeff,rawCoeff,h₃,J_three]

theorem positive_lag (i : ℕ) (h : Even i) : 0 < momentCoeff (i+4) i := by
  have hi : 0 < (i+4).choose i := Nat.choose_pos (by omega)
  simp only [momentCoeff,h.neg_pow,one_pow,rawCoeff,Nat.add_sub_cancel_left,J_four]
  positivity

def imageA (k i : ℕ) := (momentCoeff k i + 3*momentCoeff (k+2) i)/2
def imageB (k i : ℕ) := 2*momentCoeff (k+1) i

theorem trim_A (k i : ℕ) (h : k < i+2) : imageA k i = 0 := by
  simp [imageA,low_lag k i (by omega),low_lag (k+2) i (by omega)]

theorem trim_B (k i : ℕ) (h : k < i+3) : imageB k i = 0 := by
  simp [imageB,low_lag (k+1) i (by omega)]

theorem pivot_A (i : ℕ) (h : Even i) : 0 < imageA (i+2) i := by
  unfold imageA
  rw [low_lag (i+2) i (by omega),show i+2+2=i+4 by omega]
  linarith [positive_lag i h]

theorem pivot_B (i : ℕ) (h : Even i) : 0 < imageB (i+3) i := by
  unfold imageB
  rw [show i+3+1=i+4 by omega]
  linarith [positive_lag i h]

def rowCoeff (F : ℕ → ℕ → ℝ) (P : ℕ → ℝ) (d i : ℕ) :=
    ∑ k ∈ Finset.range (d+1), P k * F k i

theorem leading_coeff (F : ℕ → ℕ → ℝ) (P : ℕ → ℝ) (d i : ℕ)
    (lo : ∀ k < d, F k i = 0) (hi : 0 < F d i) (hp : P d ≠ 0) :
    rowCoeff F P d i ≠ 0 := by
  unfold rowCoeff
  rw [Finset.sum_range_succ,Finset.sum_eq_zero (by
    intro k hk
    rw [lo k (Finset.mem_range.mp hk),mul_zero]),zero_add]
  exact mul_ne_zero hp hi.ne'

theorem leading_pair (P : ℕ → ℝ) (d : ℕ) (hd : 2 ≤ d) (hp : P d ≠ 0) :
    let i := 2*((d-2)/2)
    rowCoeff imageA P d i ≠ 0 ∨ rowCoeff imageB P d i ≠ 0 := by
  let i := 2*((d-2)/2)
  have h : Even i := even_two_mul _
  have caseD : d = i+2 ∨ d = i+3 := by unfold i; omega
  change rowCoeff imageA P d i ≠ 0 ∨ rowCoeff imageB P d i ≠ 0
  rcases caseD with e|e
  · left
    exact leading_coeff _ _ _ _ (fun k hk => trim_A _ _ (by omega))
      (e ▸ pivot_A i h) hp
  · right
    exact leading_coeff _ _ _ _ (fun k hk => trim_B _ _ (by omega))
      (e ▸ pivot_B i h) hp


theorem padded (k n : ℕ) (h : k ≤ n) (y : ℝ) :
    J (fun t => t^k) y =
      ∑ i ∈ Finset.range (n+1), y^i * momentCoeff k i := by
  rw [power_expansion]
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro i _ hi
  simp only [Finset.mem_range] at hi
  rw [low_lag _ _ (by omega),mul_zero]

theorem basisA (k n : ℕ) (h : k+2 ≤ n) (y : ℝ) :
    J (fun t => A t * t^k) y =
      ∑ i ∈ Finset.range (n+1), y^i * imageA k i := by
  rw [J_congr _ (fun t => (1/2)*t^k+(3/2)*t^(k+2))
    (by intro; unfold A; rw [pow_add]; ring),J_add,J_mul,J_mul,
    padded k n (by omega),padded (k+2) n h,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold imageA
  ring

theorem basisB (k n : ℕ) (h : k+2 ≤ n) (y : ℝ) :
    J (fun t => B t * t^k) y =
      ∑ i ∈ Finset.range (n+1), y^i * imageB k i := by
  rw [J_congr _ (fun t => 2*t^(k+1))
    (by intro; unfold B; rw [pow_add]; ring),J_mul,
    padded (k+1) n (by omega),Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold imageB
  ring

def series (P : ℕ → ℝ) (d : ℕ) (t : ℝ) :=
    ∑ k ∈ Finset.range (d+1), P k * t^k

theorem expansion (F : ℕ → ℕ → ℝ) (w : ℝ → ℝ)
    (h : ∀ k n : ℕ, k + 2 ≤ n → ∀ y : ℝ, J (fun t => w t * t^k) y =
      ∑ i ∈ Finset.range (n+1), y^i * F k i)
    (P : ℕ → ℝ) (d : ℕ) (y : ℝ) :
    J (fun t => w t * series P d t) y =
      ∑ i ∈ Finset.range (d+2+1), y^i * rowCoeff F P d i := by
  simp only [series,Finset.mul_sum]
  rw [J_sum]
  simp only [rowCoeff,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.range (d+2+1))]
  refine Finset.sum_congr rfl ?_
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [J_congr _ (fun t => P k * (w t*t^k)) (by intro; ring),J_mul,
      h k (d+2) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

open Polynomial in
theorem coeff_unique (F : ℕ → ℝ) {S : Set ℝ} (hs : S.Infinite) (n : ℕ)
    (h : ∀ y ∈ S, ∑ i ∈ Finset.range (n+1), y^i * F i = 0) (j : ℕ) (hj : j ≤ n) :
    F j = 0 := by
  let Q : Polynomial ℝ := ∑ i ∈ Finset.range (n+1), C (F i) * X^i
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hs.mono ?_
    intro y hy
    change Q.eval y = 0
    simp only [Q,eval_finsetSum,eval_mul,eval_C,eval_X_pow]
    simpa only [mul_comm] using h y hy
  have hq : Q.coeff j = 0 := by rw [hQ,Polynomial.coeff_zero]
  simpa only [Q,Polynomial.finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,
    ite_eq_left (show j ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))] using hq

theorem density_decompose (s y : ℝ) (g : ℝ → ℝ) :
    2 * J (fun t => density s t * g t) y =
    J (fun t => A t * g t) y + s * J (fun t => B t * g t) y := by
  rw [← J_mul,← J_mul s,← J_add]
  apply J_congr
  intro t
  unfold density
  ring

theorem nonaffine_failure (P : ℕ → ℝ) (d : ℕ) (hd : 2 ≤ d) (hp : P d ≠ 0)
    {u v : ℝ} (hne : u ≠ v) :
    {y : ℝ | J (fun t => density u t * series P d t) y = 0 ∧
      J (fun t => density v t * series P d t) y = 0}.Finite := by
  let S := {y : ℝ | J (fun t => density u t * series P d t) y = 0 ∧
      J (fun t => density v t * series P d t) y = 0}
  by_contra h
  have hs : S.Infinite := h
  have hrow (y : ℝ) (hy : y ∈ S) :
      J (fun t => A t * series P d t) y = 0 ∧
      J (fun t => B t * series P d t) y = 0 := by
    apply tilt_separate hne
    · rw [← density_decompose,hy.1,mul_zero]
    · rw [← density_decompose,hy.2,mul_zero]
  let i := 2*((d-2)/2)
  have hi : i ≤ d+2 := by unfold i; omega
  rcases leading_pair P d hd hp with hA|hB
  · apply hA
    apply coeff_unique _ hs (d+2) _ i hi
    intro y hy
    rw [← expansion imageA A basisA]
    exact (hrow y hy).1
  · apply hB
    apply coeff_unique _ hs (d+2) _ i hi
    intro y hy
    rw [← expansion imageB B basisB]
    exact (hrow y hy).2


def folded (t : ℝ) := 1/2 + Real.cos (14*Real.pi*t)/4
def indexP (y : ℝ) := 1/2 - Real.cos (Real.pi*y)/4

theorem folded_range (t : ℝ) : 1/4 ≤ folded t ∧ folded t ≤ 3/4 := by
  unfold folded
  constructor
  · linarith [Real.neg_one_le_cos (14*Real.pi*t)]
  · linarith [Real.cos_le_one (14*Real.pi*t)]

theorem folded_node (i : ℤ) (y : ℝ) : folded (node i y) = indexP y := by
  unfold folded node indexP
  rw [show (14:ℝ)*Real.pi*((7+2*(i:ℝ)+y)/14) =
    (Real.pi*y+Real.pi)+((i+3:ℤ):ℝ)*(2*Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi,Real.cos_add_pi]
  ring

theorem folded_both (i : ℤ) (y : ℝ) : folded (node i (-y)) = indexP y := by
  rw [folded_node]
  simp [indexP]

theorem folded_neg (t : ℝ) : folded (-t) = folded t := by simp [folded]

theorem indexP_increasing : StrictMonoOn indexP (Set.Icc 0 1) := by
  have hmem (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : Real.pi*x ∈ Set.Icc 0 Real.pi := by
    refine ⟨mul_nonneg Real.pi_pos.le hx.1,?_⟩
    simpa using mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le
  intro x hx y hy hxy
  unfold indexP
  linarith [Real.strictAntiOn_cos (hmem x hx) (hmem y hy)
    (mul_lt_mul_of_pos_left hxy Real.pi_pos)]

theorem branch_range (i : ℤ) (l : -3 ≤ i) (r : i ≤ 3) {y : ℝ} (u : -1 < y) (v : y < 1) :
    0 < node i y ∧ node i y < 1 := by
  have hi : -(3:ℝ) ≤ i := by exact_mod_cast l
  have hj : (i:ℝ) ≤ 3 := by exact_mod_cast r
  unfold node
  constructor <;> linarith

def delayed (t : ℝ) :=
  1/2 + (t-1/2)^4 - (t-1/2)^3/2 - (397/1029)*(t-1/2)^2

theorem delayed_range {t : ℝ} (l : 0 ≤ t) (r : t ≤ 1) :
    1/4 < delayed t ∧ delayed t < 3/4 := by
  let z := t-1/2
  have hlo : -1/2 ≤ z := by unfold z; linarith
  have hhi : z ≤ 1/2 := by unfold z; linarith
  have h₂ : z^2 ≤ 1/4 := by nlinarith
  have h₃ : -1/8 ≤ z^3 := by nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hlo)]
  have h₄ : z^3 ≤ 1/8 := by nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hhi)]
  have h₅ : z^4 ≤ 1/16 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (by positivity : 0 ≤ (1:ℝ)/4+z^2)]
  unfold delayed
  have hs : 0 ≤ z^4 := by positivity
  unfold z at *
  constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
theorem delayed_exact (s y : ℝ) :
    J (fun t => density s t * delayed t) y = (135/1647086)*(y^2-1/3) := by
  norm_num [J,residual,five7,density,A,B,node,delayed]
  ring

theorem delayed_tv (x : ℝ) : 2*2*2*((135:ℝ)/1647086)/(2*x^2) = 270/(823543*x^2) := by
  ring


/- Bookkeeping only: the sign change and zero-count arguments are written. -/
def zeros : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => 2*n + 1 + zeros k (2*n+1)

theorem zero_recurrence (n : ℕ) : zeros 4 n = 46*(n+1)-5 := by
  simp only [zeros]
  omega

theorem finite_upper (T : ℕ) : 8 * zeros 4 (2*(T+1)) + 7 = 736*T+1071 := by
  rw [zero_recurrence]
  omega

theorem switch_count (R : ℕ) : 2*(R+1)+R = 3*R+2 := by omega

theorem finite_lower {R T : ℕ} (h : T < 3*R+2) : (T+1)/3 ≤ R := by omega

theorem finite_four {R T : ℕ} (hr : R < 4) (ht : T ≥ 11) : T ≥ 3*R+2 := by omega

theorem native_gain :
    (1 + (1-(3/7:ℝ))/2 = 9/7) ∧
    ((3/4:ℝ)*(1+(1+3/7)/2) = 9/7) ∧
    ((6-(9/7:ℝ))/20=33/140) ∧ ((6-(5/4:ℝ))/20=19/80) := by norm_num

theorem jointly_not_independent {a b : ℝ} (ha : a = 2/7) (hb : b = 2/7) :
    ¬ price (a+b) := by
  rw [ha,hb]
  norm_num [price]

end FoldAudit
end
#print axioms FoldAudit.centered_patterns
#print axioms FoldAudit.variance_rigidity
#print axioms FoldAudit.density_floor
#print axioms FoldAudit.density_sym
#print axioms FoldAudit.density_even_part
#print axioms FoldAudit.density_unequal
#print axioms FoldAudit.tilt_separate
#print axioms FoldAudit.quadratic_identity
#print axioms FoldAudit.side_formula
#print axioms FoldAudit.pair_formula
#print axioms FoldAudit.triple_coefficients
#print axioms FoldAudit.row_equations
#print axioms FoldAudit.classify
#print axioms FoldAudit.allowed_works
#print axioms FoldAudit.accidental_finite
#print axioms FoldAudit.varying_subsets
#print axioms FoldAudit.allowed_price
#print axioms FoldAudit.both_prices
#print axioms FoldAudit.rigid_five
#print axioms FoldAudit.J_add
#print axioms FoldAudit.J_mul
#print axioms FoldAudit.J_congr
#print axioms FoldAudit.J_zero
#print axioms FoldAudit.J_one
#print axioms FoldAudit.J_two
#print axioms FoldAudit.J_three
#print axioms FoldAudit.J_four
#print axioms FoldAudit.quartic
#print axioms FoldAudit.joint_quadratic
#print axioms FoldAudit.one_affine
#print axioms FoldAudit.two_affine
#print axioms FoldAudit.two_affine_break
#print axioms FoldAudit.two_ordered
#print axioms FoldAudit.quadratic_bit
#print axioms FoldAudit.two_tv
#print axioms FoldAudit.quadratic_tv
#print axioms FoldAudit.shift_origin
#print axioms FoldAudit.J_sum
#print axioms FoldAudit.shift_poly
#print axioms FoldAudit.power_expansion
#print axioms FoldAudit.parity_cancel
#print axioms FoldAudit.low_lag
#print axioms FoldAudit.positive_lag
#print axioms FoldAudit.trim_A
#print axioms FoldAudit.trim_B
#print axioms FoldAudit.pivot_A
#print axioms FoldAudit.pivot_B
#print axioms FoldAudit.leading_coeff
#print axioms FoldAudit.leading_pair
#print axioms FoldAudit.padded
#print axioms FoldAudit.basisA
#print axioms FoldAudit.basisB
#print axioms FoldAudit.expansion
#print axioms FoldAudit.coeff_unique
#print axioms FoldAudit.density_decompose
#print axioms FoldAudit.nonaffine_failure
#print axioms FoldAudit.folded_range
#print axioms FoldAudit.folded_node
#print axioms FoldAudit.folded_both
#print axioms FoldAudit.folded_neg
#print axioms FoldAudit.indexP_increasing
#print axioms FoldAudit.branch_range
#print axioms FoldAudit.delayed_range
#print axioms FoldAudit.delayed_exact
#print axioms FoldAudit.delayed_tv
#print axioms FoldAudit.zero_recurrence
#print axioms FoldAudit.finite_upper
#print axioms FoldAudit.switch_count
#print axioms FoldAudit.finite_lower
#print axioms FoldAudit.finite_four
#print axioms FoldAudit.native_gain
#print axioms FoldAudit.jointly_not_independent

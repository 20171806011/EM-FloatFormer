import Address

/-! Supplementary parent-supplied quotient construction: independently checked
algebra/guards. Finite index, full coset codec, probability and count are written. -/
namespace QuadraticQuotient
noncomputable section
open QuadraticAddress

theorem multiplication (m n a b : ℤ) :
    val m n * val a b = val (m*a+2*n*b) (n*a+m*b) := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  unfold val
  push_cast
  nlinarith [congrArg (fun x : ℝ => x*(n:ℝ)*(b:ℝ)) hs]

/-- The integral row change gives a triangular lattice, with no square of its index. -/
theorem triangular_basis (g M N u v : ℤ) (h : u*M+v*N=1) :
    u*(g*M)+v*(g*N)=g ∧
    (-N)*(g*M)+M*(g*N)=0 ∧
    u*(2*g*N)+v*(g*M)=g*(2*u*N+v*M) ∧
    (-N)*(2*g*N)+M*(g*M)=g*(M^2-2*N^2) := by
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [congrArg (fun x : ℤ => g*x) h]
  · ring
  · ring
  · ring

theorem index_product (g M N : ℤ) :
    g*(g*(M^2-2*N^2))=(g*M)^2-2*(g*N)^2 := by ring

/-- H is an EXTERNAL real scale, used unchanged in both embeddings. -/
theorem scaled_gap (a b : ℤ) (H : ℝ) (hH : 0<H)
    (hne : val a b ≠ 0) (hstar : |H/2*star a b|≤14*H) :
    H/56≤|H/2*val a b| := by
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<H/2)] at hstar ⊢
  have hc : |star a b|≤28 := by nlinarith
  have hg:=norm_gap a b 28 (by norm_num) hne hc
  nlinarith [mul_le_mul_of_nonneg_left hg hH.le]

theorem physical_rounding (ea eb H β r : ℝ) (hH : 0<H) (hβ : 0<β)
    (hr : 0<r) (hscale : 32*H≤β*r) (ha : |ea|≤1/2) (hb : |eb|≤1/2) :
    |H/β*(ea+Real.sqrt 2*eb)|≤r/8 := by
  have he : |ea+Real.sqrt 2*eb|≤3/2 := by
    have ht:=abs_add_le ea (Real.sqrt 2*eb)
    rw [abs_mul,abs_of_pos (lt_trans (by norm_num : (0:ℝ)<1) sqrt_bounds.1)] at ht
    nlinarith [abs_nonneg eb,sqrt_bounds.2]
  rw [abs_mul,abs_of_pos (div_pos hH hβ)]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
  have hx:=mul_le_mul_of_nonneg_left he (show 0≤H/β by positivity)
  have hd : H/β≤r/32 := by apply (div_le_iff₀ hβ).mpr; nlinarith
  nlinarith

theorem internal_rounding (ea eb H β' : ℝ) (hH : 0<H) (hβ : 1≤β')
    (ha : |ea|≤1/2) (hb : |eb|≤1/2) :
    |H/β'*(ea-Real.sqrt 2*eb)|≤2*H := by
  have he : |ea-Real.sqrt 2*eb|≤3/2 := by
    have ht:=abs_sub ea (Real.sqrt 2*eb)
    rw [abs_mul,abs_of_pos (lt_trans (by norm_num : (0:ℝ)<1) sqrt_bounds.1)] at ht
    nlinarith [abs_nonneg eb,sqrt_bounds.2]
  rw [abs_mul,abs_of_pos (div_pos hH (by linarith))]
  have hx:=mul_le_mul_of_nonneg_left he (show 0≤H/β' by positivity)
  have hd : H/β'≤H := by apply (div_le_iff₀ (by linarith)).mpr; nlinarith
  nlinarith

end
end QuadraticQuotient
#print axioms QuadraticQuotient.multiplication
#print axioms QuadraticQuotient.triangular_basis
#print axioms QuadraticQuotient.index_product
#print axioms QuadraticQuotient.scaled_gap
#print axioms QuadraticQuotient.physical_rounding
#print axioms QuadraticQuotient.internal_rounding

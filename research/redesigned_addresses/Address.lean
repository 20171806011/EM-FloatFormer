import Repair

/-! Nonperiodic quadratic addresses. The complete coding theorem and its
Gaussian/finite-alphabet assembly are recorded separately as written steps. -/
namespace QuadraticAddress
noncomputable section
open A2Curvature

def val (a b : ℤ) : ℝ := (a:ℝ)+(b:ℝ)*Real.sqrt 2
def star (a b : ℤ) : ℝ := (a:ℝ)-(b:ℝ)*Real.sqrt 2

theorem sqrt_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  constructor <;> nlinarith

theorem norm_identity (a b : ℤ) :
    val a b * star a b = ((a^2-2*b^2:ℤ):ℝ) := by
  have h := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  unfold val star
  push_cast
  nlinarith [sq_nonneg ((b:ℝ)*Real.sqrt 2),
    congrArg (fun x : ℝ => x*(b:ℝ)^2) h]

theorem star_nonzero (a b : ℤ) (hv : val a b ≠ 0) : star a b ≠ 0 := by
  intro hz
  by_cases hb : b=0
  · simp [star,hb] at hz
    apply hv
    simp [val,hb,hz]
  · have hbr : (b:ℝ)≠0 := by exact_mod_cast hb
    apply irrational_sqrt_two.ne_rational a b
    apply (eq_div_iff hbr).mpr
    unfold star at hz
    nlinarith

theorem norm_gap (a b : ℤ) (M : ℝ) (hM : 0<M)
    (hv : val a b ≠ 0) (hc : |star a b| ≤ M) : 1/M ≤ |val a b| := by
  have hn : a^2-2*b^2 ≠ 0 := by
    intro hz
    have hzR : ((a^2-2*b^2:ℤ):ℝ)=0 := by exact_mod_cast hz
    rw [← norm_identity] at hzR
    exact (mul_ne_zero hv (star_nonzero a b hv)) hzR
  have hi : (1:ℝ) ≤ |((a^2-2*b^2:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [← norm_identity,abs_mul] at hi
  apply (div_le_iff₀ hM).mpr
  nlinarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (val a b))]

theorem pell_step (p q : ℤ) :
    (p+2*q)^2-2*(p+q)^2=-(p^2-2*q^2) := by ring

theorem pell_growth (p q : ℤ) (hq : 0<q) (hp : 0<p) (hpq : p≤2*q) :
    q<p+q ∧ p+q≤3*q ∧ 0<p+2*q ∧ p+2*q≤2*(p+q) := by omega

/-- No continued-fraction or equidistribution assumption is used. -/
theorem pell_error (p q : ℝ) (hq : 0<q) (hp : 0≤p)
    (hn : |p^2-2*q^2|≤1) : |Real.sqrt 2-p/q| ≤ 1/q^2 := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hid : (p-Real.sqrt 2*q)*(p+Real.sqrt 2*q)=p^2-2*q^2 := by
    nlinarith [congrArg (fun x : ℝ => x*q^2) hs]
  have hf : q ≤ p+Real.sqrt 2*q := by nlinarith [sqrt_bounds.1]
  have hfp : 0<p+Real.sqrt 2*q := by linarith
  rw [← hid,abs_mul,abs_of_pos hfp] at hn
  have hprod : |p-Real.sqrt 2*q| *q≤1 := by
    nlinarith [mul_le_mul_of_nonneg_left hf (abs_nonneg (p-Real.sqrt 2*q))]
  have heq : Real.sqrt 2-p/q=-(p-Real.sqrt 2*q)/q := by field_simp; ring
  rw [heq,abs_div,abs_neg,abs_of_pos hq]
  apply (div_le_iff₀ hq).mpr
  have hdiv : 1/q^2*q=1/q := by field_simp
  rw [hdiv]
  exact (le_div_iff₀ hq).mpr hprod

/-- The explicit modular choice used by the actual encoder. -/
theorem modular_choice (p q η j : ℤ) (hη : η^2=1)
    (hn : p^2-2*q^2=η) : (p*((η*p*j)%q))%q=j%q := by
  have hid : p*(η*p*j)=j+q*(2*η*q*j) := by
    nlinarith [congrArg (fun x : ℤ => x*(η*j)) hn,
      congrArg (fun x : ℤ => x*j) hη]
  calc
    _ = (p*(η*p*j))%q := by simp [Int.mul_emod]
    _ = _ := by rw [hid]; simp [Int.add_emod,Int.mul_emod]

/-- The integer division in the implemented address map is exact. -/
theorem address_identity (p q η j : ℤ) (hη : η^2=1)
    (hn : p^2-2*q^2=η) :
    q*((j-p*((η*p*j)%q))/q)+p*((η*p*j)%q)=j := by
  have hm:=modular_choice p q η j hη hn
  have hz : (j-p*((η*p*j)%q))%q=0 := by
    rw [Int.sub_emod,hm]
    simp
  have hd:=Int.emod_add_mul_ediv (j-p*((η*p*j)%q)) q
  rw [hz] at hd
  nlinarith

/-- Signed residual quantization, used before the late question. -/
theorem residual_floor (x Δ : ℝ) (hΔ : 0<Δ) :
    |x-Δ*(⌊x/Δ⌋:ℝ)|≤Δ := by
  have hlo := (le_div_iff₀ hΔ).mp (Int.floor_le (x/Δ))
  have hhi := (div_lt_iff₀ hΔ).mp (Int.lt_floor_add_one (x/Δ))
  rw [abs_le]
  constructor <;> nlinarith

/-- A continuous real x is covered to 2/q by the selected algebraic address. -/
theorem address_cover (x : ℝ) (p q m n : ℤ)
    (hq : 0<q) (hn : 0≤n) (hnq : n≤q)
    (he : |Real.sqrt 2-(p:ℝ)/(q:ℝ)|≤1/(q:ℝ)^2)
    (hj : q*m+p*n=⌊(q:ℝ)*x⌋) : |x-val m n|≤2/(q:ℝ) := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hnr : (0:ℝ)≤n := by exact_mod_cast hn
  have hnqr : (n:ℝ)≤q := by exact_mod_cast hnq
  have hjr : (q:ℝ)*(m:ℝ)+(p:ℝ)*(n:ℝ)=(⌊(q:ℝ)*x⌋:ℝ) := by exact_mod_cast hj
  have hlo := Int.floor_le ((q:ℝ)*x)
  have hhi := Int.lt_floor_add_one ((q:ℝ)*x)
  have herr : |x-(⌊(q:ℝ)*x⌋:ℝ)/(q:ℝ)|≤1/(q:ℝ) := by
    have hid : x-(⌊(q:ℝ)*x⌋:ℝ)/(q:ℝ)=((q:ℝ)*x-(⌊(q:ℝ)*x⌋:ℝ))/(q:ℝ) := by field_simp
    rw [hid,abs_div,abs_of_pos hqr,abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact div_le_div_of_nonneg_right (by linarith) hqr.le
  have hfrac : (⌊(q:ℝ)*x⌋:ℝ)/(q:ℝ)=(m:ℝ)+(n:ℝ)*(p:ℝ)/(q:ℝ) := by
    rw [← hjr]
    field_simp
    <;> ring
  have hid : x-val m n = (x-(⌊(q:ℝ)*x⌋:ℝ)/(q:ℝ))+
      (n:ℝ)*((p:ℝ)/(q:ℝ)-Real.sqrt 2) := by
    rw [hfrac]
    unfold val
    ring
  have hterm : |(n:ℝ)*((p:ℝ)/(q:ℝ)-Real.sqrt 2)|≤1/(q:ℝ) := by
    rw [abs_mul,abs_of_nonneg hnr,abs_sub_comm]
    calc
      _ ≤ (n:ℝ)*(1/(q:ℝ)^2) := mul_le_mul_of_nonneg_left he hnr
      _ ≤ (q:ℝ)*(1/(q:ℝ)^2) := mul_le_mul_of_nonneg_right hnqr (by positivity)
      _ = _ := by field_simp
  rw [hid]
  calc
    _ ≤ |x-(⌊(q:ℝ)*x⌋:ℝ)/(q:ℝ)|+|(n:ℝ)*((p:ℝ)/(q:ℝ)-Real.sqrt 2)| := abs_add_le _ _
    _ ≤ 1/(q:ℝ)+1/(q:ℝ) := add_le_add herr hterm
    _ = _ := by ring

/-- Bounds apply to the actual cut-and-project address, including boundaries. -/
theorem address_bounds (x : ℝ) (m n q : ℤ)
    (hx : x∈Set.Icc (0:ℝ) 3) (hq : 2≤q) (hn : 0≤n) (hnq : n<q)
    (he : |x-val m n|≤2/(q:ℝ)) :
    -1≤val m n ∧ val m n≤4 ∧ -2*q≤m ∧ m≤4 := by
  have hqr : (2:ℝ)≤q := by exact_mod_cast hq
  have hnR : (0:ℝ)≤n := by exact_mod_cast hn
  have hnqR : (n:ℝ)≤(q:ℝ)-1 := by exact_mod_cast (show n≤q-1 by omega)
  have he1 : (2:ℝ)/(q:ℝ)≤1 := by apply (div_le_one (by linarith)).mpr; linarith
  have hv := abs_le.mp (he.trans he1)
  have hvlo : -1≤val m n := by linarith [hx.1]
  have hvhi : val m n≤4 := by linarith [hx.2]
  have hmlo : (-2:ℝ)*(q:ℝ)≤(m:ℝ) := by
    unfold val at hvlo
    nlinarith [sqrt_bounds.2,Real.sqrt_nonneg (2:ℝ)]
  have hmhi : (m:ℝ)≤4 := by
    unfold val at hvhi
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  exact ⟨hvlo,hvhi,by exact_mod_cast hmlo,by exact_mod_cast hmhi⟩

def query (i : Fin 4) : ℝ := match i with
  | 0 => 0 | 1 => 1/2 | 2 => 1 | 3 => Real.sqrt 2-1

def coeff (i : Fin 4) (m n a b : ℤ) : ℤ×ℤ := match i with
  | 0 => (2*m,2*n)
  | 1 => (2*m-a,2*n-b)
  | 2 => (2*(m-a),2*(n-b))
  | 3 => (2*(m+a-2*b),2*(n-a+b))

theorem query_range (i : Fin 4) : query i ∈ Set.Icc (0:ℝ) 1 := by
  fin_cases i <;> dsimp [query] <;> constructor <;> norm_num <;> linarith [sqrt_bounds.1,sqrt_bounds.2]

theorem query_closure (i : Fin 4) (m n a b : ℤ) :
    val (coeff i m n a b).1 (coeff i m n a b).2 =
      2*(val m n-query i*val a b) := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  fin_cases i <;> dsimp [query,coeff,val] <;> push_cast <;> ring_nf
  nlinarith [congrArg (fun x : ℝ => x*(b:ℝ)) hs]

theorem query_coefficient_bound (i : Fin 4) (m n a b q : ℤ)
    (hq : 2≤q) (hn : 0≤n) (hnq : n<q) (hb : 0≤b) (hbq : b<q)
    (ha : -2*q≤a) (ha' : a≤4) : |(coeff i m n a b).2|≤8*q := by
  fin_cases i <;> dsimp [coeff] <;> rw [abs_le] <;> constructor <;> omega

theorem query_value_bound (i : Fin 4) (x y : ℝ)
    (hx : |x|≤4) (hy : |y|≤4) : |x-query i*y|≤8 := by
  have ht:=query_range i
  have hb : |query i*y|≤4 := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hy ht.1).trans (by nlinarith [ht.2])
  exact (abs_sub x (query i*y)).trans (by linarith)

/-- The finite decoder superset has uniform NONZERO spacing in all four queries. -/
theorem projection_spacing (a b a' b' : ℤ) (q : ℝ) (hq : 2≤q)
    (hv : |val a b|≤16) (hv' : |val a' b'|≤16)
    (hb : |(b:ℝ)|≤8*q) (hb' : |(b':ℝ)|≤8*q)
    (hne : val a b/2 ≠ val a' b'/2) :
    1/(160*q)≤|val a b/2-val a' b'/2| := by
  have hc (A B : ℤ) (hV : |val A B|≤16) (hB : |(B:ℝ)|≤8*q) : |star A B|≤40*q := by
    have hid : star A B=val A B-2*(B:ℝ)*Real.sqrt 2 := by unfold star val; ring
    rw [hid]
    have hm : |2*(B:ℝ)*Real.sqrt 2|≤32*q := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      norm_num
      nlinarith [sqrt_bounds.2,abs_nonneg (B:ℝ)]
    exact (abs_sub _ _).trans (by linarith)
  have hd : val (a-a') (b-b')=val a b-val a' b' := by simp [val]; ring
  have hcd : star (a-a') (b-b')=star a b-star a' b' := by simp [star]; ring
  have hn : val (a-a') (b-b')≠0 := by rw [hd]; intro h; apply hne; linarith
  have hC : |star (a-a') (b-b')|≤80*q := by
    rw [hcd]
    exact (abs_sub _ _).trans (by linarith [hc a b hv hb,hc a' b' hv' hb'])
  have hg:=norm_gap (a-a') (b-b') (80*q) (by linarith) hn hC
  rw [hd] at hg
  have hid : val a b/2-val a' b'/2=(val a b-val a' b')/2 := by ring
  have he : 1/(160*q)=(1/(80*q))/2 := by ring
  rw [hid,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),he]
  exact div_le_div_of_nonneg_right hg (by norm_num)

theorem quantized_target_error (x f az af dz df t Δ : ℝ)
    (ht : t∈Set.Icc (0:ℝ) 1) (hΔ : 0≤Δ)
    (hz : |(x-az)-dz|≤Δ) (hf : |(f-af)-df|≤Δ) :
    |(az-t*af+dz-t*df)-(x-t*f)|≤2*Δ := by
  have hid : (az-t*af+dz-t*df)-(x-t*f) = -((x-az)-dz)+t*((f-af)-df) := by ring
  rw [hid]
  have hb : |t*((f-af)-df)|≤Δ := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hf ht.1).trans (by nlinarith [ht.2])
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

theorem guard (r σ U q : ℝ) (hr : 0<r) (hrs : r≤σ) (hU : 1≤U)
    (hq : 0<q) (hscale : q*8192*σ*U≤1) :
    2*(σ+3*σ*U+r/4)<1/(160*q) := by
  have hs : 0<σ := lt_of_lt_of_le hr hrs
  have hsu : σ≤σ*U := by nlinarith
  apply (lt_div_iff₀ (by positivity : (0:ℝ)<160*q)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hrs hq.le,
    mul_le_mul_of_nonneg_left hsu hq.le,
    mul_pos hq hs]

theorem scan_guard (r σ U q : ℝ) (hr : 0<r) (hrs : r≤σ) (hU : 1≤U)
    (hq : 0<q) (hscale : q*8192*σ*U≤1) :
    2*q*(σ+3*σ*U+r/4)≤1 := by
  have hs : 0<σ := lt_of_lt_of_le hr hrs
  have hsu : σ≤σ*U := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hrs hq.le,
    mul_le_mul_of_nonneg_left hsu hq.le,mul_pos hq hs]

theorem unique_nearest (P P' y E gap : ℝ) (hg : 2*E<gap)
    (he : |y-P|≤E) (hsep : gap≤|P-P'|) : |y-P| < |y-P'| := by
  have ht := abs_sub_le P y P'
  rw [abs_sub_comm P y] at ht
  linarith

/-- The constant-size integer scan contains the true projected address. -/
theorem reconstruction_band (a b p q y E : ℝ) (hq : 0<q)
    (hp : |Real.sqrt 2-p/q|≤1/q^2) (hb : |b|≤8*q)
    (he : |y-(a+b*Real.sqrt 2)/2|≤E) (hE : 2*q*E≤1) :
    |2*q*y-(q*a+p*b)|≤9 := by
  have hid : 2*q*y-(q*a+p*b)=2*q*(y-(a+b*Real.sqrt 2)/2)+
      q*b*(Real.sqrt 2-p/q) := by field_simp; ring
  have h1 : |2*q*(y-(a+b*Real.sqrt 2)/2)|≤1 := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*q)]
    nlinarith
  have h2 : |q*b*(Real.sqrt 2-p/q)|≤8 := by
    rw [abs_mul,abs_mul,abs_of_pos hq]
    calc
      _ ≤ q*|b| *(1/q^2) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ q*(8*q)*(1/q^2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb hq.le) (by positivity)
      _ = 8 := by field_simp
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

theorem risk_budget (r : ℝ) : (r/4)^2+16*(r^2/64)=(5/16:ℝ)*r^2 := by ring

theorem critical_rate (lr logU C : ℝ) :
    -(3/2:ℝ)*(lr/2)+2*(lr/2+logU-lr)+C =
      (7/8:ℝ)*(-2*lr)+2*logU+C := by ring
end
end QuadraticAddress

#print axioms QuadraticAddress.sqrt_bounds
#print axioms QuadraticAddress.norm_identity
#print axioms QuadraticAddress.star_nonzero
#print axioms QuadraticAddress.norm_gap
#print axioms QuadraticAddress.pell_step
#print axioms QuadraticAddress.pell_growth
#print axioms QuadraticAddress.pell_error
#print axioms QuadraticAddress.modular_choice
#print axioms QuadraticAddress.address_cover
#print axioms QuadraticAddress.address_bounds
#print axioms QuadraticAddress.query_range
#print axioms QuadraticAddress.query_closure
#print axioms QuadraticAddress.query_coefficient_bound
#print axioms QuadraticAddress.query_value_bound
#print axioms QuadraticAddress.projection_spacing
#print axioms QuadraticAddress.quantized_target_error
#print axioms QuadraticAddress.guard
#print axioms QuadraticAddress.unique_nearest
#print axioms QuadraticAddress.reconstruction_band
#print axioms QuadraticAddress.risk_budget
#print axioms QuadraticAddress.critical_rate

#print axioms QuadraticAddress.address_identity
#print axioms QuadraticAddress.residual_floor
#print axioms QuadraticAddress.scan_guard

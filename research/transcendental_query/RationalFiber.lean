import Curvature
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.Real

namespace TranscendentalFiber
open A2Curvature MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- An exact Bezout certificate excludes every smaller-denominator collision. -/
theorem determinant_nonzero (p q u v k n : ℤ)
    (hn : 0<n) (hnq : n<q) (hb : u*p+v*q=1) : p*n-k*q≠0 := by
  intro hz
  let j : ℤ := u*k+v*n
  have he : n=q*j := by dsimp [j]; nlinarith [congrArg (fun x : ℤ => x*n) hb,congrArg (fun x : ℤ => x*u) hz]
  have hq : 0<q := by omega
  have hj : 0<j := by nlinarith
  have hj1 : 1≤j := by omega
  nlinarith

/-- A finite rational certificate proves a uniform gap for ALL bounded integers. -/
theorem certified_gap (τ M : ℝ) (p q u v k n : ℤ)
    (hM : 0<M) (hq : M<(q:ℝ)) (hb : u*p+v*q=1)
    (ha : |(q:ℝ)*τ-p|≤1/(2*M)) (hn : 0<n) (hnM : (n:ℝ)≤M) :
    1/(2*(q:ℝ))≤|(k:ℝ)-τ*n| := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hqr : (0:ℝ)<q := by linarith
  have hnq : n<q := by exact_mod_cast (show (n:ℝ)<q by linarith)
  have hd := determinant_nonzero p q u v k n hn hnq hb
  have hdR : (1:ℝ)≤|((p*n-k*q:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have hid : ((p*n-k*q:ℤ):ℝ) = (q:ℝ)*(τ*n-k)-((q:ℝ)*τ-p)*n := by push_cast; ring
  rw [hid] at hdR
  have ht:=abs_sub ((q:ℝ)*(τ*n-k)) (((q:ℝ)*τ-p)*n)
  rw [abs_mul,abs_of_pos hqr,abs_sub_comm (τ*n),abs_mul,abs_of_pos hnr] at ht
  have herr : |(q:ℝ)*τ-p| *(n:ℝ)≤1/2 := by
    have hh:=mul_le_mul ha hnM hnr.le (show 0≤1/(2*M) by positivity)
    have he : (1/(2*M))*M=(1:ℝ)/2 := by field_simp
    rwa [he] at hh
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(q:ℝ))).mpr
  nlinarith

/-- Signed floors, arbitrary offsets and any modulus; no discrete-source premise. -/
theorem residue_gap (x y Δ H : ℝ) (K : ℤ) (hΔ : 0<Δ)
    (hH : H=Δ*(K:ℝ)) (he : (⌊y/Δ⌋:ℤ)%K=(⌊x/Δ⌋:ℤ)%K) :
    ∃ n : ℤ, |(y-x)-H*n|≤Δ := by
  let n : ℤ := ⌊y/Δ⌋/K-⌊x/Δ⌋/K
  have hi : (⌊y/Δ⌋:ℤ)-⌊x/Δ⌋=K*n := by
    dsimp [n]
    linarith [Int.emod_add_mul_ediv (⌊y/Δ⌋:ℤ) K,Int.emod_add_mul_ediv (⌊x/Δ⌋:ℤ) K]
  have hir : (⌊y/Δ⌋:ℝ)-(⌊x/Δ⌋:ℝ)=(K:ℝ)*(n:ℝ) := by exact_mod_cast hi
  have hxlo := (le_div_iff₀ hΔ).mp (Int.floor_le (x/Δ))
  have hylo := (le_div_iff₀ hΔ).mp (Int.floor_le (y/Δ))
  have hxhi := (div_lt_iff₀ hΔ).mp (Int.lt_floor_add_one (x/Δ))
  have hyhi := (div_lt_iff₀ hΔ).mp (Int.lt_floor_add_one (y/Δ))
  refine ⟨n,?_⟩
  have hm := congrArg (fun t : ℝ => Δ*t) hir
  rw [hH,abs_le]
  constructor <;> nlinarith

theorem F_lipschitz {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hy : y ∈ Set.Icc (0:ℝ) (Real.log 2)) : |F 1 x-F 1 y|≤3*|x-y| := by
  have hf : ∀ z ∈ Set.Icc (0:ℝ) (Real.log 2), HasDerivWithinAt (F 1)
      (1+Real.exp z) (Set.Icc (0:ℝ) (Real.log 2)) z := by
    intro z hz
    have hid : F 1=id+Real.exp := by funext x; simp [F]
    rw [hid]
    exact ((hasDerivAt_id z).add (Real.hasDerivAt_exp z)).hasDerivWithinAt
  have hb : ∀ z ∈ Set.Icc (0:ℝ) (Real.log 2), ‖1+Real.exp z‖≤(3:ℝ) := by
    intro z hz
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0<1+Real.exp z)]
    have he:=Real.exp_le_exp.mpr hz.2
    rw [Real.exp_log (show (0:ℝ)<2 by norm_num)] at he
    linarith
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb (convex_Icc (0:ℝ) (Real.log 2)) hy hx

theorem alias_collapse (τ d H h Δ M g : ℝ) (p n : ℤ)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) (hH : 0<H) (hΔ : 0≤Δ)
    (hsmall : Δ<H) (hstep : Δ≤h) (hd : 0≤d) (hdh : d≤3*h)
    (hM : 4*h≤H*M) (hsep : 2*Δ<H*g)
    (hgap : ∀ k l : ℤ, 0<l → (l:ℝ)≤M → g≤|(k:ℝ)-τ*l|)
    (hz : |τ*d-H*p|≤Δ) (hf : |d-H*n|≤Δ) : d≤Δ := by
  have hfb:=abs_le.mp hf
  have hn0 : 0≤n := by
    by_contra hh
    have hn : n≤-1 := by omega
    have hnr : (n:ℝ)≤-1 := by exact_mod_cast hn
    nlinarith
  by_cases hn : 0<n
  · have hnM : (n:ℝ)≤M := by nlinarith
    have he : H*((p:ℝ)-τ*n)=τ*(d-H*n)-(τ*d-H*p) := by ring
    have ht:=abs_sub (τ*(d-H*n)) (τ*d-H*p)
    rw [abs_mul,abs_of_nonneg hτ.1] at ht
    have hb : H*|(p:ℝ)-τ*n|≤2*Δ := by
      rw [← abs_of_pos hH,← abs_mul,he]
      nlinarith [mul_le_mul_of_nonneg_left hf hτ.1,mul_le_mul_of_nonneg_right hτ.2 hΔ]
    have hbound:=mul_le_mul_of_nonneg_left (hgap p n hn hnM) hH.le
    linarith
  · have hn : n=0 := by omega
    simpa [hn,abs_of_nonneg hd] using hf

/-- Real nonlinear source, true target equality, arbitrary integer denominator D. -/
theorem ordered_target_fiber (τ s s' z z' H h Δ M g θz θf : ℝ) (K D : ℤ)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hs' : s' ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hss : s≤s') (hanchor : s'-s≤h) (hΔ : 0<Δ) (hH : 0<H)
    (hperiod : H=Δ*(K:ℝ)) (hsmall : Δ<H) (hstep : Δ≤h)
    (hM : 4*h≤H*M) (hsep : 2*Δ<H*g)
    (hgap : ∀ k l : ℤ, 0<l → (l:ℝ)≤M → g≤|(k:ℝ)-τ*l|)
    (htarget : target 1 τ s' z'=target 1 τ s z)
    (hz : (⌊(z'+θz)/Δ⌋:ℤ)%K=(⌊(z+θz)/Δ⌋:ℤ)%K)
    (hf : (⌊(F 1 s'+θf)/Δ⌋:ℤ)%(D*K)=(⌊(F 1 s+θf)/Δ⌋:ℤ)%(D*K)) :
    s'-s≤Δ := by
  obtain ⟨p,hp⟩ := residue_gap (z+θz) (z'+θz) Δ H K hΔ hperiod hz
  have hperiod' : H*(D:ℝ)=Δ*((D*K:ℤ):ℝ) := by rw [hperiod]; push_cast; ring
  obtain ⟨n,hn⟩ := residue_gap (F 1 s+θf) (F 1 s'+θf) Δ (H*D) (D*K) hΔ hperiod' hf
  let d := F 1 s'-F 1 s
  have hd0 : 0≤d := by dsimp [d,F]; nlinarith [Real.exp_le_exp.mpr hss]
  have hdh : d≤3*h := by
    have hh:=F_lipschitz hs' hs
    rw [abs_of_nonneg hd0,abs_of_nonneg (sub_nonneg.mpr hss)] at hh
    linarith
  have hz' : |τ*d-H*p|≤Δ := by
    have hid : (z'+θz)-(z+θz)=τ*d := by dsimp [d]; unfold target at htarget; nlinarith
    rwa [hid] at hp
  have hf' : |d-H*(D*n:ℤ)|≤Δ := by
    convert hn using 1 <;> dsimp [d] <;> push_cast <;> ring
  have hh:=alias_collapse τ d H h Δ M g p (D*n) hτ hH hΔ.le hsmall hstep hd0 hdh hM hsep hgap hz' hf'
  have he:=expanding (show (0:ℝ)≤1 by norm_num) (x:=s') (y:=s)
  rw [abs_of_nonneg (sub_nonneg.mpr hss),abs_of_nonneg hd0] at he
  linarith

theorem gaussian_reflection (y v a s : ℝ) (ν : ℝ≥0) :
    gaussianPDFReal (v-a*s) ν y=gaussianPDFReal (y+a*s) ν v := by
  have he : (y-(v-a*s))^2=(v-(y+a*s))^2 := by ring
  simp only [gaussianPDFReal,he]

theorem nuisance_integral (y a s : ℝ) (ν : ℝ≥0) (hν : ν≠0) :
    (∫⁻ v : ℝ, ENNReal.ofReal (gaussianPDFReal (v-a*s) ν y))=1 := by
  simp_rw [gaussian_reflection]
  exact lintegral_gaussianPDFReal_eq_one (y+a*s) hν

theorem per_message_budget (mass J Δ r : ℝ) (hJ0 : 0≤J) (hJ : J≤10)
    (hr : 0≤r) (hΔ : Δ≤r/8) (hm : mass≤J*4*Δ*(8*r)) : mass≤40*r^2 := by
  have h1:=mul_le_mul_of_nonneg_left hΔ (show 0≤J*32*r by positivity)
  have h2:=mul_le_mul_of_nonneg_right hJ (sq_nonneg r)
  nlinarith

theorem message_count (success N r : ℝ) (hg : (7/8:ℝ)≤success)
    (hm : success≤N*(40*r^2)) : (7:ℝ)/320≤N*r^2 := by nlinarith
end TranscendentalFiber
#print axioms TranscendentalFiber.determinant_nonzero
#print axioms TranscendentalFiber.certified_gap
#print axioms TranscendentalFiber.residue_gap
#print axioms TranscendentalFiber.F_lipschitz
#print axioms TranscendentalFiber.alias_collapse
#print axioms TranscendentalFiber.ordered_target_fiber
#print axioms TranscendentalFiber.gaussian_reflection
#print axioms TranscendentalFiber.nuisance_integral
#print axioms TranscendentalFiber.per_message_budget
#print axioms TranscendentalFiber.message_count

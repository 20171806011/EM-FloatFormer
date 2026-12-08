import Hierarchical

/-! Cross-multiplied scale inequalities for the eight-field encoder. All
variables belong to an arbitrary linearly ordered commutative ring. In
the real instantiation B²=rL with L=8 log(1/r); X=B^(1/3). The hypotheses
on K below are precisely the upper or lower halves of its floor choice. -/
namespace M3HierarchyScales
open Lean.Grind Std M3Hierarchical
attribute [local instance] Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Concrete decoder constants d=1/(100K), δ=9600KB and H=4Kδ. The
hypothesis 2048³K³B≤1 follows from K≤B^(-1/3)/2048. -/
theorem scales (K B σ d δ H : R) (hK : 2 ≤ K) (hB : 0 < B)
    (hσ : 0 ≤ σ ∧ σ ≤ B) (hd : 0<d) (hkd : 100*d*K = 1)
    (hδ : δ = 9600*K*B) (hH : H = 4*K*δ)
    (floorHi : 8589934592*(K*K*K*B) ≤ 1) :
    0 < δ ∧ 2*σ < d ∧ 8*d ≤ 1 ∧ 32*d*K ≤ 1 ∧ d*δ = 96*B ∧ 128*(H*H) < δ := by
  have hk : 0 < K := by grind
  have hk0 := le_of_lt hk
  have hB0 := le_of_lt hB
  have hkb := OrderedRing.mul_pos hk hB
  have hpos : 0 < δ := by rw [hδ]; grind
  have K1 := OrderedRing.mul_le_mul_of_nonneg_right (show 1 ≤ K by grind) hk0
  have K2 := OrderedRing.mul_le_mul_of_nonneg_right K1 hk0
  have K3 := OrderedRing.mul_le_mul_of_nonneg_right (show K ≤ K*K*K by grind) hB0
  have hp := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hk0 hk0) hk0) hB0
  have hσK := OrderedRing.mul_le_mul_of_nonneg_right hσ.2 hk0
  have h2s : 2*σ < d := by
    by_cases hh : 2*σ < d
    · exact hh
    · have bad := OrderedRing.mul_le_mul_of_nonneg_right (show d ≤ 2*σ by grind) hk0
      grind
  have hdK := OrderedRing.mul_le_mul_of_nonneg_left hK (le_of_lt hd)
  have kdB := congrArg (fun x:R => x*B) hkd
  have hId : d*δ = 96*B := by rw [hδ]; grind
  have tiny : 19660800*(K*K*K*B) < 1 := by grind
  have hh : 2048*(K*K)*δ < 1 := by rw [hδ]; grind
  have hs := OrderedRing.mul_lt_mul_of_pos_right hh hpos
  exact ⟨hpos,h2s,by grind,by grind,hId,by rw [hH]; grind⟩

/-- A common guard before wrapping. At 0 and d, E is small enough for
the fine integer. At 1 the small p-nuisance may be absorbed directly into
the error, so ordinary nearest coarse-center decoding works. -/
theorem guard_sizes (B r d δ H b f : R)
    (hd : 0<d) (hs : 8*d ≤ 1) (hp : 0 < δ) (hB : 0 ≤ B) (hr : 0 ≤ r ∧ r ≤ B)
    (hg : d*δ = 96*B) (hc : 128*(H*H) < δ)
    (hb : 16*b=B) (hf : 64*f=r) :
    4*(3*B+b+3*f+d*(H*H)) ≤ d*δ ∧
    100*(8*(3*B+b+3*f+H*H)) + 8*δ ≤ 100*δ := by
  have h1 := OrderedRing.mul_lt_mul_of_pos_left hc hd
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hs (le_of_lt hp)
  constructor <;> grind

/-- Residual target in the three queries is a convex combination of e_z
and -e_x. The bound applies to all t between zero and one. -/
theorem target_residual (t ex ez f : R) (ht : 0 ≤ t ∧ t ≤ 1)
    (hx : 0 ≤ ex ∧ ex ≤ f) (hz : 0 ≤ ez ∧ ez ≤ f) :
    band (ez-t*(ex+ez)) f := by
  have tc : 0 ≤ 1-t := by grind
  have u := OrderedRing.mul_le_mul_of_nonneg_left hz.2 tc
  have l := OrderedRing.mul_le_mul_of_nonneg_left hx.2 ht.1
  have h1 := OrderedRing.mul_nonneg ht.1 hx.1
  have h2 := OrderedRing.mul_nonneg tc hz.1
  have h3 := OrderedRing.mul_nonneg ht.1 (show 0 ≤ f by grind)
  have h4 := OrderedRing.mul_nonneg tc (show 0 ≤ f by grind)
  constructor <;> grind

/-- After clipping, squared-error cost on a bad read is bounded by 16.
The Gaussian tail estimate enters only as the supplied probability bound. -/
theorem mse_of_guard (r f fail mse : R) (hr : 0 ≤ r ∧ 8*r ≤ 1)
    (hf : 64*f = r) (tail : fail ≤ 2*(r*r*r*r))
    (budget : mse ≤ f*f+16*fail) : mse ≤ r*r := by
  have hr2 := OrderedRing.mul_nonneg hr.1 hr.1
  have hr3 := OrderedRing.mul_nonneg hr2 hr.1
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hr.2 hr2
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hr.2 hr3
  have ff := congrArg (fun x:R => x*x) hf
  grind

/-- For the direct coarse-only far decoder, the p-nuisance in a
normalized center is at most 1/100. A quarter-period of error suffices
to identify the sole digit l. Written with integer coefficients. -/
theorem far_coarse (l l' : Int) (σ y e : R) (hs : 8*σ ≤ 1)
    (he : 4*e ≤ 1) (hy : band (y-(1-σ)*(-(l:R))) e)
    (hy' : band (y-(1-σ)*(-(l':R))) e) : l=l' := by
  have hz : band ((0:R)-0) 0 := by constructor <;> grind
  have h := leading_digit (-l) (-l') (1-σ) (0:R) 0 y e 0 (by grind) (by grind) hz
    (by simpa [Ring.intCast_neg,Semiring.add_zero] using hy)
    (by simpa [Ring.intCast_neg,Semiring.add_zero] using hy')
  omega

private theorem power_mono (a b : R) (n : Nat) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ a^n ∧ a^n ≤ b^n := by
  have hb : 0 ≤ b := by grind
  induction n with
  | zero =>
    simp only [Semiring.pow_zero]
    exact ⟨le_of_lt OrderedRing.zero_lt_one,le_refl _⟩
  | succ n ih =>
    have ht := OrderedRing.mul_le_mul_of_nonneg_right ih.2 hb
    have hu := OrderedRing.mul_le_mul_of_nonneg_left hab ih.1
    simp only [Semiring.pow_succ]
    exact ⟨OrderedRing.mul_nonneg ih.1 ha,le_trans hu ht⟩

/-- The actual aggregate alphabet bound and K-floor bound imply
N^12 ε^11 ≤ (3072 C)^12 L² with ε=r² and L=8 log(1/r). This
contains the entire polynomial exponent and permits the logarithmic
limit to be read off separately. -/
theorem twelfth_power (N K r X B L C : R) (hN : 0 ≤ N) (hr : 0 < r)
    (hX : 0 ≤ X) (hK : 2 ≤ K)
    (floorLo : 1 ≤ 2048*(K+1)*X) (cub : X^3 = B) (guard : B*B = r*L)
    (alphabet : N*(r*r)*K ≤ C) :
    N^12*(r*r)^11 ≤ (3072*C)^12*(L*L) := by
  have hr2 := OrderedRing.mul_pos hr hr
  have nz := OrderedRing.mul_nonneg hN (le_of_lt hr2)
  have scale := OrderedRing.mul_le_mul_of_nonneg_right hK hX
  have f : 1 ≤ 3072*K*X := by grind
  have b₁ := OrderedRing.mul_le_mul_of_nonneg_left f nz
  have b₂ := OrderedRing.mul_le_mul_of_nonneg_right alphabet hX
  have bound : N*(r*r) ≤ (3072*C)*X := by grind
  have p := (power_mono _ _ 12 nz bound).2
  have xx : X^12 = (X^3 * X^3)*(X^3 * X^3) := by grind
  rw [cub,guard] at xx
  rw [CommSemiring.mul_pow N (r*r),CommSemiring.mul_pow (3072*C) X,xx] at p
  have heq : (r*r)^12 = (r*r)^11*(r*r) := Semiring.pow_succ _ _
  rw [heq] at p
  by_cases h : N^12*(r*r)^11 ≤ (3072*C)^12*(L*L)
  · exact h
  · have hl : (3072*C)^12*(L*L) < N^12*(r*r)^11 := by grind
    have ht := OrderedRing.mul_lt_mul_of_pos_right hl hr2
    grind


/-- Convert the centered signed sensor identity ('sensorCenter' in the
direct encoder) to an absolute guard in physical, unnormalized units.
The residuals ex,ey,ez are the three discarded nonnegative quantizer
remainders. The geometric Taylor estimate is supplied as a signed band. -/
theorem physical_guard (a D noise B b f ex ey ez tay H : R)
    (ha : 0 ≤ a ∧ a ≤ 1) (hD : 0 ≤ D ∧ D ≤ 3) (hB : 0 ≤ B)
    (hn : band noise B) (htay : band tay (H*H))
    (hx : 0 ≤ ex ∧ ex ≤ f) (hy : 0 ≤ ey ∧ ey ≤ b) (hz : 0 ≤ ez ∧ ez ≤ f) :
    band (D*noise + (ey+ez) - a*(ex+ez) + a*tay)
      (3*B+b+3*f+a*(H*H)) := by
  obtain ⟨al,au⟩ := ha
  obtain ⟨dl,du⟩ := hD
  obtain ⟨nl,nu⟩ := hn
  obtain ⟨tl,tu⟩ := htay
  have u1 := OrderedRing.mul_le_mul_of_nonneg_left nu dl
  have l1 := OrderedRing.mul_le_mul_of_nonneg_left nl dl
  have ub := OrderedRing.mul_le_mul_of_nonneg_right du hB
  have u2 := OrderedRing.mul_le_mul_of_nonneg_left tu al
  have l2 := OrderedRing.mul_le_mul_of_nonneg_left tl al
  have ea := target_residual a ex ez f ⟨al,au⟩ hx hz
  obtain ⟨el,eu⟩ := ea
  constructor <;> grind

/-- The nuisance in the coarse-only far read has at most one hundredth
of a normalized digit spacing. -/
theorem far_nuisance (K p : Int) (σ d : R)
    (hp : 0 ≤ p ∧ p ≤ K) (hd : 0 ≤ σ ∧ σ ≤ d)
    (hk : 100*d*(K:R) = 1) :
    0 ≤ (d-σ)*(p:R) ∧ 100*((d-σ)*(p:R)) ≤ 1 := by
  have p0 := OrderedRing.nonneg_intCast_of_nonneg (R := R) p hp.1
  have pd := OrderedRing.nonneg_intCast_of_nonneg (R := R) (K-p) (by omega)
  rw [Ring.intCast_sub] at pd
  have ds : 0 ≤ d-σ := by grind
  have d0 : 0 ≤ d := by grind
  have cc := OrderedRing.mul_nonneg ds p0
  have ck := OrderedRing.mul_nonneg d0 pd
  have sp := OrderedRing.mul_nonneg hd.1 p0
  exact ⟨cc,by grind⟩


#print axioms physical_guard
#print axioms far_nuisance
#print axioms far_coarse
#print axioms twelfth_power
#print axioms scales
#print axioms guard_sizes
#print axioms target_residual
#print axioms mse_of_guard
end M3HierarchyScales

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace ArbitraryRefinement

/-- Coordinates after fixing the original cache fields, exact remainders,
and circular period. The added label is not used in these identities. -/
def C (delta sigma p w : ℝ) : ℝ := delta*(w+sigma*p)
def U (delta sigma l p w : ℝ) : ℝ := delta*((1-sigma)*l+sigma*p+w)
def V (delta d p w : ℝ) : ℝ := delta*(w+d*p)

theorem pShift (delta sigma d l p w k : ℝ) :
    (C delta sigma (p+k) w - C delta sigma p w = delta*sigma*k) ∧
    (U delta sigma l (p+k) w - U delta sigma l p w = delta*sigma*k) ∧
    (V delta d (p+k) w - V delta d p w = delta*d*k) := by
  unfold C U V
  exact ⟨by ring,by ring,by ring⟩

theorem physicalFineCap (a ds dv : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : 0 ≤ ds) (h : ds ≤ dv) : |dv-a*ds| ≤ dv := by
  have h' := mul_le_mul_of_nonneg_right ha' hs
  rw [one_mul] at h'
  rw [abs_of_nonneg (by linarith : 0 ≤ dv-a*ds)]
  linarith [mul_nonneg ha hs]

theorem jointMeanDiameter (a dv ds K delta : ℝ)
    (ha : |a| ≤ 1) (hdv : |dv| ≤ K*delta) (hds : |ds| ≤ K*delta) :
    |dv-a*ds| ≤ 2*K*delta := by
  have H : |a*ds| ≤ K*delta := by
    rw [abs_mul]
    exact (by simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg ds) :
      |a| * |ds| ≤ |ds|).trans hds
  exact (abs_sub _ _).trans (by linarith)

theorem deltaLowerBounds (K h sig c0 : ℝ)
    (hK : 0 < K) (hs : 0 < sig) (hc : 0 ≤ c0)
    (hKh : c0 ≤ K^3*h) (hSig : 200*K*sig ≤ 1) :
    4000000*c0*sig^2 ≤ 100*K*h ∧ 20000*c0*sig ≤ 100*K^2*h := by
  have hc2 : c0/K^2 ≤ K*h := by
    apply (div_le_iff₀ (by positivity : 0 < K^2)).2
    calc
      c0 ≤ K^3*h := hKh
      _ = K*h*K^2 := by ring
  have hc1 : c0/K ≤ K^2*h := by
    apply (div_le_iff₀ hK).2
    calc
      c0 ≤ K^3*h := hKh
      _ = K^2*h*K := by ring
  have h1 : 200*sig ≤ 1/K := by
    apply (le_div_iff₀ hK).2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hSig
  have h2 := mul_le_mul h1 h1 (by positivity : 0 ≤ 200*sig)
    (by positivity : 0 ≤ 1/K)
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have h4 := mul_le_mul_of_nonneg_left h1 hc
  rw [show c0*((1/K)*(1/K)) = c0/K^2 by field_simp] at h3
  rw [show c0*(1/K) = c0/K by ring] at h4
  exact ⟨by nlinarith, by nlinarith⟩

theorem targetWSpread (delta sigma pwDiff wDiff r c : ℝ)
    (hd : 0 < delta) (hps : |sigma*pwDiff| ≤ 1/200)
    (hz : |delta*(wDiff+sigma*pwDiff)| ≤ c*r) :
    |wDiff| ≤ c*r/delta+1/200 := by
  have hh : |wDiff+sigma*pwDiff| ≤ c*r/delta := by
    rw [abs_mul, abs_of_pos hd] at hz
    exact (le_div_iff₀ hd).2 (by simpa [mul_comm] using hz)
  have he : wDiff = (wDiff+sigma*pwDiff)-sigma*pwDiff := by ring
  calc
    _ = |(wDiff+sigma*pwDiff)-sigma*pwDiff| := congrArg abs he
    _ ≤ |wDiff+sigma*pwDiff|+|sigma*pwDiff| := abs_sub _ _
    _ ≤ _ := add_le_add hh hps

theorem targetPSpread (delta sigma pDiff r c : ℝ)
    (hd : 0 < delta) (hs : 0 < sigma)
    (hz : |(delta*sigma)*pDiff| ≤ c*r) :
    |pDiff| ≤ c*r/(delta*sigma) := by
  rw [abs_mul, abs_of_pos (mul_pos hd hs)] at hz
  exact (le_div_iff₀ (mul_pos hd hs)).2 (by simpa [mul_comm] using hz)

theorem targetAndRisk (Q overlap error : ℝ) (h : 16*error < Q^2*overlap) :
    ¬ ∃ R R' : ℝ, R ≤ 8*error ∧ R' ≤ 8*error ∧ Q^2*overlap ≤ R+R' := by
  rintro ⟨R,R',A,B,H⟩
  linarith

/-- At most one retained p in every consecutive block of length B.
Picking arbitrary labels before this step does not require any regularity. -/
theorem separatedPSlots (A : Finset ℕ) (K B : ℕ) (hB : 0 < B) (hK : 0 < K)
    (hk : ∀ i ∈ A, i < K)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i < j → B ≤ j-i) :
    A.card ≤ (K-1)/B+1 := by
  rw [← Finset.card_range ((K-1)/B+1)]
  apply Finset.card_le_card_of_injOn (fun x => x/B)
  · intro a ha
    have h : a/B ≤ (K-1)/B := Nat.div_le_div_right (show a ≤ K-1 by have := hk a ha; omega)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  · have sameBlock : ∀ {i j : ℕ}, i/B=j/B → i<j → j-i<B := by
      intro i j he hij
      have a := Nat.mod_add_div i B
      have b := Nat.mod_add_div j B
      have bi := Nat.mod_lt i hB
      have bj := Nat.mod_lt j hB
      rw [he] at a
      omega
    intro i hi j hj he
    change i/B=j/B at he
    rcases lt_trichotomy i j with hh|hh|hh
    · exact False.elim (Nat.not_lt_of_ge (hsep i hi j hj hh) (sameBlock he hh))
    · exact hh
    · exact False.elim (Nat.not_lt_of_ge (hsep j hj i hi hh) (sameBlock he.symm hh))

theorem intervalSlots (A : Finset ℕ) (l w : ℕ)
    (h : ∀ p ∈ A, l ≤ p ∧ p ≤ l+w) : A.card ≤ w+1 := by
  have hs : A ⊆ Finset.Icc l (l+w) := fun p hp => Finset.mem_Icc.2 (h p hp)
  have hh := Finset.card_le_card hs
  rw [Nat.card_Icc] at hh
  omega

theorem normalizedTiny (K X C0 : ℝ) (hK : 1 ≤ K) (hX : 0 < X)
    (hc : 0 ≤ C0) (h : 1/X ≤ C0*K) :
    (1+K*X)*(1+1/X) ≤ (C0+2)*K*(1+X) := by
  have h' : X*(1/X)=1 := by field_simp
  have hn : 0 ≤ (C0+1)*K*X := by positivity
  have H : K*X*(1/X)=K := by rw [mul_assoc, h', mul_one]
  nlinarith [mul_nonneg (show 0 ≤ C0+1 by linarith) (mul_nonneg (by linarith : 0 ≤ K) hX.le)]

theorem noExtraLabelCost (K h r : ℝ) (hK : K ≠ 0) (hh : h ≠ 0) :
    (r/64)^2*(h/1536)/(64*K*(100*K*h)) =
          r^2/(40265318400*K^2) := by
  field_simp
  ring

theorem mediumNoiseWindow (x : ℝ) (hx : 0 ≤ x) :
    (x+1/(1+x))^2 ≤ x^2+3 := by
  have hc : 0 < 1+x := by linarith
  field_simp
  nlinarith [sq_nonneg x]

theorem logWindowScale (S sig ell k h D : ℝ) (hs : 0 < sig) (hS : 0 ≤ S)
    (hD : 2 ≤ D) (hk : 0 ≤ k*h) (hb : k*h ≤ S) (he : S^2 = sig^2*ell) :
    (k*h/(2*D*sig))^2/2 ≤ ell/32 := by
  have hd : 4*sig ≤ 2*D*sig := by nlinarith
  have hDP : 0 < 2*D*sig := by positivity
  have hsP : 0 < 4*sig := by positivity
  have hh : k*h/(2*D*sig) ≤ S/(4*sig) := by
    apply (div_le_div_iff₀ hDP hsP).2
    exact (mul_le_mul_of_nonneg_right hb hsP.le).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hd hS)
  have h0 : 0 ≤ k*h/(2*D*sig) := div_nonneg hk hDP.le
  have hh2 := mul_le_mul hh hh h0 (by positivity : 0 ≤ S/(4*sig))
  have he2 : (S/(4*sig))^2/2 = ell/32 := by
    field_simp
    nlinarith
  linarith

end ArbitraryRefinement
#print axioms ArbitraryRefinement.pShift
#print axioms ArbitraryRefinement.physicalFineCap
#print axioms ArbitraryRefinement.jointMeanDiameter
#print axioms ArbitraryRefinement.deltaLowerBounds
#print axioms ArbitraryRefinement.targetWSpread
#print axioms ArbitraryRefinement.targetPSpread
#print axioms ArbitraryRefinement.targetAndRisk
#print axioms ArbitraryRefinement.separatedPSlots
#print axioms ArbitraryRefinement.intervalSlots
#print axioms ArbitraryRefinement.normalizedTiny
#print axioms ArbitraryRefinement.noExtraLabelCost
#print axioms ArbitraryRefinement.mediumNoiseWindow
#print axioms ArbitraryRefinement.logWindowScale

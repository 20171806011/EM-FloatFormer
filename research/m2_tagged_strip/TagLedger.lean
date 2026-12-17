import Std
/-!
Algebra over a linearly ordered field, not numeric sampling. The finite conditional
moment identities model arbitrary finite weighted observation fibres. The
continuous score/Fourier estimate and the probability-integral assembly are
written proofs, NOT an end-to-end formal continuous theorem.
-/
namespace EMTagLedger
open Lean Grind Std

section Algebra
variable {R : Type} [Field R]
def total {ι : Type} (xs : List ι) (f : ι → R) : R :=
  xs.foldr (fun x acc => f x + acc) 0

theorem shiftedSq {ι : Type} (xs : List ι) (w v : ι → R) (b : R) :
    total xs (fun i => w i * (v i-b)^2) =
    total xs (fun i => w i * (v i)^2) - 2*b*total xs (fun i => w i*v i)
          + b^2 * total xs w := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih => simp only [total,List.foldr_cons] at *; grind

theorem optimalWithinFibre {ι : Type} (xs : List ι) (w v : ι → R) (m b : R)
    (hm : total xs w * m = total xs (fun i => w i * v i)) :
    total xs (fun i => w i * (v i-b)^2) =
    total xs (fun i => w i * (v i-m)^2) + total xs w * (b-m)^2 := by
  rw [shiftedSq, shiftedSq]; grind

theorem secondMoment {ι : Type} (xs : List ι) (w g c : ι → R) (d : R) :
    total xs (fun i => w i * (c i-d*g i)^2) =
      total xs (fun i => w i * (c i)^2) + d^2 * total xs (fun i => w i * (g i)^2)
      - 2*d*total xs (fun i => w i*c i*g i) := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih => simp only [total,List.foldr_cons] at *; grind

theorem scoreCurvatureSplit {ι : Type} (xs : List ι) (w g c : ι → R) (d H C : R)
    (hm : total xs (fun i => w i*(c i-d*g i)) = total xs w * (C-d*H))
    (hc : total xs (fun i => w i*c i) = total xs w*C) :
    total xs (fun i => w i*((c i-d*g i)-(C-d*H))^2) =
      total xs (fun i => w i*(c i-C)^2)
      + d^2*(total xs (fun i => w i*(g i)^2)-total xs w*H^2)
      + 2*d*(total xs w*H*C-total xs (fun i => w i*c i*g i)) := by
  rw [shiftedSq, shiftedSq, secondMoment]; grind

/-- Symmetric residual pairs retain their full squared-error cost independently of a
tag- or measurement-dependent offset in the estimate. -/
theorem symmetricPair (w e b : R) :
    w*(e-b)^2 + w*(-e-b)^2 = 2*w*e^2 + 2*w*b^2 := by grind

theorem oppositeTag (w beta : R) (h : 2*w = 1+beta) :
    w - (1-w) = beta := by grind

theorem tagLossPolynomial {ι : Type} (xs : List ι) (w E k : ι → R) (a : R) :
    total xs (fun i => w i*(E i-a*k i)^2) =
        total xs (fun i => w i*(E i)^2) - 2*a*total xs (fun i => w i*E i*k i)
          + a^2*total xs (fun i => w i*(k i)^2) := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih => simp only [total,List.foldr_cons] at *; grind
end Algebra

section Order
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem scoreInterior (mass cost q den : R) (h : cost*den ≤ q) (hd : 0 ≤ cost)
    (hm : mass ≤ den) : cost*mass ≤ q := by
  have hh := OrderedRing.mul_le_mul_of_nonneg_left hm hd; grind

theorem generalRateDichotomy (x y z : R) (h : x ≤ y+z) : x ≤ 2*y ∨ x ≤ 2*z := by grind

theorem normalizedCrossAbsorption (x y : R) :
    2*x*y ≤ x^2+y^2 := by
  have h : 0 ≤ (x-y)^2 := OrderedRing.sq_nonneg
  grind

/-- For power-law coordinates h=r^a, Δ=r^b: h² ≲ Δ, Δ² ≲ r³/h,
and N ≳ (hΔ)^-1. Degree is with respect to ε=r². -/
theorem unstripPower (a b n : R) (hb : b≤2*a) (hs : 3-a≤2*b) (hn : a+b≤n) :
    9≤5*n := by grind

/-- If Δ² ≲ r² p, p ≲ Nr² and h² ≲ Δ. -/
theorem stripPower (a b z n : R) (hb : b≤2*a) (hs : 2+z≤2*b)
    (hc : 2-z≤n) (hn : a+b≤n) : 12≤7*n := by grind

/-- At N=O(r^(-12/7)), the pure-score alternative is impossible, and the
direct stripe must have mass exponent at most 2/7. -/
theorem priceAtFrontier (a b z n : R) (hb : b≤2*a) (hn : a+b≤n)
    (ht : 7*n≤12) (hs : 3-a≤2*b ∨ 2+z≤2*b) : 7*z≤2 := by
  rcases hs with h|h
  · have := unstripPower a b n hb h hn; grind
  · grind

/-- Lower bound on the variance from two separated posterior quarters.  The
input is the integral of the two oriented pair events; all variables live in a
linearly ordered field. -/
theorem posteriorQuarterCost (mass pair gap cost : R)
    (hpr : mass^2≤pair)
    (hv : pair * gap^2 ≤ cost) : mass^2 * gap^2 ≤ cost := by
  have hsq : 0 ≤ gap^2 := OrderedRing.sq_nonneg
  have := OrderedRing.mul_le_mul_of_nonneg_right hpr hsq
  grind

/-- Pointwise proof of the cap-cost alternative for nonuniform bins:
v is the normalized benefit, x the resolution loss, y the message cost.
The dichotomy is obtained by splitting at Δ = r / sqrt(η). -/
theorem localCutoff (v x y : R) (hv : v≤x ∨ v≤y) (hx : 0≤x) (hy : 0≤y) :
    v≤x+y := by grind

/-- Pointwise ledger bounds can be averaged with arbitrary nonnegative source
masses; there is no worst-bin feasibility assumption. -/
theorem weightedLocalCutoff {ι : Type} (xs : List ι) (w v x y : ι → R)
    (hw : ∀ i, 0≤w i) (hxy : ∀ i, v i ≤ x i + y i) :
    total xs (fun i => w i*v i) ≤ total xs (fun i => w i*x i)
                                   + total xs (fun i => w i*y i) := by
  induction xs with
  | nil => simp [total]; grind
  | cons i xs ih =>
    have hm := OrderedRing.mul_le_mul_of_nonneg_left (hxy i) (hw i)
    simp only [total, List.foldr_cons] at *; grind

/-- Summing over bins and absorbing a small part of their quantizer/curvature
budget. The error X includes the r^(8/3) boundary remainder. -/
theorem globalAbsorb (B P S X N : R) (hb : B≤P+S+X)
    (hc : 2*S≤B+N) : B≤2*P+N+2*X := by grind

/-- Final powers: B ≥ c N^(-4/3) and B ≤ C(N r^4 + r^(8/3)).
This certificate handles either leading summand; the README gives the
non-power-law count argument as well. -/
theorem nonuniformExp (n b : R) (hlo : 3*b≤4*n)
    (hup : 4-n≤b ∨ 8≤3*b) : 12≤7*n := by grind

/-- Exact fine-versus-coarse cost exponents with w=r^(2/7): let x=r^(1/7).
At every t the active-source saving pays both positive approximation terms. -/
theorem fineBandRisk (risk baseline Pf penalty saving r2 : R)
    (hb : baseline ≤ r2) (hr : risk≤baseline+penalty-saving)
    (hp : 4096*penalty≤2*Pf) (hs : Pf≤576*saving) (hf : 0<Pf) : risk<r2 := by grind

/-- After quantizer loss, finite-codebook cost, and the lower-order boundary
remainder each pay at most a prescribed fraction, the fine-source share
must pay a nonvanishing part of the global risk budget. -/
theorem fineMassNeeded (B rare quant cost edge : R)
    (budget : B≤rare+quant+cost+edge)
    (hq : 8*quant≤B) (hc : 8*cost≤B) (he : 4*edge≤B) : B≤2*rare := by grind

/-- If three excluded tails each cost at most one eighth of the known
small-anchor source mass, the simultaneously two-scale core has positive mass. -/
theorem pruneFineCore (all core largeDelta smallDelta smallAnchor : R)
    (cover : all≤core+largeDelta+smallDelta+smallAnchor)
    (h1 : 8*largeDelta≤all) (h2 : 8*smallDelta≤all)
    (h3 : 8*smallAnchor≤all) : 5*all≤8*core := by grind

end Order
section Balances
variable {R : Type} [Field R]
theorem attainableNoStripLedger (x : R) : (x^6)^2=(x^3)^4 ∧ (x^5)^3=x^3*(x^6)^2
    ∧ x^3*x^6=x^9 := by grind

theorem attainableStripLedger (x : R) : (x^8)^2=(x^7)^2*x^2 ∧ (x^4)^2=x^8
    ∧ x^4*x^8=x^12 := by grind

end Balances
end EMTagLedger
#print axioms EMTagLedger.shiftedSq
#print axioms EMTagLedger.optimalWithinFibre
#print axioms EMTagLedger.secondMoment
#print axioms EMTagLedger.scoreCurvatureSplit
#print axioms EMTagLedger.symmetricPair
#print axioms EMTagLedger.oppositeTag
#print axioms EMTagLedger.tagLossPolynomial
#print axioms EMTagLedger.scoreInterior
#print axioms EMTagLedger.generalRateDichotomy
#print axioms EMTagLedger.normalizedCrossAbsorption
#print axioms EMTagLedger.unstripPower
#print axioms EMTagLedger.stripPower
#print axioms EMTagLedger.priceAtFrontier
#print axioms EMTagLedger.attainableNoStripLedger
#print axioms EMTagLedger.attainableStripLedger

#print axioms EMTagLedger.posteriorQuarterCost
#print axioms EMTagLedger.localCutoff
#print axioms EMTagLedger.weightedLocalCutoff
#print axioms EMTagLedger.globalAbsorb
#print axioms EMTagLedger.nonuniformExp
#print axioms EMTagLedger.fineBandRisk

#print axioms EMTagLedger.fineMassNeeded
#print axioms EMTagLedger.pruneFineCore

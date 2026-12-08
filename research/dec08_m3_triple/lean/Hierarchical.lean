import Std

/-! Two levels of digit precision for the moving queries 0, σ, 1.
The physical sensor is scaled by its tangent normalization and grid step.
Integer digits are cast to an arbitrary linearly ordered commutative ring.
All comparisons concern the same one read; no later physical observation
is required to select a second digit. -/
namespace M3Hierarchical

open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Ring.intCast

def band (x e : R) : Prop := -e ≤ x ∧ x ≤ e

def U (σ l p w : R) := (1-σ)*l + σ*p + w
def Z (σ p w : R) := σ*p + w
def V (d p w : R) := w + d*p

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Center identities in normalized units for both actions and targets. -/
theorem projections (σ d l p w : R) :
    V d p w = w+d*p ∧
    V d p w - d*U σ l p w = (1-d)*w+d*(1-σ)*(p-l) ∧
    V d p w - U σ l p w = (1-σ)*(-l)+(d-σ)*p ∧
    Z σ p w - σ*U σ l p w = (1-σ)*w+σ*(1-σ)*(p-l) ∧
    Z σ p w - U σ l p w = (1-σ)*(-l) := by
  unfold V U Z
  constructor <;> try rfl
  exact ⟨by grind,by grind,by grind,by grind⟩

/-- Integer casts separated by less than one coincide. -/
theorem integer_gap (x y : Int) (A : R) (hA : 0 < A) (h : x ≠ y) :
    A ≤ A*((x:R)-(y:R)) ∨ A*((x:R)-(y:R)) ≤ -A := by
  by_cases hh : y < x
  · have hp := OrderedRing.nonneg_intCast_of_nonneg (R := R) (x-y-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_sub,Ring.intCast_one] at hp
    have hv := OrderedRing.mul_le_mul_of_nonneg_left hp (le_of_lt hA)
    exact Or.inl (by grind)
  · have hp := OrderedRing.nonneg_intCast_of_nonneg (R := R) (y-x-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_sub,Ring.intCast_one] at hp
    have hv := OrderedRing.mul_le_mul_of_nonneg_left hp (le_of_lt hA)
    exact Or.inr (by grind)

/-- Enclosures for a common observed value identify a leading integer
whose spacing dominates the residual ranges plus twice the read error. -/
theorem leading_digit (x x' : Int) (A b b' y e T : R)
    (hA : 0 < A) (hgap : T+2*e < A) (hr : band (b-b') T)
    (hy : band (y-(A*(x:R)+b)) e) (hy' : band (y-(A*(x':R)+b')) e) : x = x' := by
  by_cases hh : x=x'
  · exact hh
  · have h := integer_gap x x' A hA hh
    obtain ⟨bl,bu⟩ := hr
    obtain ⟨yl,yu⟩ := hy
    obtain ⟨yl',yu'⟩ := hy'
    rcases h with h | h <;> grind

/-- When the leading digit is known, reconstruction of the finer
coordinate costs only its own spacing. -/
theorem fine_digit (p p' : Int) (A b y e : R) (hA : 0 < A) (hg : 2*e < A)
    (hy : band (y-(b+A*(p:R))) e) (hy' : band (y-(b+A*(p':R))) e) : p = p' := by
  have hz : band (b-b) (0:R) := by constructor <;> grind
  apply leading_digit p p' A b b y e 0 hA (by grind) hz
  · simpa [Semiring.add_comm] using hy
  · simpa [Semiring.add_comm] using hy'

private theorem cast_bounds (K x x' : Int) (hx : 0 ≤ x ∧ x ≤ K)
    (hx' : 0 ≤ x' ∧ x' ≤ K) : band ((x:R)-(x':R)) (K:R) := by
  have h1 := OrderedRing.nonneg_intCast_of_nonneg (R := R) (K-x+x') (by omega)
  have h2 := OrderedRing.nonneg_intCast_of_nonneg (R := R) (K+x-x') (by omega)
  rw [Ring.intCast_add,Ring.intCast_sub] at h1
  rw [Ring.intCast_sub,Ring.intCast_add] at h2
  constructor <;> grind

private theorem scale_band (x b c : R) (hc : 0 ≤ c) (h : band x b) :
    band (c*x) (c*b) := by
  obtain ⟨lo,hi⟩ := h
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left lo hc
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hi hc
  constructor <;> grind

/-- At zero the target needs (w,p), with coefficient σ on p. -/
theorem at_zero (p p' w w' K : Int) (d e y : R)
    (hp : 0 ≤ p ∧ p ≤ K) (hp' : 0 ≤ p' ∧ p' ≤ K)
    (hd : 0<d) (ds : 8*d ≤ 1) (dk : 32*d*(K:R) ≤ 1) (he : 4*e ≤ d)
    (hy : band (y - ((w:R)+d*(p:R))) e)
    (hy' : band (y - ((w':R)+d*(p':R))) e) : w=w' ∧ p=p' := by
  have hspan := scale_band _ _ d (le_of_lt hd) (cast_bounds (R := R) K p p' hp hp')
  have hspan' : band (d*(p:R)-d*(p':R)) (d*(K:R)) := by
    have heq : d*(p:R)-d*(p':R) = d*((p:R)-(p':R)) := by grind
    rw [heq]; exact hspan
  have hw := leading_digit w w' 1 (d*(p:R)) (d*(p':R)) y e (d*(K:R))
    OrderedRing.zero_lt_one (by grind) hspan'
    (by simpa [Semiring.one_mul] using hy) (by simpa [Semiring.one_mul] using hy')
  subst w'
  exact ⟨rfl, fine_digit p p' d (w:R) y e hd (by grind) hy hy'⟩

/-- At σ only w and the signed difference p-l are decoded. Distinct
tuples with the same difference are allowed. -/
theorem at_near (p p' l l' w w' K : Int) (σ d e y : R)
    (hp : 0 ≤ p ∧ p ≤ K) (hp' : 0 ≤ p' ∧ p' ≤ K)
    (hl : 0 ≤ l ∧ l ≤ K) (hl' : 0 ≤ l' ∧ l' ≤ K)
    (hd : 0<d) (ds : 8*d ≤ 1) (dk : 32*d*(K:R) ≤ 1) (he : 4*e ≤ d)
    (hs : 0≤σ ∧ σ≤d)
    (hy : band (y - ((1-d)*(w:R)+d*(1-σ)*((p:R)-(l:R)))) e)
    (hy' : band (y - ((1-d)*(w':R)+d*(1-σ)*((p':R)-(l':R)))) e) :
    w=w' ∧ p-l=p'-l' := by
  let f := d*(1-σ)
  have hp₁ := cast_bounds (R := R) K p p' hp hp'
  have hl₁ := cast_bounds (R := R) K l l' hl hl'
  obtain ⟨pl,pu⟩ := hp₁
  obtain ⟨ll,lu⟩ := hl₁
  obtain ⟨s0,sd⟩ := hs
  have dsig := OrderedRing.mul_le_mul_of_nonneg_left (show 8*σ ≤ 1 by grind) (le_of_lt hd)
  have ds0 := OrderedRing.mul_nonneg (le_of_lt hd) s0
  have hf : 0 < f := by dsimp [f]; grind
  have hfd : f ≤ d := by dsimp [f]; grind
  have hdu : band (((p:R)-(l:R))-((p':R)-(l':R))) (2*(K:R)) := by constructor <;> grind
  have hspan := scale_band _ _ f (le_of_lt hf) hdu
  have hspan' : band (f*((p:R)-(l:R))-f*((p':R)-(l':R))) (2*f*(K:R)) := by
    have eq₁ : f*((p:R)-(l:R))-f*((p':R)-(l':R)) = f*(((p:R)-(l:R))-((p':R)-(l':R))) := by grind
    have eq₂ : 2*f*(K:R) = f*(2*(K:R)) := by grind
    rw [eq₁,eq₂]; exact hspan
  have hk := OrderedRing.nonneg_intCast_of_nonneg (R := R) K (by omega)
  have hfk := OrderedRing.mul_le_mul_of_nonneg_right hfd hk
  have hw := leading_digit w w' (1-d) (f*((p:R)-(l:R))) (f*((p':R)-(l':R))) y e (2*f*(K:R))
    (by grind) (by grind) hspan' hy hy'
  subst w'
  have hgf : 2*e < f := by dsimp [f]; grind
  exact ⟨rfl, fine_digit (p-l) (p'-l') f ((1-d)*(w:R)) y e hf hgf
    (by simpa [Ring.intCast_sub] using hy) (by simpa [Ring.intCast_sub] using hy')⟩

/-- At one only l is needed. The much larger coarse read error e is
allowed here; the perturbation from every p digit remains small. -/
theorem at_far (p p' l l' K : Int) (σ d e y : R)
    (hp : 0 ≤ p ∧ p ≤ K) (hp' : 0 ≤ p' ∧ p' ≤ K)
    (hd : 0 ≤ σ ∧ σ ≤ d) (ds : 8*d ≤ 1) (dk : 32*d*(K:R) ≤ 1) (he : 8*e ≤ 1)
    (hy : band (y - ((1-σ)*(-(l:R))+(d-σ)*(p:R))) e)
    (hy' : band (y - ((1-σ)*(-(l':R))+(d-σ)*(p':R))) e) : l=l' := by
  obtain ⟨s0,sd⟩ := hd
  have hds : 0 ≤ d-σ := by grind
  have hspan := scale_band _ _ (d-σ) hds (cast_bounds (R := R) K p p' hp hp')
  have hspan' : band ((d-σ)*(p:R)-(d-σ)*(p':R)) ((d-σ)*(K:R)) := by
    have eq : (d-σ)*(p:R)-(d-σ)*(p':R) = (d-σ)*((p:R)-(p':R)) := by grind
    rw [eq]; exact hspan
  have hk := OrderedRing.nonneg_intCast_of_nonneg (R := R) K (by omega)
  have hsc := OrderedRing.mul_nonneg s0 hk
  have h := leading_digit (-l) (-l') (1-σ) ((d-σ)*(p:R)) ((d-σ)*(p':R)) y e ((d-σ)*(K:R))
    (by grind) (by grind) hspan'
    (by simpa [Ring.intCast_neg] using hy) (by simpa [Ring.intCast_neg] using hy')
  omega

#print axioms projections
#print axioms integer_gap
#print axioms leading_digit
#print axioms fine_digit
#print axioms at_zero
#print axioms at_near
#print axioms at_far
end M3Hierarchical

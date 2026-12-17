import Std
namespace MeterStability

/- Rational laws and grid nodes can be cleared to integer atom weights and widths.
   Scan in order. f is the CDF gap, g its primitive, L the scanned length,
   W the area under |f|, E the area under f². A and B are the atomic masses,
   P and Q the two atom-weighted primitive sums. -/
inductive Scan (lo hi : Int) : Int → Int → Int → Int → Int → Int → Int → Int → Int → Prop
  | start (al : lo ≤ 0) (ah : 0 ≤ hi) : Scan lo hi 0 0 0 0 0 0 0 0 0
  | jump {f g L W E A B P Q a b : Int}
      (tail : Scan lo hi f g L W E A B P Q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Scan lo hi (f+a-b) g L W E (A+a) (B+b) (P+g*a) (Q+g*b)
  | move {f g L W E A B P Q t : Int}
      (tail : Scan lo hi f g L W E A B P Q) (ht : 0 ≤ t)
      (hl : lo ≤ g+t*f) (hh : g+t*f ≤ hi) :
      Scan lo hi f (g+t*f) (L+t) (W+t*f.natAbs) (E+t*(f*f)) A B P Q

variable {lo hi f g L W E A B P Q : Int}

theorem bounds (s : Scan lo hi f g L W E A B P Q) : lo ≤ g ∧ g ≤ hi := by
  induction s with
  | start a b => exact ⟨a,b⟩
  | jump _ _ _ ih => exact ih
  | move _ _ a b _ => exact ⟨a,b⟩

theorem ibp (s : Scan lo hi f g L W E A B P Q) : E = f*g + Q - P := by
  induction s with
  | start _ _ => decide
  | jump _ _ _ ih => grind
  | move _ _ _ _ ih => grind

theorem atomBounds (s : Scan lo hi f g L W E A B P Q) : lo*A ≤ P ∧ Q ≤ hi*B := by
  induction s with
  | start _ _ => simp
  | jump s ha hb ih =>
    have a := Int.mul_le_mul_of_nonneg_right (bounds s).1 ha
    have b := Int.mul_le_mul_of_nonneg_right (bounds s).2 hb
    grind
  | move _ _ _ _ ih => exact ih

theorem squareNonneg (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]
  omega

theorem squareIntegral (s : Scan lo hi f g L W E A B P Q) (r k : Int) :
    0 ≤ r*r*E - 2*r*k*W + k*k*L := by
  induction s with
  | start _ _ => simp
  | jump _ _ _ ih => exact ih
  | @move f g L W E A B P Q t _ ht _ _ ih =>
    have hg : (f.natAbs : Int) * (f.natAbs : Int) = f*f := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    have z := Int.mul_nonneg ht (squareNonneg (r*(f.natAbs : Int) - k))
    have z' := Int.add_nonneg ih z
    have eq :
        r*r*(E+t*(f*f)) - 2*r*k*(W+t*f.natAbs) + k*k*(L+t) =
        (r*r*E - 2*r*k*W + k*k*L) +
          t*((r*(f.natAbs : Int)-k)*(r*(f.natAbs : Int)-k)) := by
      rw [← hg]
      grind
    rw [eq]
    exact z'

theorem cauchy (s : Scan lo hi f g L W E A B P Q) (hl : 0 < L) : W*W ≤ L*E := by
  have c := squareIntegral s L W
  apply Int.le_of_mul_le_mul_left _ hl
  grind

theorem closedEnergy (s : Scan lo hi 0 0 L W E A B P Q) : E = Q-P := by
  simpa using ibp s

theorem oscillationBound {M : Int} (s : Scan lo hi 0 0 L W E M M P Q)
    (hl : 0 < L) : W*W ≤ L*((hi-lo)*M) := by
  apply Int.le_trans (cauchy s hl)
  apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt hl)
  have a := atomBounds s
  have b := closedEnergy s
  grind

theorem lossBound {D : Int} (s : Scan lo hi 0 0 L W E A B P Q)
    (hl : 0 < L) (hp : -D ≤ P) (hq : Q ≤ D) : W*W ≤ L*(2*D) := by
  apply Int.le_trans (cauchy s hl)
  apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt hl)
  rw [closedEnergy s]
  omega

/- Two auxiliary finite steps: the folded excursion and the hinge envelope. -/
theorem foldedExcursion (h x y : Int) (hx : -h ≤ x ∧ x ≤ h)
    (hy : -h ≤ y ∧ y ≤ h) :
    ((x.natAbs : Int) - y.natAbs).natAbs ≤ (x-y).natAbs ∧
    (((x.natAbs : Int) - y.natAbs).natAbs : Int) ≤ 2*h - (x-y).natAbs := by
  omega

theorem twoLeg (w₁ w₂ h : Int) (a : (h.natAbs : Int) ≤ w₁)
    (b : (h.natAbs : Int) ≤ w₂) : 2 * (h.natAbs : Int) ≤ w₁+w₂ := by omega

theorem lineDrop (a b lam t x N : Int) :
    (N-x)*(a+lam*t) + x*(b-lam*(N-t)) - ((N-x)*a + x*b) =
      lam*N*(t-x) := by grind

theorem endpointFeasible (m u v a b : Int)
    (hu : 0 ≤ u ∧ u ≤ m) (hv : 0 ≤ v ∧ v ≤ m)
    (ha : 0 ≤ a ∧ a ≤ u) (hb : 0 ≤ b ∧ b ≤ v) :
    0 ≤ a ∧ a ≤ m ∧ 0 ≤ m-b ∧ m-b ≤ m := by omega

#print axioms bounds
#print axioms squareNonneg
#print axioms ibp
#print axioms atomBounds
#print axioms squareIntegral
#print axioms cauchy
#print axioms closedEnergy
#print axioms oscillationBound
#print axioms lossBound
#print axioms foldedExcursion
#print axioms twoLeg
#print axioms lineDrop
#print axioms endpointFeasible
end MeterStability

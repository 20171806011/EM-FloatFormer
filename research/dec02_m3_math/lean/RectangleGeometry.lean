import Std

namespace M3Rectangles

section Ordered
open Std Lean.Grind
variable {S : Type} [CommRing S] [LE S] [LT S] [LawfulOrderLT S]
  [IsLinearOrder S] [OrderedRing S]

/-- Four noisy, additively separated labels allow only four error radii of
mixed drift.  The integral lower bound on that drift is analytic. -/
theorem four_corner (a b c d x X y Y e : S)
    (h1 : -e ≤ a-(x-y) ∧ a-(x-y) ≤ e)
    (h2 : -e ≤ b-(X-y) ∧ b-(X-y) ≤ e)
    (h3 : -e ≤ c-(x-Y) ∧ c-(x-Y) ≤ e)
    (h4 : -e ≤ d-(X-Y) ∧ d-(X-Y) ≤ e) :
    -(4*e) ≤ a-b-c+d ∧ a-b-c+d ≤ 4*e := by
  obtain ⟨_,_⟩ := h1
  obtain ⟨_,_⟩ := h2
  obtain ⟨_,_⟩ := h3
  obtain ⟨_,_⟩ := h4
  constructor <;> grind

/-- The factor d in the rectangle area constraint cancels the inverse d
in the sensor window count after multiplication by the side threshold. -/
theorem opposite_window (d v u n C W K : S)
    (hd : 0 < d) (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hwindow : d*W ≤ C*v) (hmixed : v*u ≤ K*n*d) :
    W*u ≤ C*K*n := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hwindow hu
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hmixed hC
  have h3 : d*(W*u) ≤ d*(C*K*n) := by grind
  by_cases h : W*u ≤ C*K*n
  · exact h
  · have lt : C*K*n < W*u := by grind
    have doubled := OrderedRing.mul_lt_mul_of_pos_left lt hd
    grind

/-- On a shear rectangle order its two coordinates independently so the
smallest nominal argument is s, and the other arguments are s+X, s+Y,
s+X+Y.  If S0=exp(s), EX=exp(X), EY=exp(Y), the only analytic inputs
are the exponential addition law and exp(t) ≥ 1+t for t ≥ 0. -/
theorem exponential_mixed (s X Y S0 EX EY c : S)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) (hs : c ≤ S0)
    (hex : 1+X ≤ EX) (hey : 1+Y ≤ EY) :
    c*X*Y ≤ (s+S0) - (s+X+S0*EX) - (s+Y+S0*EY)
                    + (s+X+Y+S0*EX*EY) := by
  have ex : X ≤ EX-1 := by grind
  have ey : Y ≤ EY-1 := by grind
  have xlo : 0 ≤ EX-1 := by grind
  have ylo : 0 ≤ EY-1 := by grind
  have xylo := OrderedRing.mul_nonneg xlo ylo
  have a := OrderedRing.mul_le_mul_of_nonneg_right ex hY
  have b := OrderedRing.mul_le_mul_of_nonneg_left ey xlo
  have ab : X*Y ≤ (EX-1)*(EY-1) := by grind
  have z := OrderedRing.mul_le_mul_of_nonneg_left ab hc
  have zz := OrderedRing.mul_le_mul_of_nonneg_right hs xylo
  grind

/-- Mixed drift bounded by four additive-label errors, combined with the
positive mixed drift of the actual curved target. -/
theorem exponential_rectangle (s X Y S0 EX EY c x x' y y' e : S)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) (hs : c ≤ S0)
    (hex : 1+X ≤ EX) (hey : 1+Y ≤ EY)
    (h0 : -e ≤ (s+S0)-(x-y) ∧ (s+S0)-(x-y) ≤ e)
    (h1 : -e ≤ (s+X+S0*EX)-(x'-y) ∧ (s+X+S0*EX)-(x'-y) ≤ e)
    (h2 : -e ≤ (s+Y+S0*EY)-(x-y') ∧ (s+Y+S0*EY)-(x-y') ≤ e)
    (h3 : -e ≤ (s+X+Y+S0*EX*EY)-(x'-y') ∧
          (s+X+Y+S0*EX*EY)-(x'-y') ≤ e) : c*X*Y ≤ 4*e := by
  have hm := exponential_mixed s X Y S0 EX EY c hX hY hc hs hex hey
  have hu := (four_corner _ _ _ _ x x' y y' e h0 h1 h2 h3).2
  grind

end Ordered

/-- Eliminate the number of rows and columns in a height group. The second
hypothesis is the squared optimized window estimate R ≤ C E sqrt(A n).
Combining with the far sensor cap yields the integral-power bound with
exponents 9 and 4, independently of the action difference. -/
theorem group_moment (E A n R K B : Int) (hE : 0 < E) (hA : 0 ≤ A)
    (hn : 0 ≤ n) (hB : 0 ≤ B)
    (hm : E^4 ≤ A^4*R) (hR : R^2 ≤ K*E^2*A*n)
    (hcap : E ≤ B*n) :
    E^9 ≤ K*B^3 * A^9 * n^4 := by
  have E4 : 0 ≤ E^4 := Int.pow_nonneg (by omega)
  have A8 : 0 ≤ A^8 := Int.pow_nonneg hA
  have uppernonneg : 0 ≤ A^4*R := by omega
  have p1 := Int.mul_le_mul_of_nonneg_left hm E4
  have p2 := Int.mul_le_mul_of_nonneg_right hm uppernonneg
  have p3 := Int.mul_le_mul_of_nonneg_left hR A8
  have p4 : E^2*E^6 ≤ E^2*(K*A^9*n) := by grind
  have E2pos : 0 < E^2 := Int.pow_pos hE
  have p5 : E^6 ≤ K*A^9*n := by
    by_cases hh : E^6 ≤ K*A^9*n
    · exact hh
    · have := Int.mul_lt_mul_of_pos_left (show K*A^9*n < E^6 by omega) E2pos
      omega
  have Epos : 0 ≤ E := by omega
  have capnonneg := Int.mul_nonneg hB hn
  have p6 := Int.mul_le_mul_of_nonneg_left hcap Epos
  have p7 := Int.mul_le_mul_of_nonneg_right hcap capnonneg
  have p8 : E^2 ≤ (B*n)^2 := by grind
  have p9 := Int.mul_le_mul_of_nonneg_left hcap (Int.sq_nonneg E)
  have p10 := Int.mul_le_mul_of_nonneg_right p8 capnonneg
  have p11 : E^3 ≤ (B*n)^3 := by grind
  have p12 := Int.mul_le_mul_of_nonneg_left p11 (Int.pow_nonneg Epos (m := 6))
  have p13 := Int.mul_le_mul_of_nonneg_right p5 (Int.pow_nonneg capnonneg (m := 3))
  grind

#print axioms four_corner
#print axioms opposite_window
#print axioms exponential_mixed
#print axioms exponential_rectangle
#print axioms group_moment

end M3Rectangles

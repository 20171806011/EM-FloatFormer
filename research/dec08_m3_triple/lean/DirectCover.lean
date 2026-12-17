import Std

/-! Direct full-state quotient/remainder encoder for the moving triple.
The field coordinates are real-model algebra over an ordered ring.
The three bounds on fine and coarse remainder errors come from uniform
floor quantization of nonnegative remainders. -/
namespace DirectCover
open Std Lean.Grind

/-- The digit and quotient convention used even for negative L, P and W. -/
theorem signedFields (N K : Int) (hk : 0 < K) :
    K*(N/K)+(N%K)=N ∧ 0 ≤ N%K ∧ N%K<K := by
  exact ⟨Int.mul_ediv_add_emod N K, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hk⟩

section
variable {R : Type} [CommRing R]

/-- A quotient times its stride and a quantized residual are known to the
decoder. The low digit remains private. Common to all three channels. -/
theorem restoreCoordinate (coord stride full K quo digit mesh index err : R)
    (euclid : K*quo+digit=full)
    (quant : coord-stride*full = mesh*index+err) :
    coord = (stride*(K*quo)+mesh*index)+stride*digit+err := by grind

/-- Three signed quotient fields reconstruct three translated coordinates
with their coordinate errors at every state. The z channel subtracts the
known-to-encoder p contribution before taking the integer floor. -/
theorem directSplit
    (u v z delta d sigma ell p w K qL qP qW L P W f b rx ry rz ex ey ez : R)
    (lq : K*qL+ell=L) (pq : K*qP+p=P) (wq : K*qW+w=W)
    (xq : (u-z)-delta*(1-sigma)*L=f*rx+ex)
    (yq : (v-z)-delta*(d-sigma)*P=b*ry+ey)
    (zq : (z-delta*sigma*p)-delta*W=f*rz+ez) :
    let x₀ := delta*(1-sigma)*(K*qL)+f*rx
    let y₀ := delta*(d-sigma)*(K*qP)+b*ry
    let z₀ := delta*(K*qW)+f*rz
    u=x₀+z₀+delta*((1-sigma)*ell+sigma*p+w)+(ex+ez) ∧
    v=y₀+z₀+delta*(w+d*p)+(ey+ez) ∧
    z=z₀+delta*(w+sigma*p)+ez := by
  have x := restoreCoordinate _ _ _ _ _ _ _ _ _ lq xq
  have y := restoreCoordinate _ _ _ _ _ _ _ _ _ pq yq
  have z' := restoreCoordinate _ _ _ _ _ _ _ _ _ wq zq
  dsimp
  constructor
  · grind
  constructor <;> grind

/-- The coordinate errors from directSplit give residual at most one
fine step for every target parameter in [0,1]. -/
theorem targetPrecision [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (t f ex ez : R)
    (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ex0 : 0 ≤ ex) (ex1 : ex ≤ f) (ez0 : 0 ≤ ez) (ez1 : ez ≤ f) :
    -f ≤ ez-t*(ex+ez) ∧ ez-t*(ex+ez) ≤ f := by
  have u0 : 0 ≤ 1-t := by grind
  have u1 : 1-t ≤ 1 := by grind
  have a := OrderedRing.mul_nonneg u0 ez0
  have b := OrderedRing.mul_nonneg t0 ex0
  have c := OrderedRing.mul_le_mul_of_nonneg_right t1 ex0
  have d := OrderedRing.mul_le_mul_of_nonneg_right u1 ez0
  constructor <;> grind

/-- Physical observation centering, including any signed pre-reduction
modular lift k, true tangent remainder and fresh scaled noise. -/
theorem sensorCenter (a D v s sa X ux vx U V k T read noise errU errV tay : R)
    (obs : read=v-a*s+noise) (slope : X-D*(s-sa)=tay)
    (hu : X=ux+U+errU) (hv : D*v=k*T+vx+V+errV) :
    D*(read+a*sa)+a*ux-vx =
      k*T + (V-a*U) + D*noise + errV - a*errU + a*tay := by grind

/-- Cancellation of dimensions in the actual-field alphabet bound,
without dividing by a scale in the statement. -/
theorem fieldCount [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (N H K delta r C : R)
    (hK : 0 < K) (hDelta : 0 < delta)
    (hscale : H=4*K*delta)
    (hcount : N*(H*H)*(r*r) ≤ C*K*(delta*delta)) :
    16*K*N*(r*r) ≤ C := by
  subst H
  have d2 := OrderedRing.mul_pos hDelta hDelta
  have h := OrderedRing.mul_pos hK d2
  apply Classical.byContradiction
  intro bad
  have hw : C < 16*K*N*(r*r) := by grind
  have hh := OrderedRing.mul_lt_mul_of_pos_right hw h
  grind

end

#print axioms signedFields
#print axioms restoreCoordinate
#print axioms directSplit
#print axioms targetPrecision
#print axioms sensorCenter
#print axioms fieldCount

end DirectCover

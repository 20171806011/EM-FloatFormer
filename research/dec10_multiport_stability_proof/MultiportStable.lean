import Std

namespace MultiportStable

structure IQ where
  re : Int
  im : Int
deriving DecidableEq, Repr

def add (a b : IQ) : IQ := ⟨a.re+b.re,a.im+b.im⟩
def sub (a b : IQ) : IQ := ⟨a.re-b.re,a.im-b.im⟩
def mul (a b : IQ) : IQ := ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def conj (a : IQ) : IQ := ⟨a.re,-a.im⟩
def scale (k : Int) (a : IQ) : IQ := ⟨k*a.re,k*a.im⟩
def normSq (a : IQ) : Int := a.re*a.re+a.im*a.im

theorem pairwise_anchor_decomposition (u v ci cj di dj : IQ) :
    sub (sub (mul v (conj di)) (mul u (conj ci)))
        (sub (mul v (conj dj)) (mul u (conj cj))) =
    add (mul (sub v u) (conj (sub ci cj)))
        (mul v (conj (sub (sub di ci) (sub dj cj)))) := by
  rcases u with ⟨ur,ui⟩
  rcases v with ⟨vr,vi⟩
  rcases ci with ⟨cir,cii⟩
  rcases cj with ⟨cjr,cji⟩
  rcases di with ⟨dir,dii⟩
  rcases dj with ⟨djr,dji⟩
  simp [sub,add,mul,conj,Int.sub_mul,Int.mul_sub,Int.neg_mul,Int.mul_neg] <;> constructor <;> omega

/-- Abstract each off-diagonal-product sum as one row receipt; reciprocity
makes the squared modulus terms of the edge exactly cancel across rows. -/
theorem same_squared_modulus_terms_cancel (q r : Int) (pi pj si sj : IQ) :
    sub (sub (add ⟨r,0⟩ si) (add ⟨q,0⟩ pi))
        (sub (add ⟨r,0⟩ sj) (add ⟨q,0⟩ pj)) =
    sub (sub si pi) (sub sj pj) := by
  simp only [add,sub,IQ.mk.injEq]
  constructor <;> omega

/-- Algebraic bridge from both reciprocal row receipts to the edge bound. -/
theorem reciprocal_stability_identity
    (u v ci cj di dj pi pj si sj : IQ)
    (r1 : mul u (conj ci) = add ⟨normSq u,0⟩ pi)
    (r2 : mul u (conj cj) = add ⟨normSq u,0⟩ pj)
    (r3 : mul v (conj di) = add ⟨normSq v,0⟩ si)
    (r4 : mul v (conj dj) = add ⟨normSq v,0⟩ sj) :
    sub (sub si pi) (sub sj pj) =
      add (mul (sub v u) (conj (sub ci cj)))
          (mul v (conj (sub (sub di ci) (sub dj cj)))) := by
  have h := pairwise_anchor_decomposition u v ci cj di dj
  rw [r1,r2,r3,r4,same_squared_modulus_terms_cancel] at h
  exact h

/-- Exact cross-multiplied bound after applying norm inequalities, with
integer-scaled nonnegative magnitudes. -/
theorem scaled_edge_certificate (gap diff modulusErr pErr cErr : Nat)
    (h : gap*diff ≤ pErr+cErr) (hq : modulusErr ≤ 2*diff) :
    gap*modulusErr ≤ 2*(pErr+cErr) := by
  calc
    gap*modulusErr ≤ gap*(2*diff) := Nat.mul_le_mul_left gap hq
    _ = 2*(gap*diff) := by ac_rfl
    _ ≤ 2*(pErr+cErr) := Nat.mul_le_mul_left 2 h

theorem bounded_readouts_sum_error (probeError crossError probeRadius crossRadius : Int)
    (hp1 : -probeRadius ≤ probeError) (hp2 : probeError ≤ probeRadius)
    (hc1 : -crossRadius ≤ crossError) (hc2 : crossError ≤ crossRadius) :
    -(probeRadius+crossRadius) ≤ probeError-crossError ∧
    probeError-crossError ≤ probeRadius+crossRadius := by omega

theorem imbalance_certificate
    (delta scaledQ readError crossError meterRadius crossRadius : Int)
    (h : delta*scaledQ = readError-crossError)
    (hm1 : -meterRadius ≤ readError) (hm2 : readError ≤ meterRadius)
    (hc1 : -crossRadius ≤ crossError) (hc2 : crossError ≤ crossRadius) :
    -(meterRadius+crossRadius) ≤ delta*scaledQ ∧
    delta*scaledQ ≤ meterRadius+crossRadius := by
  rw [h]
  exact bounded_readouts_sum_error _ _ _ _ hm1 hm2 hc1 hc2

theorem intervention_rank_cancels_interaction (a b k cross : Int) :
    (k*a+cross)-(k*b+cross) = k*(a-b) := by
  rw [Int.mul_sub]
  omega

def ux : IQ := ⟨2400,700⟩
def uy : IQ := ⟨0,1875⟩
def uz : IQ := ⟨2400,-700⟩
def vx : IQ := ⟨1875,0⟩
def vy : IQ := ⟨700,2400⟩
def vz : IQ := ⟨1581,-1008⟩
def energy : Int := 3125*3125
def unitaryRows (a b c : IQ) : Prop :=
  normSq a+normSq b=energy ∧ normSq b+normSq c=energy ∧
  add (mul a (conj b)) (mul b (conj c))=⟨0,0⟩
instance (a b c : IQ) : Decidable (unitaryRows a b c) := by
  unfold unitaryRows
  infer_instance

theorem full_support_unitary_pair : unitaryRows ux uy uz ∧ unitaryRows vx vy vz := by decide
theorem exact_balanced_product_alias :
    mul ux (conj uy) = mul vx (conj vy) ∧
    mul uy (conj uz) = mul vy (conj vz) := by decide

theorem anchor_still_nonzero_gap :
    0 < normSq (sub (add ux uy) (add uy uz)) ∧
    0 < normSq (sub (add vx vy) (add vy vz)) := by decide

/-- Both pairwise anchor differences are within 2/25 in ordinary units.
The componentwise midpoint receipt is therefore valid with radius 1/25. -/
theorem noisy_anchor_midpoint_compatible :
    625*normSq (sub (add ux uy) (add vx vy)) ≤ 4*energy ∧
    625*normSq (sub (add uy uz) (add vy vz)) ≤ 4*energy := by decide

theorem opposite_indexed_ranks :
    normSq ux > normSq uy ∧ normSq vx < normSq vy ∧
    25*(normSq ux-normSq vx) = 7*energy := by decide

/-- One nonzero unequal co-phased pilot (12/13,5/13) on output 1. --/
theorem pilot_separates_at_eta_one_twentieth :
    let u := normSq (add (scale 12 ux) (scale 5 uy))
    let v := normSq (add (scale 12 vx) (scale 5 vy))
    let e := 169*energy
    10*(u-v) > e ∧ (25*(u-v) = 833*energy) := by decide


def rotateI (a : IQ) : IQ := ⟨-a.im,a.re⟩

theorem single_phase_anchor_stencil (a b : IQ) :
    normSq (add a b) - normSq (add (scale (-1) a) b) = 4*(mul a (conj b)).re ∧
    normSq (add (scale (-1) (rotateI a)) b) - normSq (add (rotateI a) b) =
      4*(mul a (conj b)).im := by
  constructor <;> simp [normSq, add, scale, rotateI, mul, conj, Int.add_mul,
    Int.mul_add, Int.mul_comm, Int.neg_mul, Int.mul_neg] <;> omega

theorem bounded_stencil_four_times_error (e0 e1 ep : Int)
    (h0 : -ep ≤ e0 ∧ e0 ≤ ep) (h1 : -ep ≤ e1 ∧ e1 ≤ ep) :
    -(2*ep) ≤ e0-e1 ∧ e0-e1 ≤ 2*ep := by omega

end MultiportStable

#print axioms MultiportStable.pairwise_anchor_decomposition
#print axioms MultiportStable.same_squared_modulus_terms_cancel
#print axioms MultiportStable.reciprocal_stability_identity
#print axioms MultiportStable.scaled_edge_certificate
#print axioms MultiportStable.bounded_readouts_sum_error
#print axioms MultiportStable.imbalance_certificate
#print axioms MultiportStable.intervention_rank_cancels_interaction
#print axioms MultiportStable.full_support_unitary_pair
#print axioms MultiportStable.exact_balanced_product_alias
#print axioms MultiportStable.anchor_still_nonzero_gap
#print axioms MultiportStable.noisy_anchor_midpoint_compatible
#print axioms MultiportStable.opposite_indexed_ranks
#print axioms MultiportStable.pilot_separates_at_eta_one_twentieth
#print axioms MultiportStable.single_phase_anchor_stencil
#print axioms MultiportStable.bounded_stencil_four_times_error

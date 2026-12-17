/- Core-only algebraic kernels for the diagonal spectral model.
   K can be any cancellative scalar system with zero and one, including
   the complex numbers. No analytic, floating point, or Fourier identities
   are postulated by these statements. -/

namespace ObservationOperator

universe u v

structure Scalars (K : Type u) where
  zero : K
  one : K
  mul : K → K → K
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  mul_one : ∀ x, mul x one = x
  one_mul : ∀ x, mul one x = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  cancel : ∀ {a b c}, a ≠ zero → mul a b = mul a c → b = c

variable {K : Type u} {I : Type v}

/-- Equality of old observations forces equality of all responses to a
    specified new probe exactly when the probe vanishes at the pilot zeros. -/
theorem identifiable_iff (s : Scalars K) (pilot query : I → K) :
    (∀ x y : I → K,
      (∀ i, s.mul (pilot i) (x i) = s.mul (pilot i) (y i)) →
      ∀ i, s.mul (query i) (x i) = s.mul (query i) (y i)) ↔
    (∀ i, pilot i = s.zero → query i = s.zero) := by
  constructor
  · intro identifiable i missing
    classical
    let spike : I → K := fun j => if j = i then s.one else s.zero
    have identical : ∀ j, s.mul (pilot j) (spike j) = s.mul (pilot j) s.zero := by
      intro j
      by_cases h : j = i
      · subst j
        rw [missing]
        exact (s.zero_mul (spike i)).trans (s.zero_mul s.zero).symm
      · simp only [spike, if_neg h]
    have same := identifiable spike (fun _ => s.zero) identical i
    simpa only [spike, if_pos rfl, s.mul_one, s.mul_zero] using same
  · intro supported x y identical i
    by_cases missing : pilot i = s.zero
    · rw [supported i missing]
      exact (s.zero_mul (x i)).trans (s.zero_mul (y i)).symm
    · exact congrArg (s.mul (query i)) (s.cancel missing (identical i))

/-- Multiplying a noiseless measurement by the known pilot's left inverse
    writes the exact channel coefficient. For a unit complex pilot this
    inverse is the complex conjugate. The calculus step identifying the
    conjugate-pilot product with the negative gradient is proved on paper. -/
theorem write_recovers (s : Scalars K) (pilot inverse channel : I → K)
    (unit : ∀ i, s.mul (inverse i) (pilot i) = s.one) (i : I) :
    s.mul (inverse i) (s.mul (pilot i) (channel i)) = channel i := by
  calc
    _ = s.mul (s.mul (inverse i) (pilot i)) (channel i) :=
      (s.assoc (inverse i) (pilot i) (channel i)).symm
    _ = s.mul s.one (channel i) := congrArg (fun x => s.mul x (channel i)) (unit i)
    _ = channel i := s.one_mul (channel i)

/-- The single written state answers every later probe in this model. -/
theorem write_answers (s : Scalars K) (pilot inverse channel : I → K)
    (unit : ∀ i, s.mul (inverse i) (pilot i) = s.one) (query : I → K) (i : I) :
    s.mul (query i) (s.mul (inverse i) (s.mul (pilot i) (channel i))) =
      s.mul (query i) (channel i) :=
  congrArg (s.mul (query i)) (write_recovers s pilot inverse channel unit i)

#print axioms identifiable_iff
#print axioms write_recovers
#print axioms write_answers

end ObservationOperator

import Std

namespace AffineWindows

universe u v w

structure Window where
  a : Nat
  b : Nat

variable {k : Nat} {Digit : Type u} {I : Type v} {Shape : Type w}

def Used (t : I → Window) (j : Fin k) : Prop :=
  ∃ i, (t i).a ≤ j.val ∧ j.val < (t i).b

def Pfx (n : Nat) (x y : Fin k → Digit) : Prop :=
  ∀ j, j.val < n → x j = y j

/-- Necessary collision conditions for any correct deterministic message.
Shape is requested without an anchor; each recalibration mode supplies only its own prefix. -/
def Safe {Msg : Type} (t : I → Window) (enc : Shape → (Fin k → Digit) → Msg) : Prop :=
  (∀ d e x y, enc d x = enc e y → d = e) ∧
  (∀ d x y, enc d x = enc d y → ∀ i, Pfx (t i).a x y → Pfx (t i).b x y)

def pack (t : I → Window) (d : Shape) (x : Fin k → Digit) :
    Shape × ({j : Fin k // Used t j} → Digit) := (d, fun j => x j.val)

theorem decode_prefix (t : I → Window) (i : I) (x y : Fin k → Digit)
    (same : ∀ j, Used t j → x j = y j) (anchor : Pfx (t i).a x y) :
    Pfx (t i).b x y := by
  intro j hj
  by_cases h : j.val < (t i).a
  · exact anchor j h
  · exact same j ⟨i,by omega,hj⟩

theorem packed_safe {Digit Shape I : Type} (t : I → Window) :
    Safe (k:=k) (Digit:=Digit) t (pack (Shape:=Shape) t) := by
  constructor
  · intro d e x y h
    exact congrArg Prod.fst h
  · intro d x y h i ha
    apply decode_prefix t i x y _ ha
    intro j hj
    exact congrArg (fun z : Shape × ({j : Fin k // Used t j} → Digit) => z.2 ⟨j,hj⟩) h

/-- If the unused digits have been fixed, a collision forces ALL digits to agree.
The strong induction compares two worlds. It does not give a decoder several anchors. -/
theorem collision_on_slice {Msg : Type} (t : I → Window)
    (enc : Shape → (Fin k → Digit) → Msg) (ok : Safe t enc)
    (d : Shape) (x y : Fin k → Digit) (h : enc d x = enc d y)
    (outside : ∀ j, ¬ Used t j → x j = y j) : x = y := by
  have each : ∀ n : Nat, ∀ j : Fin k, j.val = n → x j = y j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j hj
      by_cases hu : Used t j
      · obtain ⟨i,ha,hb⟩ := hu
        apply (ok.2 d x y h i _) j hb
        intro l hl
        exact ih l.val (by omega) l rfl
      · exact outside j hu
  funext j
  exact each j.val j rfl

noncomputable def extend (t : I → Window) (z : Digit)
    (v : {j : Fin k // Used t j} → Digit) (j : Fin k) : Digit := by
  classical
  exact if h : Used t j then v ⟨j,h⟩ else z

theorem slice_injection {Msg : Type} (t : I → Window) (z : Digit)
    (enc : Shape → (Fin k → Digit) → Msg) (ok : Safe t enc)
    (d e : Shape) (v w : {j : Fin k // Used t j} → Digit)
    (h : enc d (extend t z v) = enc e (extend t z w)) : d = e ∧ v = w := by
  classical
  have hd := ok.1 _ _ _ _ h
  subst e
  constructor
  · rfl
  · have he := collision_on_slice t enc ok d (extend t z v) (extend t z w) h (by
      intro j hj
      simp [extend,hj])
    funext j
    have hh := congrFun he j.val
    simpa [extend,j.property] using hh

/-- Congruence of an absolute-frame selective shift, for a unit-1 multiplier.
No primality or even oddness assumption is needed for this identity. -/
theorem gain_residue_iff (p k b x y : Nat) (hp : 0 < p) (hb : b ≤ k) :
    (p^(k-b) * x) % p^k = (p^(k-b) * y) % p^k ↔ x % p^b = y % p^b := by
  have e : p^k = p^(k-b)*p^b := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [e, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  exact Nat.mul_left_cancel_iff (Nat.pow_pos hp)


/-- The distinguishing reformulation is stated over the integers; reducing both
sides mod N preserves an exact integer identity. -/
theorem absolute_shift (g t c x y : Int) :
    ((1+g)*(x+c)+t)-(y+c) = ((1+g)*x+t-y)+g*c := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul]
  omega

theorem pivot_shift (g t c x y pivot : Int) :
    (x+c + g*((x+c)-(pivot+c))+t)-(y+c) = x+g*(x-pivot)+t-y := by
  have h : (x+c)-(pivot+c) = x-pivot := by omega
  rw [h]
  omega

theorem common_gain_shift (g t c x y : Int) :
   (g*(x+c)+t)-(g*(y+c)+t) = (g*x+t)-(g*y+t) := by
  simp only [Int.mul_add]
  omega

#print axioms decode_prefix
#print axioms packed_safe
#print axioms collision_on_slice
#print axioms slice_injection
#print axioms gain_residue_iff
#print axioms absolute_shift
#print axioms pivot_shift
#print axioms common_gain_shift
end AffineWindows


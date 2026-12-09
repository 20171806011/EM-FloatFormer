import Std
set_option autoImplicit false

namespace SignedMedian

-- Differences are indexed in ascending order and scaled by a common
-- exactly representable positive unit. The two middle ranks start
-- just after the negative prefix, or one rank later, respectively.
theorem zero_average_after_negative_prefix (x : Nat → Int) (n : Nat)
    (nonneg : ∀ j, n≤j → 0≤x j)
    (middle : x n+x (n+1)=0) :
    x n=0 ∧ x (n+1)=0 := by
  have h0 := nonneg n (by omega)
  have h1 := nonneg (n+1) (by omega)
  omega

theorem positive_average_caps_zero_indices (x : Nat → Int) (n j : Nat)
    (negative : ∀ k, k<n → x k<0)
    (ordered : ∀ a b, a≤b → x a≤x b)
    (middle : 0<x (n+1)+x (n+2))
    (hz : x j=0) :
    j=n ∨ j=n+1 := by
  have hf : x (n+1)≤x (n+2) := ordered _ _ (by omega)
  have hp : 0<x (n+2) := by omega
  by_cases hn : j<n
  · have hh := negative j hn
    omega
  · by_cases hk : n+2≤j
    · have hh := ordered (n+2) j hk
      omega
    · omega

theorem ordinary_middle_cert :
    255+1=256 ∧ 2*(255:Nat)+2=512 ∧ (275:Nat)-120=155 ∧
    (275:Nat)-2=273 := by decide

theorem held_middle_cert :
    254+1=255 ∧ 254+2=256 ∧ (244:Nat)-2=242 :=
  by decide

#print axioms zero_average_after_negative_prefix
#print axioms positive_average_caps_zero_indices
#print axioms ordinary_middle_cert
#print axioms held_middle_cert
end SignedMedian

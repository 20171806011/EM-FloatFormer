import Lean

/-- For a binary target, any binary probe that separates every opposite-target
pair must be the target or its complement, provided the target is nonconstant.
This does not by itself formalize the probabilistic or code-packing theorem. -/
theorem binary_probe_eq_or_complement {α : Type} (target probe : α → Bool)
    (u v : α) (hn : target u ≠ target v)
    (hsep : ∀ x y, target x ≠ target y → probe x ≠ probe y) :
    ∃ flip : Bool, ∀ x, probe x = Bool.xor (target x) flip := by
  refine ⟨Bool.xor (target u) (probe u), ?_⟩
  intro x
  have huv := hsep u v hn
  by_cases hx : target x = target u
  · have hxv : target x ≠ target v := by simpa [hx] using hn
    have hpv := hsep x v hxv
    cases htu : target u <;> cases hpu : probe u <;>
      cases hpv' : probe v <;> cases hpx : probe x <;>
      simp_all
  · have hpxu := hsep x u hx
    cases htu : target u <;> cases htx : target x <;>
      cases hpu : probe u <;> cases hpx : probe x <;>
      simp_all

#print axioms binary_probe_eq_or_complement

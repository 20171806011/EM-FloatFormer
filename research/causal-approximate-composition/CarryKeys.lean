import CarryEconomy

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I K M : Type} [Fintype I] [LinearOrder I] [Fintype K] [Fintype M]
variable {p q : Law I} {c : I → ℝ} {b : ℝ} {C : Law I → Prop}

structure Keys (q p : Law I) (c : I → ℝ) (b : ℝ) (f : K → I) : Prop where
  live : ∀ j, 0 < cdf p (f j)
  hit : Hits q p c b f
  apart : ∀ i j x, (c x ≤ c (f i)+b ∧ cdf p (f i) ≤ cdf q x) →
    (c x ≤ c (f j)+b ∧ cdf p (f j) ≤ cdf q x) → i = j

theorem key_count (o : Monotone c) (full : ∀ x, 0 < q.p x) (g : FloorLaw C q p)
    {f : K → I} (a : Keys q p c b f) :
    Feasible q c b C M ↔ Fintype.card K ≤ Fintype.card M := by
  constructor
  · rintro ⟨F,G,s,h⟩
    obtain ⟨w,u⟩ := names_needed o s (g.least _ h)
    choose r d using fun i => u (f i) (a.live i)
    apply Fintype.card_le_of_injective r
    intro i j e
    exact a.apart i j (w (r i)) (d i) (e.symm ▸ d j)
  · intro v
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le v
    let w := Function.extend e f (fun _ => topI q)
    have h : Hits q p c b w := by
      intro i r
      obtain ⟨x,u⟩ := a.hit i r
      exact ⟨e x,by rw [show w (e x) = f x from e.injective.extend_apply _ _ x]; exact u⟩
    obtain ⟨l,G,s,u⟩ := names_suffice o full h
    exact ⟨pureLaw ∘ l,G,s,u.symm ▸ g.meets⟩

end Carry

#print axioms Carry.key_count

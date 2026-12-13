import CarrySlopes

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K E : Type} [Fintype I] [Fintype J] [Fintype K]

variable [Fintype E] {A : E → Pair I} {B : Pair J} {d : ℝ}

/-- The three families are explicit lower bounds. The last one
permits the low and high slope to come from different modes. -/
structure BoundsAt (A : E → Pair I) (B : Pair J) (d : ℝ) : Prop where
  low : ∀ e x, x ∈ knots B → x ≤ 1 → gapAt (A e) B x ≤ d
  high : ∀ f y, y ∈ knots B → 1 < y → gapAt (A f) B y / y ≤ d
  cross : ∀ e f x y, x ∈ knots B → y ∈ knots B → x < 1 → 1 < y →
    ((y-1)*gapAt (A e) B x + (1-x)*gapAt (A f) B y)/(y-x) ≤ d

theorem bounds_suffice (n : 0 ≤ d) (h : BoundsAt A B d) :
    let b := slopeBound A B d
    0 ≤ b ∧ b ≤ d ∧ ∀ e, AtKnots (A e) B (d-b) b := by
  intro b
  have low : b ≤ d ∧ ∀ e x, x ∈ knots B → x ≤ 1 → gapAt (A e) B x ≤ d-b+b*x := by
    have k : b ∈ rates A B d := max'_mem _ _
    rcases mem_insert.mp k with w|w
    · simp only [w,sub_zero,zero_mul,add_zero]
      exact ⟨n,h.low⟩
    obtain ⟨⟨f,y⟩,mem,g⟩ := mem_image.mp w
    have c : 1 < y := (mem_filter.mp mem).2
    have i : y ∈ knots B := (mem_product.mp (mem_filter.mp mem).1).2
    change (gapAt (A f) B y-d)/(y-1) = b at g
    have m := (div_eq_iff (sub_pos.mpr c).ne').mp g
    constructor
    · apply le_of_mul_le_mul_right _ (sub_pos.mpr c)
      linarith only [m,(div_le_iff₀ (zero_lt_one.trans c)).mp (h.high f y i c)]
    intro e x p v
    rcases v.eq_or_lt with z|z
    · rw [z,mul_one,sub_add_cancel]
      exact h.low e 1 (z ▸ p) le_rfl
    apply le_of_mul_le_mul_left _ (sub_pos.mpr c)
    have r := (div_le_iff₀ (sub_pos.mpr (z.trans c))).mp (h.cross e f x y p i z c)
    linarith only [r,m,congrArg (fun u => x*u) m]
  refine ⟨le_max' _ _ (rate_zero _ _ _),low.1,?_⟩
  intro e x i
  rcases le_or_gt x 1 with u|u
  · have g := low.2 e x i u
    unfold gapAt at g
    linarith
  have q : (gapAt (A e) B x-d)/(x-1) ≤ b := le_max' _ _ (rate_in A d e i u)
  have w := (div_le_iff₀ (sub_pos.mpr u)).mp q
  unfold gapAt at w
  linarith

theorem margin_prices (n : 0 ≤ d) (a : ∀ e, Shared (A e)) (g : Shared B) :
    ContextBound A B d ↔ BoundsAt A B d := by
  refine ⟨?_,fun k => (all_margins n a g).mpr ⟨_,bounds_suffice n k⟩⟩
  intro k
  have h := (margin_equivalence n a g).mp k
  refine ⟨fun e _ i b => probe_low n h e (knot_nonneg i) b,?_,?_⟩
  · intro f y _ p
    exact (div_le_iff₀ (zero_lt_one.trans p)).mpr (probe_high n h f p)
  intro e f x y i _ p q
  apply (div_le_iff₀ (sub_pos.mpr (p.trans q))).mpr
  rw [mul_comm d]
  exact probe_cross n h e f (knot_nonneg i) p q

end Carry

#print axioms Carry.bounds_suffice
#print axioms Carry.margin_prices

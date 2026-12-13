import CarryProbe

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K E : Type} [Fintype I] [Fintype J] [Fintype K]

variable [Fintype E] {A : E → Pair I} {B : Pair J} {d : ℝ}

def rates (A : E → Pair I) (B : Pair J) (d : ℝ) : Finset ℝ :=
  insert 0 (((univ ×ˢ knots B).filter (fun u : E × ℝ => 1 < u.2)).image
    fun u => (gapAt (A u.1) B u.2 - d)/(u.2-1))

theorem rate_zero (A : E → Pair I) (B : Pair J) (d : ℝ) : 0 ∈ rates A B d := by
  exact mem_insert_self _ _

theorem rate_in (A : E → Pair I) (d : ℝ) (e : E) {y : ℝ}
    (k : y ∈ knots B) (h : 1 < y) : (gapAt (A e) B y-d)/(y-1) ∈ rates A B d := by
  exact mem_insert_of_mem (mem_image.mpr ⟨(e,y),
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,k⟩,h⟩,rfl⟩)

theorem rate_bound (n : 0 ≤ d) (h : BinaryBound A B d)
    {b : ℝ} (k : b ∈ rates A B d) :
    b ≤ d ∧ ∀ e x, 0 ≤ x → x ≤ 1 → gapAt (A e) B x ≤ d-b + b*x := by
  rcases mem_insert.mp k with w|w
  · simp only [w,sub_zero,zero_mul,add_zero]
    exact ⟨n,fun e _ p z => probe_low n h e p z⟩
  obtain ⟨⟨f,y⟩,mem,g⟩ := mem_image.mp w
  have c : 1 < y := (mem_filter.mp mem).2
  change (gapAt (A f) B y-d)/(y-1) = b at g
  have m := (div_eq_iff (sub_pos.mpr c).ne').mp g
  constructor
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr c)
    linarith only [m,probe_high n h f c]
  intro e x p v
  rcases v.eq_or_lt with z|z
  · rw [z,mul_one,sub_add_cancel]
    exact probe_low n h e zero_le_one le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr c)
  linarith only [probe_cross n h e f p z c,m,congrArg (fun u => x*u) m]

def slopeBound (A : E → Pair I) (B : Pair J) (d : ℝ) :=
  (rates A B d).max' ⟨0,rate_zero _ _ _⟩

theorem common_slope (n : 0 ≤ d) (h : BinaryBound A B d) :
    let b := slopeBound A B d
    0 ≤ b ∧ b ≤ d ∧ ∀ e, AtKnots (A e) B (d-b) b := by
  intro b
  have k := rate_bound n h (show b ∈ rates A B d from max'_mem _ _)
  refine ⟨le_max' _ _ (rate_zero _ _ _),k.1,?_⟩
  intro e x i
  rcases le_or_gt x 1 with u|u
  · have g := k.2 e x (knot_nonneg i) u
    unfold gapAt at g
    linarith
  have q : (gapAt (A e) B x-d)/(x-1) ≤ b := le_max' _ _ (rate_in A d e i u)
  have w := (div_le_iff₀ (sub_pos.mpr u)).mp q
  unfold gapAt at w
  linarith

/-- A single split has to cover every mode. Two different modes can
be selected by the two outcomes of the separating binary prefix. -/
theorem finite_binary_margin (n : 0 ≤ d) (a : ∀ e, Shared (A e)) (g : Shared B) :
    BinaryBound A B d ↔
      ∃ b : ℝ, 0 ≤ b ∧ b ≤ d ∧ ∀ e, AtKnots (A e) B (d-b) b := by
  refine ⟨fun h => ⟨_,common_slope n h⟩,?_⟩
  rintro ⟨b,nb,_,z⟩ C _ f
  have u := allowance_sum nb (fun e => (finite_allowance (a e) g nb).mpr (z e)) C f
  linarith only [u]

def ContextBound (A : E → Pair I) (B : Pair J) (d : ℝ) :=
  ∀ (K N : Type) [Fintype K] [Fintype N] (C : Pair K) (_ : Shared C)
    (f : K → E) (t : K → Plan N) (_ : ∀ i, Ready (t i)),
      (∑ i, step (A (f i)) (limit (t i)) (C.left.p i) (C.right.p i)) ≤
        (∑ i, step B (limit (t i)) (C.left.p i) (C.right.p i)) + d

/-- Exact additive comparison. The forward implication constructs a
supported binary obstruction to every failed joint allowance. -/
theorem margin_equivalence (n : 0 ≤ d) (a : ∀ e, Shared (A e)) (g : Shared B) :
    ContextBound A B d ↔ BinaryBound A B d := by
  refine ⟨?_,?_⟩
  · intro h C s f
    simpa only [limit,end_step,fixed] using h Bool Bool C s f (fun _ => .stop) (fun _ => trivial)
  intro h K N i j C _ f t r
  obtain ⟨b,nb,_,z⟩ := (finite_binary_margin n a g).mp h
  have u := allowance_context nb (fun e => (finite_allowance (a e) g nb).mpr (z e)) C f t r
  linarith only [u]

theorem all_margins (n : 0 ≤ d) (a : ∀ e, Shared (A e)) (g : Shared B) :
    ContextBound A B d ↔
      ∃ b : ℝ, 0 ≤ b ∧ b ≤ d ∧ ∀ e, AtKnots (A e) B (d-b) b :=
  (margin_equivalence n a g).trans (finite_binary_margin n a g)

/-- With a fixed input, an independent supported binary suffix alone
detects every failure, including at a positive tolerance. -/
theorem binary_suffix_margin {U : Pair I} (n : 0 ≤ d) (a : Shared U) (g : Shared B) :
    (∀ C : Pair Bool, Shared C → fixed U C ≤ fixed B C + d) ↔
      ∃ b : ℝ, 0 ≤ b ∧ b ≤ d ∧ AtKnots U B (d-b) b := by
  have e : (∀ C : Pair Bool, Shared C → fixed U C ≤ fixed B C + d) ↔
      BinaryBound (fun _ : Unit => U) B d := by
    constructor
    · intro h C s _
      have k := h C s
      rw [fixed_swap U C,fixed_swap B C] at k
      exact k
    · intro h C s
      rw [fixed_swap U C,fixed_swap B C]
      exact h C s (fun _ => ())
  rw [e,finite_binary_margin n (fun _ => a) g]
  simp only [forall_const]

end Carry

#print axioms Carry.rate_zero
#print axioms Carry.rate_in
#print axioms Carry.rate_bound
#print axioms Carry.common_slope
#print axioms Carry.finite_binary_margin
#print axioms Carry.margin_equivalence
#print axioms Carry.all_margins
#print axioms Carry.binary_suffix_margin

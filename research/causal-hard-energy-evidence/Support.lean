import Hinge

noncomputable section
namespace Hard
open Finset

/-- At each z there is an affine decision cost attaining g(z) and
    majorizing g everywhere. Any finite terminal decision sheet has this. -/
def envelope (g : ℝ → ℝ) :=
  ∀ z, ∃ m, ∀ y, g y ≤ g z + m*(y-z)

def symmScore (t : ℕ → ℝ) (g : ℝ → ℝ) (i : ℕ) := g (t i) + g (1-t i)

theorem supporting (g : ℝ → ℝ) (G : envelope g) (t : ℕ → ℝ)
    (mid : t 0 = 1/2) (i : ℕ) :
    ∃ m : ℝ, (i = 0 → m = 0) ∧
      ∀ j, symmScore t g j ≤ symmScore t g i + m*(t j-t i) := by
  by_cases h : i = 0
  · subst i
    obtain ⟨a,A⟩ := G (1/2)
    refine ⟨0,fun _ => rfl,?_⟩
    intro j
    unfold symmScore
    rw [mid,show (1:ℝ)-1/2=1/2 by norm_num]
    linarith [A (t j),A (1-t j)]
  obtain ⟨a,A⟩ := G (t i)
  obtain ⟨b,B⟩ := G (1-t i)
  refine ⟨a-b,fun z => False.elim (h z),?_⟩
  intro j
  unfold symmScore
  linarith [A (t j),B (1-t j)]

theorem slope_test (g : ℝ → ℝ) (G : envelope g) (t : ℕ → ℝ) (inc : StrictMono t)
    (mid : t 0 = 1/2) (i : ℕ) :
    slope t (symmScore t g) i ≤ prev t (symmScore t g) i := by
  obtain ⟨m,at0,z⟩ := supporting g G t mid i
  have k : slope t (symmScore t g) i ≤ m := by
    unfold slope
    rw [div_le_iff₀ (sub_pos.mpr (inc (Nat.lt_succ_self i)))]
    linarith [z (i+1)]
  apply k.trans
  cases i with
  | zero => exact le_of_eq (at0 rfl)
  | succ j =>
    rw [prev,slope,le_div_iff₀ (sub_pos.mpr (inc (Nat.lt_succ_self j)))]
    linarith [z j]

theorem envelope_order (g : ℝ → ℝ) (G : envelope g)
    (t p q : ℕ → ℝ) (n : ℕ) (inc : StrictMono t) (mid : t 0 = 1/2)
    (mass : (∑ i ∈ range (n+1), p i) = ∑ i ∈ range (n+1), q i)
    (calls : ∀ i < n, avg n q t (hinge (t i)) ≤ avg n p t (hinge (t i))) :
    (∑ i ∈ range (n+1), p i * symmScore t g i) ≤
      ∑ i ∈ range (n+1), q i * symmScore t g i :=
  finite_order t _ p q n inc mass (fun i _ => slope_test g G t inc mid i) calls

end Hard
#print axioms Hard.supporting
#print axioms Hard.slope_test
#print axioms Hard.envelope_order

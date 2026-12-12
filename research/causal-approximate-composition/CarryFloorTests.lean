import CarryThreeProbes

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [Fintype M] {c ρ d : ℝ} (a : Atomic c ρ)

def ProbeBound (a : Atomic c ρ) (A : Pair I) (d : ℝ) :=
  ∀ (J : Type) [Fintype J] (C : Pair J), FloorProbe ρ C →
    fixed A C ≤ fixed (mirror a.pos) C+d

theorem finite_floor (A : Pair I) (h : Shared A) :
    ProbeBound a A d ↔ ThreeBounds a A d :=
  (atomic_iff a A h d).trans (price_three a A)

theorem floor_market [LinearOrder I] (q : Law I) (full : ∀ i, 0 < q.p i)
    (f : I → ℝ) (ord : StrictMono f) (s : ℝ) (d : ℝ) (M : Type) [Fintype M] :
    ReportBudget q f s (sampleThree a) (fun C => fixed (mirror a.pos) C+d) M ↔
    Feasible q f s (fun p => ProbeBound a (⟨p,q⟩ : Pair I) d) M := by
  rw [report_equivalent full ord]
  constructor
  · rintro ⟨F,G,y,k⟩
    exact ⟨F,G,y,(atomic_iff a _ (fun i _ => full i) d).mpr
      (fun C v => k C v (probes_ready a C v).1)⟩
  rintro ⟨F,G,y,k⟩
  exact ⟨F,G,y,fun C v _ => k Bool C (probes_ready a C v)⟩

theorem from_context {A : Pair I}
    (h : ContextBound (fun _ : Unit => A) (mirror a.pos) d) :
    ProbeBound a A d := by
  intro J _ C s
  rw [fixed_swap A C,fixed_swap (mirror _) C]
  simpa only [limit,end_step,fixed] using
    h J Bool C s.1 (fun _ => ()) (fun _ => .stop) (fun _ => trivial)

theorem losing_fraction {A : Pair I} (g : Shared A) (h : ProbeBound a A d) :
    ContextBound (fun _ : Unit => A) (mirror a.pos) (d/(1-ρ)) := by
  obtain ⟨r,y,k⟩ := (finite_floor a A g).mp h
  have u := (atom_bounds a).2.2.1
  have w : 0 ≤ d := (deficit_nonneg _ _).trans r
  have v : d ≤ d/(1-ρ) := (le_div_iff₀ u).mpr (by linarith [mul_nonneg w a.floor.le])
  apply (mirror_margin A a.pos a.small g (w.trans v)).mpr
  refine ⟨r.trans v,?_,y.trans (mul_le_mul_of_nonneg_left v (by linarith [a.pos]))⟩
  have b : 0 ≤ testGap A (mirror a.pos) (farPrice c ρ) := by
    rw [gap_far A a.pos a.small.le (atom_bounds a).2.2.2.2]
    exact profile_nonneg _ _
  rw [le_div_iff₀ u]
  linarith only [k,mul_nonneg a.floor.le b]

theorem right_vanish {A : Pair I} (z : deficit A c = 0) :
    testGap A (mirror a.pos) (farPrice c ρ) ≤ 0 := by
  apply (gap_decreases A a.pos a.small.le le_rfl (atom_bounds a).2.2.2.2).trans
  rw [gap_at_reciprocal A a.pos a.small.le,z,zero_div]

end Carry

#print axioms Carry.finite_floor
#print axioms Carry.floor_market
#print axioms Carry.from_context
#print axioms Carry.losing_fraction
#print axioms Carry.right_vanish

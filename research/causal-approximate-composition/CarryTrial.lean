import CarrySample
import CarryReport
import CarryCompare

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M J : Type} [Fintype I] [LinearOrder I] [Fintype M] [Fintype J]
variable {q : Law I} {c : I → ℝ} {s d : ℝ} {B : Pair J}

def Listed (H : ProbeIndex B → Pair Bool) (C : Pair Bool) := ∃ r, H r = C

theorem report_finite (full : ∀ i, 0 < q.p i) (ord : StrictMono c)
    (n : 0 ≤ d) (r : Shared B) {H : ProbeIndex B → Pair Bool} (list : CompleteList q B d H) :
    ReportBudget q c s (Listed H) (fun C => fixed B C+d) M ↔
      Feasible q c s (fun p => ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d) M := by
  rw [report_equivalent full ord]
  constructor
  · rintro ⟨F,G,y,k⟩
    obtain ⟨j,u⟩ := threshold_names F q
    have row := shared_thresholds ord.monotone u y q
    obtain ⟨a,g,_,safe,best,down⟩ := best_thresholds ord.monotone full
      ⟨_,capacity_iff.mp row⟩
    let p := outputLaw q (pureLaw ∘ a) g
    let w := outputLaw q F G
    refine ⟨pureLaw ∘ a,g,safe,?_⟩
    apply list.2 p (fun z _ => exact_ticks best full z)
    intro x
    have v : Weaker (⟨p,q⟩ : Pair I) (⟨w,q⟩ : Pair I) := down w (capacity_iff.mp row)
    have e := fixed_order (fun i _ => full i) (fun i _ => full i) v (H x)
    rw [fixed_swap (H x),fixed_swap (H x)] at e
    exact e.trans (k (H x) ⟨x,rfl⟩ (list.1 x))
  rintro ⟨F,G,y,k⟩
  refine ⟨F,G,y,?_⟩
  intro C _ a
  exact (one_context n (fun i _ => full i) r).mp k C a

/-- The same finite family works for every physical width, every
strictly ordered fee vector, and every allowed first-stage slack. -/
theorem finite_report_family (full : ∀ i, 0 < q.p i) (n : 0 ≤ d) (r : Shared B) :
    ∃ H : ProbeIndex B → Pair Bool, (∀ x, Shared (H x)) ∧
      ∀ (c : I → ℝ), StrictMono c → ∀ (s : ℝ) (M : Type) [Fintype M],
      ReportBudget q c s (Listed H) (fun C => fixed B C+d) M ↔
        Feasible q c s (fun p => ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d) M := by
  obtain ⟨H,k⟩ := build_list full r n
  exact ⟨H,k.1,fun _ o _ _ _ => report_finite full o n r k⟩

end Carry

#print axioms Carry.report_finite
#print axioms Carry.finite_report_family

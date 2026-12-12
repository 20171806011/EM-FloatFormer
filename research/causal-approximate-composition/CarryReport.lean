import CarryWinning
import CarrySlopes
import CarryPremium

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M J : Type} [Fintype I] [LinearOrder I] [Fintype M] [Fintype J]

/-- A report and a blind purchase policy are installed once. No menu
index, coupon law or final cutoff is supplied to either part. Regret
is against every feasible full-information policy in the same world. -/
def ReportBudget (q : Law I) (c : I → ℝ) (s : ℝ) (menu : Pair J → Prop)
    (limit : Pair J → ℝ) (M : Type) [Fintype M] :=
  ∃ (F : Channel I M) (G : Channel M I) (w : I → ℝ),
    Safe c s F G ∧ ∀ (C : Pair J), menu C → Shared C →
      erasedOK (outputLaw q F G) C w ∧
      ∀ f, UpperTest C f → ∀ K t, informedOK c C K t →
        erasedRisk (outputLaw q F G) C w f - informedRisk q C K t f ≤ limit C

variable {q : Law I} {c : I → ℝ} {s d : ℝ} {B : Pair J}

/-- The same redesigned writer works against the entire menu. -/
theorem report_equivalent (full : ∀ i, 0 < q.p i) (ord : StrictMono c)
    (menu : Pair J → Prop) (limit : Pair J → ℝ) :
    ReportBudget q c s menu limit M ↔
      Feasible q c s (fun p => ∀ C, menu C → Shared C →
        fixed (⟨p,q⟩ : Pair I) C ≤ limit C) M := by
  constructor
  · rintro ⟨F,G,w,h,t⟩
    obtain ⟨j,u⟩ := threshold_names F q
    have row := shared_thresholds ord.monotone u h q
    obtain ⟨a,k,_,y,g,_⟩ := best_thresholds ord.monotone full
      ⟨_,capacity_iff.mp row⟩
    refine ⟨pureLaw ∘ a,k,y,?_⟩
    intro C m r
    let f := winningTest (outputLaw q (pureLaw ∘ a) k) q C
    have good : UpperTest C f := winning_valid g full C
    obtain ⟨er,bd⟩ := t C m r
    obtain ⟨copy,price⟩ := informed_copy q c C f
    have v := bd f good _ _ copy
    rw [erased_only r er,price] at v
    exact (winning_robust g full row C).trans v
  rintro ⟨F,G,a,k⟩
  refine ⟨F,G,fun _ => 0,a,?_⟩
  intro C m r
  have h := skip_ready (outputLaw q F G) C
  refine ⟨h,?_⟩
  intro f t K y v
  rw [erased_only r h]
  have w := market_upper (⟨outputLaw q F G,q⟩ : Pair I) C t
  exact le_trans (sub_le_sub le_rfl (informed_minimum q ord t K y v)) (w.trans (k C m r))

theorem report_single (full : ∀ i, 0 < q.p i) (ord : StrictMono c)
    {C : Pair J} (r : Shared C) (d : ℝ) :
    ReportBudget q c s (fun t => t = C) (fun _ => tv C+d) M ↔
      Feasible q c s (fun p => premium (⟨p,q⟩ : Pair I) C ≤ d) M := by
  rw [report_equivalent full ord]
  have eq (p : Law I) :
      (∀ D : Pair J, D = C → Shared D → fixed (⟨p,q⟩ : Pair I) D ≤ tv C+d) ↔
      premium (⟨p,q⟩ : Pair I) C ≤ d := by
    simp only [premium]
    constructor
    · intro h; linarith only [h C rfl r]
    · rintro h D rfl _; linarith only [h]
  simp only [Feasible,eq]

theorem report_universal (full : ∀ i, 0 < q.p i) (ord : StrictMono c)
    (n : 0 ≤ d) (r : Shared B) :
    ReportBudget q c s (fun _ : Pair Bool => True) (fun C => fixed B C+d) M ↔
      Feasible q c s (fun p => ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d) M := by
  rw [report_equivalent full ord]
  have eq (p : Law I) :
      (∀ D : Pair Bool, True → Shared D → fixed (⟨p,q⟩ : Pair I) D ≤ fixed B D+d) ↔
      ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d := by
    have a : Shared (⟨p,q⟩ : Pair I) := fun i _ => full i
    simp only [binary_suffix_margin n a r,all_margins n (fun _ => a) r,forall_const]
  simp only [Feasible,eq]

end Carry

#print axioms Carry.report_equivalent
#print axioms Carry.report_single
#print axioms Carry.report_universal

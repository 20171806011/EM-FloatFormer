import CarryTrial

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M J Z : Type} [Fintype I] [LinearOrder I] [Fintype M] [Fintype J] [Fintype Z]

/-- The task designer fixes a known severity for each hidden task.
This uses only the prescribed reference and the offered challenge. -/
def severity (B : Pair J) (d : ℝ) (C : Pair Z) := (tv B+d)/(fixed B C+d)

def OneLimit (q : Law I) (c : I → ℝ) (s : ℝ) (menu : Pair Z → Prop)
    (B : Pair J) (d : ℝ) (M : Type) [Fintype M] :=
  ∃ (F : Channel I M) (G : Channel M I) (w : I → ℝ),
    Safe c s F G ∧ ∀ (C : Pair Z), menu C → Shared C →
      erasedOK (outputLaw q F G) C w ∧
      ∀ f, UpperTest C f → ∀ K t, informedOK c C K t →
        severity B d C * erasedRisk (outputLaw q F G) C w f -
        severity B d C * informedRisk q C K t f ≤ tv B+d

variable {q : Law I} {c : I → ℝ} {s d : ℝ} {B : Pair J}

theorem fixed_base (B : Pair J) (C : Pair Z) : tv B ≤ fixed B C := by
  simp only [tv,tail,one_mul,fixed]
  exact sum_le_sum fun i _ => tail_floor C _ _

theorem severity_in (h : 0 < tv B+d) (C : Pair Z) :
    0 < severity B d C ∧ severity B d C ≤ 1 := by
  have p := add_le_add_left (fixed_base B C) d
  have k : tv B+d ≤ fixed B C+d := by linarith
  exact ⟨div_pos h (h.trans_le k),(div_le_iff₀ (h.trans_le k)).mpr (by simpa using k)⟩

theorem single_limit (h : 0 < tv B+d) (C : Pair Z) (x y : ℝ) :
    severity B d C*x-severity B d C*y ≤ tv B+d ↔ x-y ≤ fixed B C+d := by
  have a : 0 < fixed B C+d := h.trans_le (by linarith [fixed_base B C])
  rw [← mul_sub]
  have k : severity B d C*(fixed B C+d) = tv B+d := div_mul_cancel₀ _ a.ne'
  exact k ▸ (mul_le_mul_iff_right₀ (severity_in h C).1)

theorem common_limit (h : 0 < tv B+d) (menu : Pair Z → Prop) :
    OneLimit q c s menu B d M ↔ ReportBudget q c s menu (fun C => fixed B C+d) M := by
  simp only [OneLimit,ReportBudget,single_limit h]

theorem finite_absolute (full : ∀ i, 0 < q.p i) (n : 0 ≤ d) (r : Shared B)
    (h : 0 < tv B+d) :
    ∃ H : ProbeIndex B → Pair Bool, (∀ x, Shared (H x)) ∧
      ∀ (c : I → ℝ), StrictMono c → ∀ (s : ℝ) (M : Type) [Fintype M],
      OneLimit q c s (Listed H) B d M ↔
        Feasible q c s (fun p => ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d) M := by
  obtain ⟨H,a,b⟩ := finite_report_family full n r
  exact ⟨H,a,fun c o s M _ => (common_limit h _).trans (b c o s M)⟩

/-- A single independent prepaid challenge has the same memory price
as the statistical objective of any given finite ready plan. -/
theorem ticket_plan {t : Plan J} (a : Ready t) :
    ∃ n : ℕ, ∃ C : Pair (Fin (n+1)), Shared C ∧ tv C = limit t 1 1 ∧
      ∀ (q : Law I), (∀ i, 0 < q.p i) → ∀ (c : I → ℝ), StrictMono c →
      ∀ (s d : ℝ) (M : Type) [Fintype M],
      ReportBudget q c s (fun D => D = C) (fun _ => limit t 1 1+d) M ↔
        Feasible q c s (fun p => step (⟨p,q⟩ : Pair I) (limit t) 1 1 - limit t 1 1 ≤ d) M := by
  obtain ⟨n,C,r,u,w⟩ := one_experiment a
  refine ⟨n,C,r,u,?_⟩
  intro q full c ord s d M _
  rw [← u,report_single full ord r]
  simp only [Feasible,premium,w]

end Carry

#print axioms Carry.fixed_base
#print axioms Carry.severity_in
#print axioms Carry.single_limit
#print axioms Carry.common_limit
#print axioms Carry.finite_absolute
#print axioms Carry.ticket_plan

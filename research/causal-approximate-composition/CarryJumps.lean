import CarryBreakpoint

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {M : Type} [Fintype M]
variable {n : ℕ} [NeZero n]

theorem low_needs_every (v : OneLimit (geometricRow n) fare 0 twoOffers halfMirror (tightFee n) M) :
    n ≤ Fintype.card M := by
  have p := mass_pos n
  obtain ⟨s,h,u,e,_⟩ := two_offer_lower geometric_pos
    (show 0 ≤ tightFee n by unfold tightFee; linarith) v
  have q : Function.Surjective h := by
    intro i
    have k : before (geometricRow n) i < cdf s i := by
      unfold tightFee at e
      linarith only [e,p,geometric_prefix i,low_cost s (geometricRow n) (1/2) i]
    obtain ⟨m,x,y⟩ := u i ((before_nn _ _).trans_lt k)
    refine ⟨m,le_antisymm ?_ (le_of_not_gt fun t =>
      k.not_ge (y.trans (cdf_before _ t)))⟩
    exact Nat.le_of_succ_le_succ (fare_rank.mp x)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ q

/-- A fixed common regret level for the full-information comparator.
The second menu contains only two binary challenges. -/
theorem priced_pair (k : ℕ) [NeZero (2*k)] :
    let n := 2*k
    let q := geometricRow n
    let d := tightFee n
    OneLimit q fare 0 (fun C => C = halfMirror) halfMirror d (Fin k) ∧
    (∀ (M : Type) [Fintype M], OneLimit q fare 0 (fun C => C = halfMirror)
      halfMirror d M → k ≤ Fintype.card M) ∧
    OneLimit q fare 0 twoOffers halfMirror d (Fin k ⊕ Fin k) ∧
    (∀ (M : Type) [Fintype M], OneLimit q fare 0 twoOffers halfMirror d M →
      n ≤ Fintype.card M) := by
  intro n q d
  have p : 0 ≤ d := div_nonneg (mass_pos n).le (by norm_num)
  obtain ⟨a,b,r,_⟩ := double_is_sharp k
  exact ⟨(one_offer geometric_pos p).mpr a,
    fun M _ w => b M ((one_offer geometric_pos p).mp w),two_offer_upper geometric_pos p r,
    fun _ _ w => low_needs_every w⟩

/-- No scaling of any binary loss. The two suffix laws are strictly
positive, cost the same, and have the very same individual value.
The shifted law alone forces n names, even for a single known shift. -/
theorem invisible_jump (k : ℕ) [NeZero (2*k)] {x : ℝ} (l : 0 < x) (h : x < 1/3) :
    let n := 2*k
    let q := geometricRow n
    let budget := fun _ : Pair Bool => 1/3+tightFee n
    ReportBudget q fare 0 (fun C => C = halfMirror) budget (Fin k) ∧
    (∀ (M : Type) [Fintype M], ReportBudget q fare 0 (fun C => C = halfMirror) budget M →
      k ≤ Fintype.card M) ∧
    ReportBudget q fare 0 (InWindow x) budget (Fin n) ∧
    (∀ (M : Type) [Fintype M], ReportBudget q fare 0 (fun C => C = shifted x l.le h)
      budget M → n ≤ Fintype.card M) := by
  intro n q budget
  have v : 2 ≤ n := by
    have g : 2*k ≠ 0 := NeZero.ne _
    unfold n;omega
  have p : 0 ≤ tightFee n := div_nonneg (mass_pos n).le (by norm_num)
  have t (M : Type) [Fintype M] :
      ReportBudget q fare 0 (fun C => C = halfMirror) budget M ↔
        Feasible q fare 0 (fun s => premium (⟨s,q⟩ : Pair _) halfMirror ≤ tightFee n) M := by
    unfold budget
    rw [← half_baselines.1]
    exact report_single geometric_pos fare_strict one_shared _
  obtain ⟨a,b,_,_⟩ := double_is_sharp k
  exact ⟨(t _).mpr a,fun M _ w => b M ((t M).mp w),
    exact_record n _ p x (fun _ i => i),fun _ _ w => need_all (menu := fun C => C = shifted x l.le h) v l h rfl w⟩


end Carry

#print axioms Carry.low_needs_every
#print axioms Carry.priced_pair
#print axioms Carry.invisible_jump

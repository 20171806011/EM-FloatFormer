import Threshold
import Obstructions
import SCC
import Blocks

/-! One deterministic message is written before the query. The chosen read
is a function only of that message and the query. Loss uses the original
finite sum including both wrong-sheet and squared residual losses. -/
namespace M5.Dec08
open Obstructions
variable {H Q M : Type} [DecidableEq H] [Inhabited H]

def Achieves (j : Q → Bool → H → Nat) (c : H → M) (act : M → Q → Bool)
    (N h : Nat) : Prop :=
  ∃ d : Q → M → Nat → H × Nat, ∀ q x,
    M5Grid.risk (fun z => j q (act (c z) q) z) c N h (d q) x ≤ (N+N)*(h*h)

theorem achieves_iff_safe (j : Q → Bool → H → Nat) (c : H → M) (act : M → Q → Bool)
    {N h : Nat} (pos : 0<h) (small : 2*h<N) :
    Achieves j c act N h ↔ Safe (gapBad j 2) c act :=
  (Threshold.risk_iff_gap _ c pos small).trans (safe_iff_gaps j 2 c act).symm

theorem zero_iff_safe (j : Q → Bool → H → Nat) (c : H → M) (act : M → Q → Bool)
    {N : Nat} (pos : 0<N) : Achieves j c act N 0 ↔ Safe (gapBad j 1) c act := by
  classical
  rw [safe_iff_gaps]
  constructor
  · rintro ⟨d,hd⟩ q
    apply (M5Grid.zero_iff_gap _ c N pos).mp
    exact ⟨d q,fun x => Nat.eq_zero_of_le_zero (by simpa using hd q x)⟩
  · intro ok
    have each (q : Q) := (M5Grid.zero_iff_gap (fun x => j q (act (c x) q) x) c N pos).mpr (ok q)
    exact ⟨fun q => (each q).choose, fun q x => by simp [(each q).choose_spec x]⟩

def Budget (j : Q → Bool → H → Nat) (N h K : Nat) : Prop :=
  ∃ (c : H → Fin K) (act : Fin K → Q → Bool), Achieves j c act N h

theorem budget_iff_obstructions (rows : List H) (complete : ∀ x, x ∈ rows)
    (j : Q → Bool → H → Nat) (K : Nat) {N h : Nat} (pos : 0<h) (small : 2*h<N) :
    Budget j N h K ↔ Colorable (gapBad j 2) K := by
  rw [← budget_iff_colorable rows complete]
  simp only [Budget, Feasible, achieves_iff_safe _ _ _ pos small]

theorem zero_budget_iff_obstructions (rows : List H) (complete : ∀ x, x ∈ rows)
    (j : Q → Bool → H → Nat) (K : Nat) {N : Nat} (pos : 0<N) :
    Budget j N 0 K ↔ Colorable (gapBad j 1) K := by
  rw [← budget_iff_colorable rows complete]
  simp only [Budget, Feasible, zero_iff_safe _ _ _ pos]

theorem least_risk_iff_chromatic (rows : List H) (complete : ∀ x, x ∈ rows)
    (j : Q → Bool → H → Nat) (K : Nat) {N h : Nat} (pos : 0<h) (small : 2*h<N) :
    Least (Budget j N h) K ↔ Least (Colorable (gapBad j 2)) K := by
  simp only [Least, budget_iff_obstructions rows complete _ _ pos small]

omit [Inhabited H] in
theorem safe_iff_valid (t : OneBit.Table H) (g : Nat) (s : Bool → OneBit.Plan) (m : H → Bool) :
    Safe (gapBad t g) m (fun b => OneBit.action (s b)) ↔ OneBit.valid t g s m := by
  rw [safe_iff_gaps]
  constructor <;> intro h q x y ne same <;> have a := h q x y ne same
  · rw [←same] at a
    exact a
  · rw [←same]
    exact a

omit [Inhabited H] in
theorem binary_budget_iff_plans (t : OneBit.Table H) (g : Nat) :
    Feasible (gapBad t g) 2 ↔ ∃ s m, OneBit.valid t g s m := by
  let bit (u : Fin 2) := decide (u.val = 1)
  let label (b : Bool) : Fin 2 := if b then 1 else 0
  have lb (u : Fin 2) : label (bit u) = u := by
    apply Fin.ext
    by_cases h : u.val = 1 <;> simp [label,bit,h] <;> omega
  have bl (b : Bool) : bit (label b) = b := by cases b <;> rfl
  constructor
  · rintro ⟨c,a,ok⟩
    let s (b : Bool) := Blocks.encodePlan (a (label b))
    refine ⟨s,fun x => bit (c x),(safe_iff_valid _ _ _ _).1 ?_⟩
    intro q x y eq
    have same : c x = c y := (lb _).symm.trans ((congrArg label eq).trans (lb _))
    simpa [s,Blocks.action_encode,lb] using ok q x y same
  · rintro ⟨s,m,v⟩
    refine ⟨fun x => label (m x),fun u => OneBit.action (s (bit u)),?_⟩
    intro q x y eq
    have same : m x = m y := (bl _).symm.trans ((congrArg bit eq).trans (bl _))
    simpa [bl] using (safe_iff_valid _ _ _ _).2 v q x y same

theorem binary_risk_iff_ten_scc (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) {N h : Nat} (pos : 0<h) (small : 2*h<N) :
    Budget t N h 2 ↔ ∃ p ∈ OneBit.plans, ∀ x,
      ¬ (OneBit.Path (OneBit.arc t 2 (OneBit.select p)) (x,false) (x,true) ∧
         OneBit.Path (OneBit.arc t 2 (OneBit.select p)) (x,true) (x,false)) := by
  rw [budget_iff_obstructions rows complete _ _ pos small,
      ←budget_iff_colorable rows complete, binary_budget_iff_plans,
      SCC.ten_iff_noncontradictory rows complete]

/-- Deterministic verification for a proposed code and menu, in two pair
scans (one per query). Inputs can be given as arrays indexed by finite rows. -/
def verifyPlan (rows : List H) (t : OneBit.Table H) (g : Nat) {K : Nat}
    (c : H → Fin K) (a : Fin K → Bool → Bool) : Bool :=
  [false,true].all fun q => rows.all fun x => rows.all fun y =>
    !(decide (c x = c y) && gapBad t g q (a (c x) q) x y)

omit [Inhabited H] in
theorem verifyPlan_iff (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) (g : Nat) {K : Nat} (c : H → Fin K) (a : Fin K → Bool → Bool) :
    verifyPlan rows t g c a = true ↔ Safe (gapBad t g) c a := by
  simp only [verifyPlan,List.all_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp,
    decide_eq_true_eq,Safe]
  constructor
  · intro h q x y
    exact h q (by cases q <;> decide) x (complete x) y (complete y)
  · intro h q _ x _ y _
    exact h q x y

theorem positive_budget_iff_certificate (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) (K : Nat) {N h : Nat} (pos : 0<h) (small : 2*h<N) :
    Budget t N h K ↔ ∃ c : H → Fin K, ∃ a, verifyPlan rows t 2 c a = true := by
  simp only [Budget,verifyPlan_iff rows complete,achieves_iff_safe _ _ _ pos small]

#print axioms verifyPlan_iff
#print axioms positive_budget_iff_certificate
#print axioms achieves_iff_safe
#print axioms zero_iff_safe
#print axioms budget_iff_obstructions
#print axioms zero_budget_iff_obstructions
#print axioms least_risk_iff_chromatic
#print axioms safe_iff_valid
#print axioms binary_budget_iff_plans
#print axioms binary_risk_iff_ten_scc
end M5.Dec08

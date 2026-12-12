import SeamMenu

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {M R D : Type} [Fintype M] [Fintype R]

def Supported (E : Finset (R × R)) (T : Channel R R) :=
  ∀ r s, 0 < T.p r s → (r,s) ∈ E

def Complete (E : Finset (R × R)) := ∀ r, ∃ s, (r,s) ∈ E

def nextMass (p : R → ℝ) (T : Channel R R) (s : R) := ∑ r, p r * T.p r s

theorem next_total (p : R → ℝ) (norm : ∑ r, p r = 1) (T : Channel R R) :
    ∑ s, nextMass p T s = 1 := by
  unfold nextMass
  rw [sum_comm]
  simp only [← mul_sum,T.rows,mul_one,norm]

theorem flow_channel (E : Finset (R × R)) (p : R → ℝ)
    (full : ∀ r, 0 < p r) (service : Complete E)
    (f : R → R → ℝ) (ok : ∀ r s, 0 ≤ f r s ∧ (0 < f r s → (r,s) ∈ E))
    (rows : ∀ r, ∑ s, f r s ≤ p r) :
    ∃ T : Channel R R, Supported E T ∧ ∀ r s, f r s ≤ p r * T.p r s := by
  unfold Complete at service
  choose t ht using service
  let g := fun r s => f r s + if t r = s then p r - ∑ j, f r j else 0
  have le (r s) : f r s ≤ g r s := by
    unfold g
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr (rows r)
    exact le_rfl
  let T : Channel R R :=
    { p := fun r s => g r s / p r
      nn := fun r s => div_nonneg ((ok r s).1.trans (le _ _)) (full r).le
      rows := by
        intro r
        simp only [div_eq_mul_inv,← sum_mul,g,sum_add_distrib]
        simp [mul_inv_cancel₀ (full r).ne'] }
  refine ⟨T,?_,?_⟩
  · intro r s hp
    by_cases eq : t r = s
    · exact eq ▸ ht r
    have h : 0 < g r s := (div_pos_iff_of_pos_right (full r)).mp hp
    exact (ok r s).2 (by simpa [g,eq] using h)
  intro r s
  change f r s ≤ p r * (g r s / p r)
  rw [mul_div_cancel₀ _ (full r).ne']
  exact le _ _

theorem graph_price (E : Finset (R × R)) (p : R → ℝ) (full : ∀ r, 0 < p r)
    (total : ∑ r, p r = 1) (e : ℝ) :
    (∃ T : Channel R R, Supported E T ∧ variation (nextMass p T) p ≤ e) ↔
      Complete E ∧ ∀ S, shortage E p p S ≤ e := by
  constructor
  · rintro ⟨T,ht,success⟩
    constructor
    · intro r
      obtain ⟨s,hs⟩ := channel_some T r
      exact ⟨s,ht _ _ hs⟩
    intro S
    have bound := route_bound (E := E) (a := p) (f := fun r s => p r * T.p r s)
      (fun r s => ⟨mul_nonneg (full r).le (T.nn r s),fun h =>
        ht _ _ ((nonneg_product (full r).le (T.nn r s)).mp h).2⟩)
      (fun r => by rw [← mul_sum,T.rows,mul_one]) S
    exact (sub_le_sub_right bound _).trans ((event_le_variation _ _ (targets E S)).trans success)
  rintro ⟨service,h⟩
  obtain ⟨f,hf,rows,cols,hit⟩ :=
    some_flow E p p e (fun r => (full r).le) (fun r => (full r).le) total h
  obtain ⟨T,ht,le⟩ := flow_channel E p full service f hf rows
  refine ⟨T,ht,?_⟩
  have g : 1-e ≤ coveredMass (nextMass p T) p :=
    hit.trans (sum_le_sum fun s _ => le_min (sum_le_sum fun r _ => le r s) (cols s))
  linarith [covered_exact (nextMass p T) p (next_total p total T)]

def InPort (A : Kernel Unit (Unit × R) D) (t : M → D → ℕ) (r : R) (m : M) :=
  ∀ d, bills A r d ≤ t m d

def OutPort (A : Kernel Unit (Unit × R) D) (t : M → D → ℕ) (m : M) (s : R) :=
  ∀ d, t m d ≤ bills A s d

def via (A : Kernel Unit (Unit × R) D) (t : M → D → ℕ) : Finset (R × R) :=
  univ.filter fun z => ∃ m, InPort A t z.1 m ∧ OutPort A t m z.2

def joinBills (A : Kernel Unit (Unit × R) D) (F : Channel R M) (m : M) (d : D) :=
  (univ.filter fun r => 0 < F.p r m).sup (fun r => bills A r d)

theorem via_from_safe (A : Kernel Unit (Unit × R) D) (full : ∀ r, 0 < oldMass A r)
    (F : Channel R M) (G : Channel M R) (safe : LedgerSafe A F G) :
    Supported (via A (joinBills A F)) (mix F G) := by
  intro r s pos
  obtain ⟨m,hr,hs⟩ := (mix_pos _ _ _ _).mp pos
  refine mem_filter.mpr ⟨mem_univ _,m,?_,?_⟩
  · exact fun d => le_sup (f := fun y => bills A y d) (mem_filter.mpr ⟨mem_univ _,hr⟩)
  · intro d
    apply Finset.sup_le
    exact fun y hy => (safe m s hs y (mem_filter.mp hy).2 () () (full y)).2 d

theorem direct_variation (A : Kernel Unit (Unit × R) D) (F : Channel R M)
    (G : Channel M R) (i : Unit) :
    variation (redraw A F G i) (A.p i) =
      variation (nextMass (oldMass A) (mix F G)) (oldMass A) := by
  cases i
  simp [Fintype.sum_prod_type,variation,redraw,nextMass,oldMass,mix]

end Seam

#print axioms Seam.next_total
#print axioms Seam.flow_channel
#print axioms Seam.graph_price
#print axioms Seam.via_from_safe
#print axioms Seam.direct_variation

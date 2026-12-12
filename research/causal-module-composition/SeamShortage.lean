import SeamHall

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {M R D : Type} [Fintype M] [Fintype R]

def addDrain (E : Finset (M × R)) : Finset (M × Option R) :=
  univ.filter fun z => ∀ j, z.2 = some j → (z.1,j) ∈ E

def addSlack (b : R → ℝ) (e : ℝ) : Option R → ℝ
  | none => e
  | some j => b j

theorem drain_some (E : Finset (M × R)) (S : Finset M) (j : R) :
    some j ∈ targets (addDrain E) S ↔ j ∈ targets E S := by
  simp [targets,addDrain]

theorem drain_nominal (E : Finset (M × R)) (S : Finset M) (ne : S.Nonempty) :
    none ∈ targets (addDrain E) S := by
  obtain ⟨m,hm⟩ := ne
  exact (targets_mem _ _ _).mpr ⟨m,hm,by simp [addDrain]⟩

theorem drained (E : Finset (M × R)) (a : M → ℝ) (b : R → ℝ) (e : ℝ)
    (h : ∀ S, shortage E a b S ≤ e) :
    Supplied (addDrain E) a (addSlack b e) := by
  intro S
  by_cases ne : S.Nonempty
  · have he : ∑ j ∈ targets (addDrain E) S, addSlack b e j =
        e + ∑ j ∈ targets E S, b j := by
      rw [show targets (addDrain E) S = univ.filter (fun z => z ∈ targets (addDrain E) S)
        from by ext; simp]
      simp only [sum_filter,Fintype.sum_option,ite_eq_left (drain_nominal E S ne),
        drain_some,addSlack]
      rw [← sum_filter]
      simp
    unfold shortage
    rw [he]
    have g := h S
    unfold shortage at g
    linarith
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp [shortage,targets]

theorem some_flow (E : Finset (M × R)) (a : M → ℝ) (b : R → ℝ) (e : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (total : ∑ i, a i = 1)
    (h : ∀ S, shortage E a b S ≤ e) :
    ∃ f : M → R → ℝ,
      (∀ i j, 0 ≤ f i j ∧ (0 < f i j → (i,j) ∈ E)) ∧
      (∀ i, ∑ j, f i j ≤ a i) ∧ (∀ j, ∑ i, f i j ≤ b j) ∧ 1-e ≤ ∑ j, ∑ i, f i j := by
  have nn : 0 ≤ e := by simpa [shortage,targets] using h ∅
  have bn : ∀ j, 0 ≤ addSlack b e j := by
    rintro (_|j)
    · exact nn
    exact hb j
  obtain ⟨f,hf,rows,cols⟩ := weighted_route _ a _ ha bn (drained E a b e h)
  refine ⟨fun i j => f i (some j),?_,?_,fun j => cols (some j),?_⟩
  · intro i j
    refine ⟨(hf _ _).1,?_⟩
    intro g
    exact (mem_filter.mp ((hf _ _).2 g)).2 j rfl
  · intro i
    have r := rows i
    rw [Fintype.sum_option] at r
    exact (le_add_of_nonneg_left (hf i none).1).trans r.le
  · rw [sum_comm]
    have eq : ∑ i, ∑ j, f i j = 1 := by simp only [rows,total]
    simp only [Fintype.sum_option,sum_add_distrib] at eq
    have le : ∑ i, f i none ≤ e := cols none
    linarith

def routes (A : Kernel Unit (Unit × R) D) (F : Channel R M) : Finset (M × R) :=
  univ.filter fun z => Eligible A F z.1 z.2

def clump (A : Kernel Unit (Unit × R) D) (F : Channel R M) (m : M) :=
  grouped A F () () m

def oldMass (A : Kernel Unit (Unit × R) D) (s : R) := A.p () ((),s)

theorem clump_sum (A : Kernel Unit (Unit × R) D) (F : Channel R M) :
    ∑ m, clump A F m = 1 := by
  unfold clump grouped
  rw [sum_comm]
  simp only [← mul_sum,F.rows,mul_one]
  simpa [Fintype.sum_prod_type] using A.norm ()

def Deficits (A : Kernel Unit (Unit × R) D) (F : Channel R M) (e : ℝ) :=
  ∀ S, shortage (routes A F) (clump A F) (oldMass A) S ≤ e

theorem shortage_lp (A : Kernel Unit (Unit × R) D) (F : Channel R M)
    {e : ℝ} (h : Deficits A F e) : LP A F (1-e) := by
  obtain ⟨f,hf,rows,cols,total⟩ := some_flow (routes A F) (clump A F) (oldMass A) e
    (fun m => grouped_nn A F () () m) (fun s => A.nn () ((),s)) (clump_sum A F) h
  let g := fun m s => f m s / clump A F m
  have nn (m) : 0 ≤ clump A F m := grouped_nn _ _ _ _ _
  have he (m s) : clump A F m * g m s = f m s := by
    unfold g
    rcases (nn m).eq_or_lt with z|p
    · have le := (single_le_sum (fun j _ => (hf m j).1) (mem_univ s)).trans (rows m)
      rw [← z] at le
      rw [le_antisymm le (hf m s).1,zero_div,mul_zero]
    exact mul_div_cancel₀ _ p.ne'
  refine ⟨g,fun _ z => ∑ m, f m z.2,?_,?_,?_,?_⟩
  · intro m s
    refine ⟨div_nonneg (hf m s).1 (nn m),?_⟩
    intro pos
    have hp := (hf m s).2 (lt_of_not_ge fun bad => by
      rw [show g m s = 0 by simp [g,le_antisymm bad (hf m s).1]] at pos
      exact lt_irrefl _ pos)
    exact (mem_filter.mp hp).2
  · intro m
    unfold g
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    rcases (nn m).eq_or_lt with z|p
    · simp [← z]
    exact (div_le_one p).mpr (rows m)
  · rintro ⟨⟩ ⟨⟨⟩,s⟩
    refine ⟨sum_nonneg fun i _ => (hf i s).1,cols _,le_of_eq ?_⟩
    exact sum_congr rfl fun i _ => (he i s).symm
  · intro i
    simpa [Fintype.sum_prod_type] using total

theorem direct_price (A : Kernel Unit (Unit × R) D) (F : Channel R M)
    (G : Channel M R) :
    variation (redraw A F G ()) (A.p ()) =
      variation (fun s => ∑ m, clump A F m * G.p m s) (oldMass A) := by
  rw [← delivered_redraw]
  simp [variation,Fintype.sum_prod_type,clump,delivered,oldMass]

theorem safe_shortage (A : Kernel Unit (Unit × R) D) (F : Channel R M)
    (G : Channel M R) (safe : LedgerSafe A F G)
    {e : ℝ} (h : variation (redraw A F G ()) (A.p ()) ≤ e) : Deficits A F e := by
  let f := fun m s => clump A F m * G.p m s
  have nn (m) : 0 ≤ clump A F m := grouped_nn _ _ _ _ _
  have ok (m s) : 0 ≤ f m s ∧ (0 < f m s → (m,s) ∈ routes A F) := by
    refine ⟨mul_nonneg (nn m) (G.nn _ _),?_⟩
    intro pos
    have pair := (nonneg_product (nn m) (G.nn m s)).mp pos
    exact mem_filter.mpr ⟨mem_univ _,safe m s pair.2⟩
  have rows (m) : ∑ s, f m s = clump A F m := by unfold f; rw [← mul_sum,G.rows,mul_one]
  intro S
  have le := route_bound ok rows S
  rw [direct_price] at h
  exact (sub_le_sub_right le _).trans ((event_le_variation _ _ (targets (routes A F) S)).trans h)

def SinglePrice (A : Kernel Unit (Unit × R) D) (F : Channel R M) (e : ℝ) :=
  ContextMargin (freeGate Unit R D) (decoded A F Set.univ) {A} e

/-- Multiple resource coordinates, one physical start and no further latent state.
All decoding optimization reduces to the deficits of one bipartite graph. -/
theorem cut_shortage (A : Kernel Unit (Unit × R) D) (ok : A.ok ()) (F : Channel R M) (e : ℝ) :
    SinglePrice A F e ↔ Serviceable A F ∧ Deficits A F e := by
  have all : ∀ i, A.ok i := fun _ => ok
  constructor
  · intro h
    obtain ⟨G,hs,hv⟩ := (price_iff A all F e).mp h
    exact ⟨((contextual_lp A all F e).mp h).1,safe_shortage A F G hs (hv ())⟩
  rintro ⟨service,h⟩
  exact (contextual_lp A all F e).mpr ⟨service,shortage_lp _ _ h⟩

end Seam

#print axioms Seam.drain_some
#print axioms Seam.drain_nominal
#print axioms Seam.drained
#print axioms Seam.some_flow
#print axioms Seam.clump_sum
#print axioms Seam.shortage_lp
#print axioms Seam.direct_price
#print axioms Seam.safe_shortage
#print axioms Seam.cut_shortage

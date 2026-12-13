import SeamReach

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {M R D : Type} [Fintype M] [Fintype R]

def send (T : Channel R R) (u : R → R → M) : Channel R M where
  p r m := ∑ s, if u r s = m then T.p r s else 0
  nn r m := by
    apply sum_nonneg
    intro s _
    split
    · exact T.nn _ _
    exact le_rfl
  rows r := by
    rw [sum_comm]
    simp [T.rows]

theorem send_pos (T : Channel R R) (u : R → R → M) (r : R) (m : M) :
    0 < (send T u).p r m → ∃ s, u r s = m ∧ 0 < T.p r s := by
  have nn (s) : 0 ≤ if u r s = m then T.p r s else 0 := by
    split
    · exact T.nn _ _
    exact le_rfl
  intro h
  obtain ⟨s,_,pos⟩ := (sum_pos_iff_of_nonneg (fun s _ => nn s)).mp h
  split at pos
  · exact ⟨s,‹_›,pos⟩
  exact False.elim (lt_irrefl _ pos)

def assigned (A : Kernel Unit (Unit × R) D) (T : Channel R R) (u : R → R → M)
    (m : M) (s : R) :=
  ∑ r, if u r s = m then oldMass A r * T.p r s else 0

omit [Fintype M] in
theorem assigned_nn (A : Kernel Unit (Unit × R) D) (T : Channel R R)
    (u : R → R → M) (m : M) (s : R) : 0 ≤ assigned A T u m s := by
  apply sum_nonneg
  intro r _
  split
  · exact mul_nonneg (A.nn _ _) (T.nn _ _)
  exact le_rfl

theorem assigned_load (A : Kernel Unit (Unit × R) D) (T : Channel R R)
    (u : R → R → M) (m : M) :
    ∑ s, assigned A T u m s = clump A (send T u) m := by
  unfold assigned
  rw [sum_comm]
  simp only [clump,grouped,send,mul_sum,mul_ite,mul_zero,oldMass]

theorem assigned_target (A : Kernel Unit (Unit × R) D) (T : Channel R R)
    (u : R → R → M) (s : R) :
    ∑ m, assigned A T u m s = nextMass (oldMass A) T s := by
  unfold assigned
  rw [sum_comm]
  simp [nextMass]

def receive (A : Kernel Unit (Unit × R) D) (T : Channel R R)
    (u : R → R → M) (r₀ : R) : Channel M R where
  p m s := if 0 < clump A (send T u) m then
    assigned A T u m s / clump A (send T u) m else if r₀ = s then 1 else 0
  nn m s := by
    split
    · exact div_nonneg (assigned_nn _ _ _ _ _) (grouped_nn _ _ _ _ _)
    split <;> norm_num
  rows m := by
    by_cases live : 0 < clump A (send T u) m
    · simp only [ite_eq_left live,div_eq_mul_inv,← sum_mul,assigned_load,
        mul_inv_cancel₀ live.ne']
    simp [live]

theorem receive_flow (A : Kernel Unit (Unit × R) D) (T : Channel R R)
    (u : R → R → M) (r₀ : R) (m : M) (s : R) :
    clump A (send T u) m * (receive A T u r₀).p m s = assigned A T u m s := by
  have nn : 0 ≤ clump A (send T u) m := grouped_nn _ _ _ _ _
  rcases nn.eq_or_lt with z|live
  · have le := (single_le_sum (fun j _ => assigned_nn A T u m j) (mem_univ s)).trans
      (assigned_load A T u m).le
    rw [← z] at le
    rw [← z,zero_mul]
    exact le_antisymm (assigned_nn _ _ _ _ _) le
  simp only [receive,ite_eq_left live,mul_div_cancel₀ _ live.ne']

theorem receive_marginal (A : Kernel Unit (Unit × R) D) (T : Channel R R)
    (u : R → R → M) (r₀ : R) (s : R) :
    ∑ m, clump A (send T u) m * (receive A T u r₀).p m s = nextMass (oldMass A) T s := by
  simp only [receive_flow,assigned_target]

theorem emit_live (A : Kernel Unit (Unit × R) D) (full : ∀ r, 0 < oldMass A r)
    {F : Channel R M} {r : R} {m : M} (h : 0 < F.p r m) : 0 < clump A F m := by
  exact (mul_pos (full r) h).trans_le
    (single_le_sum (f := fun i => oldMass A i * F.p i m)
      (fun i _ => mul_nonneg (full i).le (F.nn _ _)) (mem_univ _))

theorem receive_pos (A : Kernel Unit (Unit × R) D) (T : Channel R R)
    (u : R → R → M) (r₀ : R) (m : M) (s : R) (live : 0 < clump A (send T u) m)
    (hs : 0 < (receive A T u r₀).p m s) :
    ∃ r, u r s = m ∧ 0 < T.p r s := by
  have ha : 0 < assigned A T u m s :=
    (mul_pos live hs).trans_eq (receive_flow A T u r₀ m s)
  have nn (r) : 0 ≤ if u r s = m then oldMass A r * T.p r s else 0 := by
    split
    · exact mul_nonneg (A.nn _ _) (T.nn _ _)
    exact le_rfl
  obtain ⟨r,_,g⟩ := (sum_pos_iff_of_nonneg (fun r _ => nn r)).mp ha
  split at g
  · exact ⟨r,‹_›,((nonneg_product (A.nn _ _) (T.nn _ _)).mp g).2⟩
  exact False.elim (lt_irrefl _ g)

theorem via_implementation (A : Kernel Unit (Unit × R) D) (full : ∀ r, 0 < oldMass A r)
    (t : M → D → ℕ) (T : Channel R R) (h : Supported (via A t) T) (r₀ : R) :
    ∃ F : Channel R M, ∃ G : Channel M R, LedgerSafe A F G ∧
      ∀ s, ∑ m, clump A F m * G.p m s = nextMass (oldMass A) T s := by
  obtain ⟨s₀,hs⟩ := channel_some T r₀
  obtain ⟨m₀,_⟩ := (mem_filter.mp (h _ _ hs)).2
  have choice (r s : R) : ∃ m, 0 < T.p r s → InPort A t r m ∧ OutPort A t m s := by
    by_cases pos : 0 < T.p r s
    · obtain ⟨m,valid⟩ := (mem_filter.mp (h _ _ pos)).2
      exact ⟨m,fun _ => valid⟩
    exact ⟨m₀,fun x => False.elim (pos x)⟩
  choose u hu using choice
  refine ⟨send T u,receive A T u r₀,?_,receive_marginal A T u r₀⟩
  intro m s hs r hr _ _ _
  obtain ⟨j,hj,pj⟩ := send_pos T u r m hr
  obtain ⟨i,hi,pi⟩ := receive_pos A T u r₀ m s (emit_live A full hr) hs
  have lower := (hu r j pj).1
  have upper := (hu i s pi).2
  rw [hj] at lower
  rw [hi] at upper
  exact ⟨full s,fun d => (lower d).trans (upper d)⟩

omit [Fintype M] in
theorem old_total (A : Kernel Unit (Unit × R) D) : ∑ r, oldMass A r = 1 := by
  simpa [Fintype.sum_prod_type,oldMass] using A.norm ()

/-- Joint choice of a stochastic writer and reader. The right side only searches
resource ceilings, then uses graph deficits. No controller products enter that side. -/
theorem joint_budget (A : Kernel Unit (Unit × R) D) (ok : A.ok ())
    (full : ∀ r, 0 < oldMass A r) (M : Type) [Fintype M] (r₀ : R) (e : ℝ) :
    (∃ F : Channel R M, SinglePrice A F e) ↔
      ∃ t : M → D → ℕ, Complete (via A t) ∧
        ∀ S, shortage (via A t) (oldMass A) (oldMass A) S ≤ e := by
  have all : ∀ i, A.ok i := fun _ => ok
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨G,hs,hv⟩ := (price_iff A all F e).mp h
    refine ⟨joinBills A F,(graph_price _ _ full (old_total A) e).mp
      ⟨mix F G,via_from_safe A full F G hs,?_⟩⟩
    rw [← direct_variation A F G ()]
    exact hv ()
  · rintro ⟨t,h⟩
    obtain ⟨T,ht,hv⟩ := (graph_price _ _ full (old_total A) e).mpr h
    obtain ⟨F,G,hs,hm⟩ := via_implementation A full t T ht r₀
    refine ⟨F,(price_iff A all F e).mpr ⟨G,hs,?_⟩⟩
    rintro ⟨⟩
    rw [direct_price]
    simp only [hm]
    exact hv

def joinLevel (A : Kernel Unit (Unit × R) D) (U : Finset R) (d : D) :=
  U.sup (fun r => bills A r d)

theorem finite_joint (A : Kernel Unit (Unit × R) D) (ok : A.ok ())
    (full : ∀ r, 0 < oldMass A r) (M : Type) [Fintype M] (r₀ : R) (e : ℝ) :
    (∃ F : Channel R M, AllMenus A F e) ↔
      ∃ U : M → Finset R, Complete (via A (joinLevel A ∘ U)) ∧
        ∀ S, shortage (via A (joinLevel A ∘ U)) (oldMass A) (oldMass A) S ≤ e := by
  simp only [menus_complete A ok full]
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨G,hs,hv⟩ := (price_iff A (fun _ => ok) F e).mp h
    refine ⟨fun m => univ.filter fun r => 0 < F.p r m,
      (graph_price _ _ full (old_total A) e).mp ⟨mix F G,via_from_safe A full F G hs,?_⟩⟩
    rw [← direct_variation A F G ()]
    exact hv ()
  · rintro ⟨U,h⟩
    exact (joint_budget A ok full M r₀ e).mpr ⟨joinLevel A ∘ U,h⟩

end Seam

#print axioms Seam.send_pos
#print axioms Seam.assigned_nn
#print axioms Seam.assigned_load
#print axioms Seam.assigned_target
#print axioms Seam.receive_flow
#print axioms Seam.receive_marginal
#print axioms Seam.emit_live
#print axioms Seam.receive_pos
#print axioms Seam.via_implementation
#print axioms Seam.old_total
#print axioms Seam.joint_budget
#print axioms Seam.finite_joint

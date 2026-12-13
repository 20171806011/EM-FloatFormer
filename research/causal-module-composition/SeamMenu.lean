import SeamShortage

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {M R D : Type} [Fintype M] [Fintype R]

def bills (A : Kernel Unit (Unit × R) D) (r : R) (d : D) := A.peak () ((),r) d

def Worse (A : Kernel Unit (Unit × R) D) (r s : R) := ∀ d, bills A r d ≤ bills A s d

def Up (A : Kernel Unit (Unit × R) D) (U : Finset R) :=
  ∀ r ∈ U, ∀ s, Worse A r s → s ∈ U

def menuCap (A : Kernel Unit (Unit × R) D) (d : D) := univ.sup fun r => bills A r d

def TariffOK (A : Kernel Unit (Unit × R) D) (F : Channel R M) (G : Channel M R) :=
  ∀ r m s, 0 < F.p r m → 0 < G.p m s → ∀ d,
    bills A r d + (menuCap A d - bills A s d) ≤ menuCap A d

def menuRisk (A : Kernel Unit (Unit × R) D) (F : Channel R M) (G : Channel M R)
    (U : Finset R) := ∑ s ∈ U, ∑ m, clump A F m * G.p m s

theorem tariff_safe (A : Kernel Unit (Unit × R) D) (full : ∀ r, 0 < oldMass A r)
    (F : Channel R M) (G : Channel M R) :
    TariffOK A F G ↔ LedgerSafe A F G := by
  constructor
  · intro h m s hs r hr i x _
    refine ⟨full s,?_⟩
    intro d
    have le := h r m s hr hs d
    have bd : bills A s d ≤ menuCap A d :=
      le_sup (f := fun y => bills A y d) (mem_univ _)
    change bills A r d ≤ bills A s d
    omega
  intro h r m s hr hs d
  have le : bills A r d ≤ bills A s d := (h m s hs r hr () () (full r)).2 d
  have bd : bills A s d ≤ menuCap A d :=
    le_sup (f := fun y => bills A y d) (mem_univ _)
  omega

theorem targets_up (A : Kernel Unit (Unit × R) D) (full : ∀ r, 0 < oldMass A r)
    (F : Channel R M) (S : Finset M) : Up A (targets (routes A F) S) := by
  intro r hr s higher
  obtain ⟨m,hm,el⟩ := (targets_mem _ _ _).mp hr
  have valid : Eligible A F m r := (mem_filter.mp el).2
  refine (targets_mem _ _ _).mpr ⟨m,hm,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro t ht i x hp
  exact ⟨full s,fun d => ((valid t ht i x hp).2 d).trans (higher d)⟩

theorem menu_lower (A : Kernel Unit (Unit × R) D) (F : Channel R M)
    (G : Channel M R) (safe : LedgerSafe A F G) (S : Finset M) :
    (∑ m ∈ S, clump A F m) ≤ menuRisk A F G (targets (routes A F) S) := by
  apply route_bound (f := fun m s => clump A F m * G.p m s)
  · intro m s
    have nn : 0 ≤ clump A F m := grouped_nn _ _ _ _ _
    refine ⟨mul_nonneg nn (G.nn _ _),?_⟩
    intro pos
    exact mem_filter.mpr ⟨mem_univ _,safe m s ((nonneg_product nn (G.nn m s)).mp pos).2⟩
  intro m
  rw [← mul_sum,G.rows,mul_one]

def selfCode (R : Type) [Fintype R] := deterministic (id : R → R)

theorem self_mass (A : Kernel Unit (Unit × R) D) (s : R) :
    clump A (selfCode R) s = oldMass A s := by
  simp [clump,grouped,oldMass,selfCode,deterministic,mul_ite]

theorem self_targets (A : Kernel Unit (Unit × R) D) (full : ∀ r, 0 < oldMass A r)
    (U : Finset R) (up : Up A U) :
    targets (routes A (selfCode R)) U = U := by
  ext s
  rw [targets_mem]
  constructor
  · rintro ⟨r,hr,hs⟩
    have g : Eligible A (selfCode R) r s := (mem_filter.mp hs).2
    exact up r hr s (g r ((deterministic_pos _ _ _).mpr rfl) () () (full r)).2
  intro hs
  refine ⟨s,hs,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro t ht _ _ hp
  have e : t = s := (deterministic_pos _ _ _).mp ht
  subst t
  exact ⟨hp,fun _ => le_rfl⟩

theorem menu_full (A : Kernel Unit (Unit × R) D) (full : ∀ r, 0 < oldMass A r)
    (U : Finset R) (up : Up A U) (b : ℝ) :
    (∃ G, TariffOK A (selfCode R) G ∧ menuRisk A (selfCode R) G U ≤ b) ↔
      event (oldMass A) U ≤ b := by
  constructor
  · rintro ⟨G,h,g⟩
    have le := menu_lower A _ G ((tariff_safe A full _ _).mp h) U
    rw [self_targets A full U up] at le
    simp only [self_mass] at le
    exact le.trans g
  intro h
  refine ⟨selfCode R,?_,?_⟩
  · rw [tariff_safe A full]
    intro m s hs r hr _ _ hp
    have e : r = s :=
      ((deterministic_pos id _ _).mp hr).trans ((deterministic_pos id _ _).mp hs)
    subst s
    exact ⟨hp,fun _ => le_rfl⟩
  · unfold menuRisk
    simp only [self_mass]
    simpa [event,selfCode,deterministic,mul_ite] using h

def AllMenus (A : Kernel Unit (Unit × R) D) (F : Channel R M) (e : ℝ) :=
  ∀ U, Up A U → ∃ G, TariffOK A F G ∧ menuRisk A F G U ≤ event (oldMass A) U + e

/-- An ordinary menu of publicly priced actions is complete in this single-source model.
For each menu separately the selector is allowed to know the set of failing actions. -/
theorem menus_complete (A : Kernel Unit (Unit × R) D) (ok : A.ok ())
    (full : ∀ r, 0 < oldMass A r) (F : Channel R M) (e : ℝ) :
    AllMenus A F e ↔ SinglePrice A F e := by
  constructor
  · intro h
    rw [cut_shortage A ok]
    constructor
    · obtain ⟨G,hg,_⟩ := h ∅ (by simp [Up])
      intro m
      obtain ⟨s,ps⟩ := channel_some G m
      exact ⟨s,((tariff_safe A full F G).mp hg) m s ps⟩
    intro S
    obtain ⟨G,hg,loss⟩ := h _ (targets_up A full F S)
    have le := (menu_lower A F G ((tariff_safe A full F G).mp hg) S).trans loss
    exact sub_le_iff_le_add'.mpr le
  intro g U _
  obtain ⟨G,hs,hv⟩ := (price_iff A (fun _ => ok) F e).mp g
  have le := hv ()
  rw [direct_price] at le
  exact ⟨G,(tariff_safe A full F G).mpr hs,sub_le_iff_le_add'.mp
    ((event_le_variation _ _ U).trans le)⟩

end Seam

#print axioms Seam.tariff_safe
#print axioms Seam.targets_up
#print axioms Seam.menu_lower
#print axioms Seam.self_mass
#print axioms Seam.self_targets
#print axioms Seam.menu_full
#print axioms Seam.menus_complete

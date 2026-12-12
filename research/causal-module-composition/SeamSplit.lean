import SeamFork

open Finset
open scoped Classical
noncomputable section
namespace Seam

def oneSide : Site → Four
  | none => (false,false)
  | some (a,j) => (a,decide (j ≠ 0))

def forkWriter (splitBottom : Bool) : Channel Site Four where
  p r m := if splitBottom = true ∧ r = none then (if m.2 then 0 else 1/2)
      else (deterministic oneSide).p r m
  nn r m := by
    split
    · split <;> norm_num
    exact Channel.nn _ _ _
  rows r := by
    by_cases h : splitBottom = true ∧ r = none
    · norm_num [h,Fintype.sum_prod_type,Fintype.sum_bool]
    simp [h,Channel.rows]

def forkReader : Channel Four Site where
  p m s := if m.2 then (if post m.1 2 = s then 1 else 0)
    else (if post m.1 0 = s then 3/4 else 0) + (if post m.1 1 = s then 1/4 else 0)
  nn m s := by split_ifs <;> norm_num
  rows m := by
    rcases m with ⟨a,b⟩
    cases b <;> norm_num [sum_add_distrib]

theorem fixed_writer : forkWriter false = deterministic oneSide := by
  unfold forkWriter
  rfl

theorem fork_outputs (m : Four) (s : Site) (pos : 0 < forkReader.p m s) :
    (m.2 = true ∧ post m.1 2 = s) ∨
    (m.2 = false ∧ (post m.1 0 = s ∨ post m.1 1 = s)) := by
  rcases m with ⟨a,b⟩
  cases b
  · simp only [forkReader] at pos
    by_cases g : post a 0 = s
    · exact Or.inr ⟨rfl,Or.inl g⟩
    by_cases h : post a 1 = s
    · exact Or.inr ⟨rfl,Or.inr h⟩
    simp [g,h] at pos
  · by_cases h : post a 2 = s
    · exact Or.inl ⟨rfl,h⟩
    simp [forkReader,h] at pos

theorem split_safe (coin : Bool) : LedgerSafe forkPlant (forkWriter coin) forkReader := by
  intro m s hs r hr _ _ _
  refine ⟨fork_live s,?_⟩
  intro d
  change forkCost r d ≤ forkCost s d
  rcases r with _|⟨a,j⟩
  · exact Nat.zero_le _
  have w : oneSide (some (a,j)) = m := by
    apply (deterministic_pos _ _ _).mp
    simpa only [forkWriter,Option.some_ne_none,and_false,ite_false] using hr
  subst m
  rcases fork_outputs _ s hs with ⟨_,rfl⟩|⟨lo,eq⟩
  · by_cases h : a = d <;> simp [post,forkCost,oneSide,h]
    omega
  have z : j = 0 := by simpa [oneSide] using lo
  subst j
  rcases eq with rfl|rfl <;> by_cases h : a = d <;> simp [post,forkCost,oneSide,h]

theorem fork_load (coin a b : Bool) :
    clump forkPlant (forkWriter coin) (a,b) =
      if b then 1/6 else if coin then 1/3 else if a then 1/4 else 5/12 := by
  cases coin <;> cases a <;> cases b <;>
    norm_num [clump,grouped,forkPlant,forkWriter,forkMass,Fintype.sum_option,
      Fintype.sum_prod_type,Fintype.sum_bool,three_terms,deterministic,oneSide]

theorem fork_value (coin : Bool) :
    variation (redraw forkPlant (forkWriter coin) forkReader ()) (forkPlant.p ()) =
      if coin then 1/6 else 1/4 := by
  rw [direct_price]
  simp only [variation,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,three_terms,
    fork_load]
  cases coin <;> norm_num [forkReader,post,oldMass,forkPlant,forkMass,max_def]

theorem split_achieves (coin : Bool) (e : ℝ) (upper : (if coin then 1/6 else 1/4) ≤ e) :
    SinglePrice forkPlant (forkWriter coin) e := by
  apply (price_iff forkPlant (fun _ => trivial) _ _).mpr
  exact ⟨forkReader,split_safe coin,fun _ => (fork_value coin).le.trans upper⟩

theorem split_price (e : ℝ) :
    (∃ F : Channel Site Four, SinglePrice forkPlant F e) ↔ 1/6 ≤ e := by
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨_,hs,hv⟩ := (price_iff forkPlant (fun _ => trivial) _ _).mp h
    exact fork_random_lower hs hv
  exact fun le => ⟨_,split_achieves true e le⟩

theorem unsplit_price (e : ℝ) :
    (∃ f : Site → Four, SinglePrice forkPlant (deterministic f) e) ↔ 1/4 ≤ e := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨_,hs,hv⟩ := (price_iff forkPlant (fun _ => trivial) _ _).mp h
    exact fork_deterministic_lower f hs hv
  intro le
  refine ⟨oneSide,?_⟩
  rw [← fixed_writer]
  exact split_achieves false e le

/-- Two independently bounded bills. Private randomness improves the optimum even
when every continuation is just a public tariff menu with binary loss. -/
theorem menu_split (e : ℝ) :
    ((∃ F : Channel Site Four, AllMenus forkPlant F e) ↔ 1/6 ≤ e) ∧
    ((∃ f : Site → Four, AllMenus forkPlant (deterministic f) e) ↔ 1/4 ≤ e) := by
  simp only [menus_complete forkPlant trivial fork_live]
  exact ⟨split_price e,unsplit_price e⟩

end Seam

#print axioms Seam.fixed_writer
#print axioms Seam.fork_outputs
#print axioms Seam.split_safe
#print axioms Seam.fork_load
#print axioms Seam.fork_value
#print axioms Seam.split_achieves
#print axioms Seam.split_price
#print axioms Seam.unsplit_price
#print axioms Seam.menu_split

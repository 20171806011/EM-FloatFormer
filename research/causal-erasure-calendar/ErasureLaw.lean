import LiftPolicy
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical
variable {D : Type} {k f R L : ℕ} {M : Sensorium D k}
variable {p : Control D k f}

theorem short_clean (ok : Works M R L p) (small : M.length≤2) :
    Works M R 0 p := by
  obtain ⟨leg,q,e,_⟩ := ok
  refine ⟨leg,q,e,?_⟩
  intro x t le
  have a := timed_travel e x (Nat.zero_le t) le
  simp only [e.init,dist,empty_sdiff,sdiff_empty,card_empty,flatSupply,
    one_mul,zero_add,Nat.add_zero] at a
  have b := remaining e x le
  simp only [flatSupply,one_mul,horizon,cutTime] at b
  have g := accounting (q x t) (ideal ((receive M p).goal x))
  rw [size,wire_count] at g
  omega

theorem relaxed (ok : Works M R 0 p) (L : ℕ) : Works M R L p := by
  obtain ⟨leg,q,e,safe⟩ := ok
  exact ⟨leg,q,e,fun x t le => (safe x t le).trans (Nat.zero_le _)⟩

theorem fixed_to_switch (ok : Fixed M f R L) : Switch M f R L := by
  obtain ⟨p,c,g⟩ := ok
  let y := silent (k:=k) (fun _ => false) (clear D f)
  refine ⟨path p y,actual g.1 le_rfl _,p,?_,g⟩
  intro x j _ d a
  exact (congrArg Option.join (c y x (k+j))).trans a

theorem switch_to_active (ok : Switch M f R L) : Active M f R L := by
  obtain ⟨_,_,p,_,g⟩ := ok
  exact ⟨p,g⟩

theorem active_clean (ok : pointwise M f) (room : k+f+2≤R) (L : ℕ) :
    Active M f R L := by
  choose u legal hit using ok
  choose v sub cover price using fun i => prune (hit i)
  have allow : ∀ i, admissible M (v i) := fun i => thin_allowed (sub i) (legal i)
  refine ⟨strategy M f v false,relaxed (clean_plan allow cover ?_) L⟩
  intro i
  rw [price]
  omega

theorem switch_clean (ok : installed M f) (room : k+f+2≤R) (L : ℕ) :
    Switch M f R L := by
  obtain ⟨u,legal,hit⟩ := ok
  choose v sub cover price using fun i => prune (hit i)
  have allow : ∀ i, admissible M (v i) := fun i => thin_allowed (sub i) legal
  refine ⟨u,legal,strategy M f v false,?_,relaxed (clean_plan allow cover ?_) L⟩
  · intro x j m d a
    rw [strategy_tape _ m] at a
    exact sub x.1.1 j m d a
  intro i
  rw [price]
  omega

theorem fixed_clean (ok : common M f R) (L : ℕ) : Fixed M f R L := by
  obtain ⟨v,a,h,c⟩ := ok
  exact ⟨strategy M f (fun _ => v) false,strategy_fixed _ _ _ _,
    relaxed (clean_plan (v:=fun _ => v) (fun _ => a) h (fun _ => c)) L⟩

def canRepair (M : Sensorium D k) (R L : ℕ) := k+2≤R ∧ 3≤M.length ∧ 1≤L

theorem clean_or_repair (ok : Works M R L p) : Works M R 0 p ∨ canRepair M R L := by
  by_cases h : M.length≤2
  · exact Or.inl (short_clean ok h)
  by_cases e : L=0
  · subst L;exact Or.inl ok
  exact Or.inr ⟨read_floor ok le_rfl,by omega,by omega⟩

theorem repaired (ok : canRepair M R L) (f : ℕ) : Fixed M f R L :=
  ⟨_,strategy_fixed M f (fun _ => none) true,repair_plan M f ok.1 ok.2.2 ok.2.1⟩

theorem active_law (M : Sensorium D k) (f R L : ℕ) :
    Active M f R L ↔ (k+f+2≤R ∧ pointwise M f) ∨ canRepair M R L := by
  constructor
  · rintro ⟨p,g⟩
    rcases clean_or_repair g with ok|ok
    · exact Or.inl ⟨force_reads ok,force_pointwise ⟨p,ok⟩⟩
    exact Or.inr ok
  rintro (⟨room,hit⟩|ok)
  · exact active_clean hit room L
  exact switch_to_active (fixed_to_switch (repaired ok f))

theorem switch_law (M : Sensorium D k) (f R L : ℕ) :
    Switch M f R L ↔ (k+f+2≤R ∧ installed M f) ∨ canRepair M R L := by
  constructor
  · rintro ⟨v,a,p,c,g⟩
    rcases clean_or_repair g with ok|ok
    · exact Or.inl ⟨force_reads ok,force_installed ⟨v,a,p,c,ok⟩⟩
    exact Or.inr ok
  rintro (⟨room,hit⟩|ok)
  · exact switch_clean hit room L
  exact fixed_to_switch (repaired ok f)

theorem fixed_law (M : Sensorium D k) (f R L : ℕ) :
    Fixed M f R L ↔ common M f R ∨ canRepair M R L := by
  constructor
  · rintro ⟨p,c,g⟩
    rcases clean_or_repair g with ok|ok
    · exact Or.inl (force_common ⟨p,c,ok⟩)
    exact Or.inr ok
  rintro (hit|ok)
  · exact fixed_clean hit L
  exact repaired ok f

theorem delay_law (M : Sensorium D k) (f R : ℕ) :
    (∃ p : Control D k f, FixedChoice p ∧ AtTime M (H M+1) R 0 p) ↔ k+2≤R := by
  constructor
  · rintro ⟨p,_,g⟩
    exact read_floor g (Nat.le_succ _)
  intro room
  exact ⟨_,strategy_fixed M f (fun _ => none) true,delayed_plan M f room⟩

theorem zero_laws (M : Sensorium D k) (f R : ℕ) :
    (Active M f R 0 ↔ k+f+2≤R ∧ pointwise M f) ∧
    (Switch M f R 0 ↔ k+f+2≤R ∧ installed M f) ∧
    (Fixed M f R 0 ↔ common M f R) := by
  simp [active_law,switch_law,fixed_law,canRepair]

#print axioms short_clean
#print axioms relaxed
#print axioms fixed_to_switch
#print axioms switch_to_active
#print axioms active_clean
#print axioms switch_clean
#print axioms fixed_clean
#print axioms clean_or_repair
#print axioms repaired
#print axioms active_law
#print axioms switch_law
#print axioms fixed_law
#print axioms delay_law
#print axioms zero_laws
end Reveal.Acquire.Outage

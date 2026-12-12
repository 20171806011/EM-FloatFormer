import WriteRepair
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {k R L : ℕ} {M : Calendar k}

theorem route_one (full : available M) (i : Addr k) :
    ∃ v, selectable M v ∧ sees M v i ∧ gates M v=1 := by
  obtain ⟨j,m,G,h,g⟩ := full i
  let v : Route k := fun r => if r=j then some G else none
  refine ⟨v,?_,⟨j,m,G,by simp [v],g⟩,?_⟩
  · intro r _ H p
    by_cases e : r=j
    · subst r
      have eq : G=H := by simpa [v] using p
      rwa [←eq]
    simp [v,e] at p
  calc
    _ = ∑ r∈range M.length, (if r=j then 1 else 0) :=
      sum_congr rfl fun r _ => by by_cases e : r=j <;> simp [v,e,charge]
    _ = 1 := by simp [m]

theorem active_clean (room : k+2≤R) (full : available M) (L : ℕ) : Active M R L := by
  choose u ok hit price using route_one full
  refine ⟨plan M u false,loosen (clean_deploy ok hit ?_) L⟩
  intro i
  rw [price]
  exact room

theorem fixed_clean (cover : Cover M R) (L : ℕ) : FixedRead M R L := by
  obtain ⟨v,ok,hit,price⟩ := cover
  exact ⟨plan M (fun _ => v) false,constant_plan _ _ _,
    loosen (clean_deploy (u:=fun _ => v) (fun _ => ok) hit (fun _ => price)) L⟩

theorem also_active (fixed : FixedRead M R L) : Active M R L := by
  obtain ⟨p,_,g⟩ := fixed
  exact ⟨p,g⟩

theorem repair_or_clean {p : Choice (World k) (Gate k)} (ok : Deploy M R L p) :
    (3≤M.length ∧ 1≤L) ∨ Deploy M R 0 p := by
  by_cases z : L=0
  · subst L;exact Or.inr ok
  by_cases long : 3≤M.length
  · exact Or.inl ⟨long,by omega⟩
  exact Or.inr (short_forces_clean ok (by omega))

theorem adaptive_calendar (M : Calendar k) (R L : ℕ) :
    Active M R L ↔ k+2≤R ∧ (available M ∨ (3≤M.length ∧ 1≤L)) := by
  constructor
  · rintro ⟨p,g⟩
    refine ⟨total_floor g,?_⟩
    rcases repair_or_clean g with long|clean
    · exact Or.inr long
    exact Or.inl (early_available ⟨p,clean⟩)
  rintro ⟨room,full|⟨long,pos⟩⟩
  · exact active_clean room full L
  exact also_active (repair_achieved long pos room)

theorem fixed_calendar (M : Calendar k) (R L : ℕ) :
    FixedRead M R L ↔ Cover M R ∨ (k+2≤R ∧ 3≤M.length ∧ 1≤L) := by
  constructor
  · rintro ⟨p,fixed,g⟩
    rcases repair_or_clean g with long|clean
    · exact Or.inr ⟨total_floor g,long⟩
    exact Or.inl (common_cover ⟨p,fixed,clean⟩)
  rintro (cover|⟨room,long,pos⟩)
  · exact fixed_clean cover L
  exact repair_achieved long pos room

theorem adaptive_protected (M : Calendar k) (R : ℕ) :
    Active M R 0 ↔ k+2≤R ∧ available M := by
  simp [adaptive_calendar]

theorem fixed_protected (M : Calendar k) (R : ℕ) :
    FixedRead M R 0 ↔ Cover M R := by
  simp [fixed_calendar]

theorem late_threshold (long : 3≤M.length) (pos : 1≤L) :
    FixedRead M R L ↔ k+2≤R := by
  constructor
  · rintro ⟨p,_,g⟩
    exact total_floor g
  exact repair_achieved long pos

#print axioms route_one
#print axioms active_clean
#print axioms fixed_clean
#print axioms also_active
#print axioms repair_or_clean
#print axioms adaptive_calendar
#print axioms fixed_calendar
#print axioms adaptive_protected
#print axioms fixed_protected
#print axioms late_threshold
end Reveal.Acquire

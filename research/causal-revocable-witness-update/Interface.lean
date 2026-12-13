import Audit
namespace Revise
open Finset

variable {A J Z U : Type} {dist : U → U → ℕ} {h : ℕ}

/-- A hard update must pick one destination for an entire old-state fiber. -/
def fiberGate (d : U → U → ℕ) (h : ℕ) (F : A → U) (D : U → Z)
    (P : A → J → Z → Prop) :=
  ∀ u j, ∃ t, d u t≤h ∧ ∀ a, F a=u → P a j (D t)

theorem fiber_iff (selfDist : ∀ u, dist u u=0)
    (F : A → U) (D : U → Z) (P : A → J → Z → Prop) :
    (∃ step : U → J → U, ∀ a j, dist (F a) (step (F a) j)≤h ∧
         P a j (D (step (F a) j))) ↔ fiberGate dist h F D P := by
  constructor
  · rintro ⟨T,ok⟩ u j
    by_cases m : ∃ a, F a=u
    · obtain ⟨a,rfl⟩ := m
      refine ⟨T (F a) j,(ok a j).1,?_⟩
      intro x same
      rw [←same]
      exact (ok x j).2
    · exact ⟨u,by simp [selfDist],fun a k => (m ⟨a,k⟩).elim⟩
  · intro ok
    choose T pay respect using ok
    exact ⟨T, fun a j => ⟨pay _ _,respect _ _ _ rfl⟩⟩

def centers (dist : U → U → ℕ) (h : ℕ) (D : U → Report) (F : Five → U) :=
  Function.Injective F ∧ ∀ x j, ∃ t, dist (F x) t≤h ∧ D t=target x j

theorem lift_centers (selfDist : ∀ u, dist u u=0) {F : Five → U} {D : U → Report}
    (ok : centers dist h D F) :
    ∃ T, revised dist h (fun A => F (recover A)) T D := by
  let pred (x : Five) (j : Group) (z : Report) := valid (record x) j z
  have gate : fiberGate dist h F D pred := by
    intro u j
    by_cases a : ∃ x, F x=u
    · obtain ⟨x,rfl⟩ := a
      obtain ⟨t,p,k⟩ := ok.2 x j
      refine ⟨t,p,?_⟩
      intro y eq
      rw [ok.1 eq]
      exact (accepts ..).mpr k
    · exact ⟨u,by simp [selfDist],fun x m => (a ⟨x,m⟩).elim⟩
  obtain ⟨T,g⟩ := (fiber_iff selfDist F D pred).mpr gate
  refine ⟨T,fun x j => ?_⟩
  simp only [actual_archive]
  exact g x j

theorem center_iff (selfDist : ∀ u, dist u u=0) (D : U → Report) :
    (∃ E T, revised dist h E T D) ↔ ∃ F, centers dist h D F := by
  constructor
  · rintro ⟨E,T,ok⟩
    exact ⟨fun x => E (record x),separates (visible_of_revised ok),
      fun x j => ⟨_,(ok x j).1,(accepts ..).mp (ok x j).2⟩⟩
  · rintro ⟨F,w⟩
    exact ⟨_,lift_centers selfDist w⟩

theorem common_iff (selfDist : ∀ u, dist u u=0) (D : U → Report) :
    (∃ E T, before E D ∧ revised dist h E T D) ↔
      ∃ F, centers dist h D F ∧ ∀ x, initial (record x) (D (F x)) := by
  constructor
  · rintro ⟨E,T,old,ok⟩
    exact ⟨fun x => E (record x),⟨separates (visible_of_revised ok),
      fun x j => ⟨_,(ok x j).1,(accepts ..).mp (ok x j).2⟩⟩,old⟩
  · rintro ⟨F,w,old⟩
    obtain ⟨T,ok⟩ := lift_centers selfDist w
    exact ⟨_,T,fun x => by rw [actual_archive];exact old x,ok⟩

#print axioms fiber_iff
#print axioms lift_centers
#print axioms center_iff
#print axioms common_iff
end Revise

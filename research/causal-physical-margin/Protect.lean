import Interval
import Service
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {C : Book J} {P : Process C X O} {T : ℕ}

open scoped Classical
noncomputable def cell (P : Process C X O) (x : X) (t : ℕ) :=
  C.filter (fun w => ∃ y, same P t x y ∧ P.goal y=w)

noncomputable def ready (P : Process C X O) (x : X) (t : ℕ) :=
  univ.filter fun j => ∀ w∈cell P x t, w j=P.goal x j

omit [Fintype J] [DecidableEq J] in
theorem before {x y : X} {t s : ℕ} (h : same P t x y) (le : s≤t) :
    same P s x y := fun r b => h r (by omega)

omit [Fintype J] [DecidableEq J] in
theorem member (P : Process C X O) (x : X) (t : ℕ) :
    P.goal x∈cell P x t :=
  mem_filter.mpr ⟨P.inside x,x,fun _ _ => rfl,rfl⟩

theorem stable (P : Process C X O) (x : X) (t : ℕ) :
    ready P x t⊆ready P x (t+1) := by
  intro j h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro w g
  obtain ⟨inside,y,agree,rfl⟩ := mem_filter.mp g
  exact (mem_filter.mp h).2 _ (mem_filter.mpr
    ⟨inside,y,before agree (Nat.le_succ t),rfl⟩)

omit [Fintype J] [DecidableEq J] in
theorem same_cell {x y : X} {t : ℕ} (h : same P t x y) :
    cell P x t=cell P y t := by
  apply filter_congr
  intro w _
  constructor
  · rintro ⟨z,m,e⟩
    exact ⟨z,fun r a => (h r a).symm.trans (m r a),e⟩
  · rintro ⟨z,m,e⟩
    exact ⟨z,fun r a => (h r a).trans (m r a),e⟩

theorem same_ready {x y : X} {t : ℕ} (h : same P t x y) :
    ready P x t=ready P y t := by
  apply filter_congr
  intro j _
  rw [same_cell h]
  have xok := member P x t
  rw [same_cell h] at xok
  exact ⟨fun a w m => (a w m).trans (a _ (member P y t)).symm,
    fun a w m => (a w m).trans (a _ xok).symm⟩

theorem same_jobs {x y : X} {t : ℕ} (h : same P t x y) :
    serve (ready P x) t=serve (ready P y) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [serve,ih (before h (Nat.le_succ t)),same_ready h]

theorem enough (spans : Spanned C) {q : Policy X J} (ok : Terminal P T q)
    (x : X) (t : ℕ) (a : t≤T) : (univ \ ready P x t).card ≤ T-t := by
  obtain ⟨u,h,v,g,bounds⟩ := spans (cell P x t) (filter_subset _ _)
    ⟨_,member P x t⟩
  have sub : univ \ ready P x t ⊆ diff u v := by
    intro j m
    apply (in_diff _ _ _).mpr
    intro eq
    apply (mem_sdiff.mp m).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro w hit
    exact (bounds _ hit j eq).trans (bounds _ (member P x t) j eq).symm
  apply (card_le_card sub).trans
  obtain ⟨y,fy,rfl⟩ := (mem_filter.mp h).2
  obtain ⟨z,fz,rfl⟩ := (mem_filter.mp g).2
  have both : same P t y z := fun r m => (fy r m).symm.trans (fz r m)
  have lim := common_bound ok a both
  rw [doubled] at lim
  omega

noncomputable def shield (P : Process C X O) : Policy X J :=
  fun x t => write (P.goal x) (serve (ready P x) t)

theorem protect_all (spans : Spanned C) {q : Policy X J} (ok : Terminal P T q) :
    Feasible P T 0 := by
  refine ⟨shield P,?_,?_⟩
  · constructor
    · intro t x y h
      unfold shield
      rw [← same_jobs h]
      apply image_congr
      intro j m
      have active := safe_job (stable P x) _ m
      have l : P.goal y ∈ cell P x t := by rw [same_cell h];exact member _ _ _
      exact Prod.ext rfl ((mem_filter.mp active).2 _ l).symm
    · intro x
      simp [shield,serve,write]
    · exact fun x t _ => one_step _ _ _
    · intro x
      have all := service_end (write_floor ok x) (enough spans ok x)
      rw [shield,all]
      rfl
  · intro x t _
    have sub : shield P x t ⊆ ideal (P.goal x) := image_subset_image (subset_univ _)
    simp [sdiff_eq_empty_iff_subset.mpr sub]

theorem span_to_universal (spans : Spanned C) : Universal C := by
  rintro X O P T ⟨q,ok⟩
  exact protect_all spans ok

theorem universal_to_one (ok : Universal C) : OneEnough C := by
  rintro X O P T ⟨q,a,_⟩
  exact ok X O P T ⟨q,a⟩

#print axioms before
#print axioms member
#print axioms stable
#print axioms same_cell
#print axioms same_ready
#print axioms same_jobs
#print axioms enough
#print axioms protect_all
#print axioms span_to_universal
#print axioms universal_to_one
end Reveal

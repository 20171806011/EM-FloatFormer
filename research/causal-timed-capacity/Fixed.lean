import Batch
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {C : Book J} {P : Process C X O} {T t b : ℕ}

noncomputable def queue (P : Process C X O) (b : ℕ) (x : X) (i : ℕ) :=
  ready P x (tick b i)

theorem grows (pos : 0<b) (P : Process C X O) (x : X) (i : ℕ) :
    queue P b x i⊆queue P b x (i+1) := by
  have later (k : ℕ) (g : tick b i≤k) : ready P x (tick b i)⊆ready P x k := by
    induction k,g using Nat.le_induction with
    | base => exact Subset.refl _
    | succ n _ ih => exact Subset.trans ih (stable P x n)
  exact later _ (tick_mono pos (Nat.le_succ i))

theorem same_service (pos : 0<b) {x y : X} (s : same P t x y)
    (i : ℕ) (h : i≤b*t) : serve (queue P b x) i=serve (queue P b y) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have eq : queue P b x (i+1)=queue P b y (i+1) :=
      same_ready (before s ((tick_iff pos _ _).mpr h))
    simp only [serve,ih (by omega),eq]

theorem catches_up (pos : 0<b) (a : Adequate P b T) (x : X) :
    serve (queue P b x) (b*T)=univ := by
  apply service_end a.1
  intro i le
  have time := (tick_iff pos i T).mpr le
  have g := a.2 x _ time
  rw [Nat.mul_sub,directions] at g
  have bound := (tick_iff pos i (tick b i)).mp (le_refl _)
  exact g.trans (Nat.sub_le_sub_left bound _)

theorem achieves (pos : 0<b) (a : Adequate P b T) : Secure P b T := by
  let u := fun x i => write (P.goal x) (serve (queue P b x) i)
  let q := fun x t => u x (b*t)
  refine ⟨q,?_,?_⟩
  · constructor
    · intro t x y h
      unfold q u
      rw [←same_service pos h _ (le_refl _)]
      apply image_congr
      intro i m
      have active := safe_job (grows pos P x) _ m
      rw [queue,tick_batch pos] at active
      have k : P.goal y∈cell P x t := by rw [same_cell h];exact member _ _ _
      exact Prod.ext rfl ((mem_filter.mp active).2 _ k).symm
    · intro x
      simp [q,u,serve,write]
    · intro x t _
      exact wide_step (u:=u x) (fun i _ => one_step _ _ _) (le_refl _)
    · intro x
      unfold q u
      rw [catches_up pos a]
      rfl
  · exact fun _ _ _ => image_subset_image (subset_univ _)

theorem fixed_tree (live : C.Nonempty) (pos : 0<b) :
    Secure P b T ↔ Adequate P b T := ⟨needed live,achieves pos⟩

/-- Zero budget is a separate degenerate contract. -/
theorem no_writes (C : Book J) (O : Type) : FreeB C 0 O := by
  rintro X P T ⟨q,h⟩
  refine ⟨q,h,?_⟩
  intro x t le
  have g := travel h x le
  rw [Nat.zero_mul,dist] at g
  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

#print axioms grows
#print axioms same_service
#print axioms catches_up
#print axioms achieves
#print axioms fixed_tree
#print axioms no_writes
end Reveal

import PowerOrder
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {P : Process S X O} {U : Supply} {T t : ℕ}
open scoped Classical

def OnSchedule (P : Process S X O) (U : Supply) (T : ℕ) :=
  Fintype.card J≤U T ∧ ∀ x i, i≤T → width (cell P x i)+U i≤U T

theorem schedule_floor (live : S.Nonempty) (ok : Limited P U T 0) :
    OnSchedule P U T := by
  obtain ⟨q,h,safe⟩ := ok
  obtain ⟨w,m⟩ := live
  obtain ⟨y,_⟩ := P.full w m
  constructor
  · have g := remaining h y (Nat.zero_le T)
    simpa [h.init,dist,size,U.zero] using g
  intro x i le
  have inc : q x i⊆flats (cell P x i) := by
    intro p g
    apply (in_flats _ _).mpr
    intro v n
    obtain ⟨z,e,rfl⟩ := (mem_filter.mp n).2
    have sub : q z i⊆ideal (P.goal z) :=
      sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero (safe z i le)))
    rw [h.causal _ _ _ e] at g
    exact sub g
  have small := card_le_card inc
  have rem := remaining h x le
  have cost := accounting (q x i) (ideal (P.goal x))
  rw [size] at cost
  have flat := balance (show (cell P x i).Nonempty from ⟨_,member _ _ _⟩)
  omega

noncomputable def takeBatch (A B : Board J) (d : ℕ) :=
  A ∪ (exists_subset_card_eq (min_le_right d (B \ A).card)).choose

omit [Fintype J] in
theorem batch_law {A B : Board J} (sub : A⊆B) (d : ℕ) :
    takeBatch A B d⊆B ∧ dist A (takeBatch A B d)≤d ∧
    (takeBatch A B d).card=min B.card (A.card+d) := by
  let p := exists_subset_card_eq (min_le_right d (B \ A).card)
  have fresh := p.choose_spec.1
  have cnt := p.choose_spec.2
  have dis : Disjoint A p.choose :=
    disjoint_left.mpr (fun _ m n => (mem_sdiff.mp (fresh n)).2 m)
  have n : (takeBatch A B d).card=min B.card (A.card+d) := by
    change (A∪p.choose).card=_
    have eq := card_sdiff_add_card_eq_card sub
    rw [card_union_of_disjoint dis,cnt]
    omega
  have top : A⊆takeBatch A B d := subset_union_left
  have step := accounting A (takeBatch A B d)
  rw [sdiff_eq_empty_iff_subset.mpr top,card_empty,n] at step
  exact ⟨union_subset sub (fun _ h => (mem_sdiff.mp (fresh h)).1),by omega,n⟩

noncomputable def fill (P : Process S X O) (U : Supply) : Policy X J :=
  fun x => Nat.rec ∅ (fun t Q => takeBatch Q (flats (cell P x (t+1))) (slots U t))

theorem fill_inside (P : Process S X O) (U : Supply) (x : X) (t : ℕ) :
    fill P U x t⊆flats (cell P x t) := by
  induction t with
  | zero => exact empty_subset _
  | succ t ih =>
    have h : cell P x (t+1)⊆cell P x t := by
      intro w m
      obtain ⟨k,y,e,rfl⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨k,y,before e (Nat.le_succ _),rfl⟩
    exact (batch_law (Subset.trans ih (smaller h)) (slots U t)).1

theorem fill_step (P : Process S X O) (U : Supply) (x : X) (t : ℕ) :
    dist (fill P U x t) (fill P U x (t+1))≤slots U t ∧
      (fill P U x (t+1)).card=min (flats (cell P x (t+1))).card
        ((fill P U x t).card+slots U t) := by
  have h : cell P x (t+1)⊆cell P x t := by
    intro w m
    obtain ⟨k,y,e,rfl⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨k,y,before e (Nat.le_succ _),rfl⟩
  exact (batch_law (Subset.trans (fill_inside P U x t) (smaller h)) (slots U t)).2

theorem schedule_achieved (ok : OnSchedule P U T) : Limited P U T 0 := by
  have sub (x : X) (t : ℕ) : fill P U x t⊆ideal (P.goal x) :=
    Subset.trans (fill_inside P U x t) (sub_flat (member P x t))
  have paid (x : X) (t : ℕ) (le : t≤T) :
      Fintype.card J+U t≤U T+(fill P U x t).card := by
    induction t with
    | zero =>
      have a := ok.1
      rw [U.zero]
      omega
    | succ i ih =>
      have prev := ih (by omega)
      have inc := add_slots U i
      have cap := ok.2 x _ le
      have eq := balance (show (cell P x (i+1)).Nonempty from ⟨_,member _ _ _⟩)
      rw [(fill_step P U x i).2]
      omega
  refine ⟨fill P U,?_,fun x i _ => by simp [sdiff_eq_empty_iff_subset.mpr (sub x i)]⟩
  constructor
  · intro t x y e
    induction t with
    | zero => rfl
    | succ i ih =>
      change takeBatch (fill P U x i) (flats (cell P x (i+1))) _=
        takeBatch (fill P U y i) (flats (cell P y (i+1))) _
      rw [same_cell e,ih (before e (Nat.le_succ _))]
  · exact fun _ => rfl
  · exact fun x i _ => (fill_step _ _ _ _).1
  intro x
  apply eq_of_subset_of_card_le (sub _ _)
  have n := paid x T (le_refl _)
  rw [size];omega

theorem exact_protection (live : S.Nonempty) : Limited P U T 0 ↔ OnSchedule P U T :=
  ⟨schedule_floor live,schedule_achieved⟩

#print axioms schedule_floor
#print axioms batch_law
#print axioms fill_inside
#print axioms fill_step
#print axioms schedule_achieved
#print axioms exact_protection
end Reveal

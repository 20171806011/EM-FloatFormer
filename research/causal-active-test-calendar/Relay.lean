import Capacity
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {P : Process S X O} {U V : Supply} {T t L : ℕ} {q : Policy X J}

noncomputable def trackBoard (V : Supply) (p : Policy X J) : Policy X J :=
  fun x => Nat.rec ∅ (fun i Z => advance (slots V i) Z (p x (i+1)))

noncomputable def behind (V : Supply) (p : Policy X J) (x : X) (i : ℕ) :=
  dist (trackBoard V p x i) (p x i)

omit [Fintype J] in
theorem track_causal (V : Supply)
    (causal : ∀ t i j, same P t i j → q i t=q j t) {x y : X} (s : same P t x y) :
    trackBoard V q x t=trackBoard V q y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance _ (trackBoard V q x t) (q x (t+1))=advance _ (trackBoard V q y t) (q y (t+1))
    rw [ih (before s (Nat.le_succ _)),causal _ _ _ s]

omit [Fintype J] in
theorem track_speed (V : Supply) (q : Policy X J) (x : X) (i : ℕ) :
    dist (trackBoard V q x i) (trackBoard V q x (i+1))≤slots V i :=
  (advance_bounds _ _ (q x (i+1))).1

omit [Fintype J] in
theorem track_progress (V : Supply) (q : Policy X J) (x : X) (i : ℕ) :
    behind V q x (i+1)=0 ∨
      behind V q x (i+1)+slots V i≤behind V q x i+dist (q x i) (q x (i+1)) := by
  have step := (advance_bounds (slots V i) (trackBoard V q x i) (q x (i+1))).2
  have via := triangle (trackBoard V q x i) (q x i) (q x (i+1))
  change behind V q x (i+1)≤dist (trackBoard V q x i) (q x (i+1))-slots V i at step
  change dist _ _≤behind V q x i+_ at via
  omega

omit [Fintype J] in
theorem guard_move (d : ℕ) (A B F : Board J) :
    (advance d A B \ F).card≤max (A \ F).card (B \ F).card := by
  have g : Walk A B (dist A B) (route A B (dist A B)) := follows (le_refl _)
  exact g.guard F _ (min_le_right _ _)

omit [Fintype J] in
theorem track_protected (V : Supply) (q : Policy X J) (x : X)
    (F : Board J) (guarded : ∀ t, t≤T → (q x t \ F).card≤L)
    (le : t≤T) : (trackBoard V q x t \ F).card≤L := by
  induction t with
  | zero =>
    change ((∅ : Board J) \ F).card≤L
    simp
  | succ i ih =>
    exact (guard_move (slots V i) (trackBoard V q x i) (q x (i+1)) F).trans
      (max_le (ih (by omega)) (guarded (i+1) le))

theorem service_debt (V : Supply) (ok : EndOn P U T q) (x : X) (le : t≤T) :
    ∃ s≤t, behind V q x t+V t+U s≤U t+V s := by
  induction t with
  | zero =>
    have h : behind V q x 0=0 := by rw [behind,ok.init];rfl
    exact ⟨0,by omega,by omega⟩
  | succ i ih =>
    rcases track_progress V q x i with hit|late
    · exact ⟨i+1,by omega,by omega⟩
    obtain ⟨s,small,bill⟩ := ih (by omega)
    have a := add_slots U i
    have c := add_slots V i
    have g := ok.speed x i le
    exact ⟨s,by omega,by omega⟩

theorem tracking_transfer (cover : Covers U V T) (ok : EndOn P U T q) :
    EndOn P V T (trackBoard V q) := by
  refine ⟨fun _ _ _ s => track_causal V ok.causal s,fun _ => rfl,
    fun x i _ => track_speed V q x i,?_⟩
  intro x
  obtain ⟨s,le,debt⟩ := service_debt V ok x (le_refl _)
  have limit := cover _ le
  rw [←ok.done x,←zero_dist_iff]
  exact show behind V q x T=0 by omega

theorem transfer_hard (cover : Covers U V T) (ok : Hard P U T) : Hard P V T := by
  obtain ⟨_,h⟩ := ok
  exact ⟨_,tracking_transfer cover h⟩

theorem transfer_limited (cover : Covers U V T) (ok : Limited P U T L) : Limited P V T L := by
  obtain ⟨r,h,g⟩ := ok
  exact ⟨_,tracking_transfer cover h,fun x _ s => track_protected V r x _ (g x) s⟩

#print axioms track_causal
#print axioms track_speed
#print axioms track_progress
#print axioms guard_move
#print axioms track_protected
#print axioms service_debt
#print axioms tracking_transfer
#print axioms transfer_hard
#print axioms transfer_limited
end Reveal

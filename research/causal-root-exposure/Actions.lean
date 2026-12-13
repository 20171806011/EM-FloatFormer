import Policy
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]


theorem mandated (t : Tree H A O W) (h : H) (π : Policy A O W)
    (b : wins h t (top 1) π) :
    (π []).say=(desk t).p h ∧ (desk t).valid h (π []).send := by
  obtain ⟨v,u⟩ := b
  have e := gain_nonneg h t (top 1)
  unfold opt at u
  cases t with
  | endAt r =>
    rw [desk,loss,gain,sub_zero] at u
    exact ⟨(strict_score _ _ _).mp u,v⟩
  | ask r l n =>
    have a := halt r l n h π ⟨v,u⟩
    rw [allowed,a] at v
    rw [loss,a] at u
    change brier _ _ = _ at u
    rw [desk] at u
    refine ⟨(strict_score _ _ _).mp (le_antisymm (u.le.trans (sub_le_self _ e)) ?_),v⟩
    rw [floor_score]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem common_report (t : Tree H A O W) {S : Set H} (win : localWin S t) :
    ∃ d w, ∀ h ∈ S, d=(desk t).p h ∧ (desk t).valid h w := by
  obtain ⟨π,q⟩ := win (top 1)
  exact ⟨_,_,fun h p => mandated t h π (q h p)⟩

theorem leaf_policy (r : Desk H W) {S : Set H} (d : ℝ) (w : W)
    (dc : ∀ h ∈ S, d=r.p h) (wc : ∀ h ∈ S, r.valid h w) :
    localWin S (.endAt r : Tree H A O W) := by
  intro _
  refine ⟨fun _ => ⟨none,d,w⟩,fun h p => ⟨wc h p,?_⟩⟩
  rw [opt,desk,gain,loss,sub_zero,strict_score]
  exact dc h p

variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

theorem branch_policy {S : Set H} (d : ℝ) (w : W)
    (dc : ∀ h ∈ S, d=r.p h) (wc : ∀ h ∈ S, r.valid h w)
    (continuations : ∀ a o, localWin S (n a o))
    (moves : ∀ P, ∃ u, ∀ h ∈ S, pick (bid r l n h P) u=best (bid r l n h P)) :
    localWin S (.ask r l n) := by
  intro P
  obtain ⟨u,q⟩ := moves P
  choose tail e using fun a o => continuations a o (child P a o)
  refine ⟨stitch ⟨u,d,w⟩ tail,?_⟩
  intro h p
  have z := q h p
  cases u with
  | none =>
    refine ⟨wc h p,?_⟩
    rw [opt,desk,bellman,← z,pick,sub_zero]
    exact (strict_score _ _ _).mpr (dc h p)
  | some a =>
    refine ⟨fun o => (e a o h p).1,?_⟩
    rw [opt,desk,bellman,← z,pick,bid,amount]
    change price P a+(∑ o, l.q h a o * loss h (n a o) (child P a o) (tail a o))=_
    simp only [fun o => (e a o h p).2,opt]
    ring

theorem whole_local {S : Set H} {t : Tree H A O W} (p : fullWin S t) : localWin S t := by
  cases t with
  | endAt r => exact p
  | ask r l n => exact p.1

end Recovery

#print axioms Recovery.mandated
#print axioms Recovery.common_report
#print axioms Recovery.leaf_policy
#print axioms Recovery.branch_policy
#print axioms Recovery.whole_local

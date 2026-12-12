import Profile
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]


theorem right_value (h : H) (t : Tree H A O W) (P : Tariff A O) :
    value (label h t) P=gain h t P := by
  induction t generalizing P with
  | endAt r => rfl
  | ask r l n ih =>
    rw [label,value,bellman]
    simp only [right_potential,ih]
    change best (recover r l n h P) = _
    rw [← best_clamp (recover r l n h P),← best_clamp (bid r l n h P)]
    simp only [clip_recover]

variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

theorem right_move (h : H) (P : Tariff A O) (a : A) :
    elective (label h (.ask r l n)) P a=max 0 (bid r l n h P a) := by
  rw [label,elective]
  simp only [right_potential,right_value]
  exact clip_recover _ _ _ _ _ _

theorem free_equal {t : Tree H A O W} {h k : H} (z : label h t=label k t) :
    gain h t free=gain k t free := by
  rw [← right_potential,← right_potential t k,z]

theorem same_move {S : Set H}
    (p : ∀ h ∈ S, ∀ k ∈ S, label h (.ask r l n)=label k (.ask r l n)) (P : Tariff A O) :
    ∃ u, ∀ h ∈ S, pick (bid r l n h P) u=best (bid r l n h P) := by
  by_cases e : S.Nonempty
  · obtain ⟨h,v⟩ := e
    have equal (k : H) (t : k ∈ S) : best (bid r l n h P)=best (bid r l n k P) := by
      rw [← bellman,← bellman,← right_value,← right_value k,p h v k t]
    by_cases z : best (bid r l n h P)=0
    · exact ⟨none,fun k t => z.symm.trans (equal k t)⟩
    have s : 0 < best (bid r l n h P) := lt_of_le_of_ne (rest _) (Ne.symm z)
    obtain ⟨a,q⟩ := maximizer (bid r l n h P)
    cases a with
    | none => exact False.elim (z q.symm)
    | some a =>
      refine ⟨some a,?_⟩
      intro k t
      rw [pick,← equal _ t]
      rw [pick] at q
      have m : max 0 (bid r l n k P a)=best (bid r l n h P) := by
        rw [← right_move,← p h v k t,right_move,q,max_eq_right s.le]
      exact (max_eq_right (clip_pos (s.trans_eq m.symm)).le).symm.trans m
  exact ⟨none,fun h u => False.elim (e ⟨h,u⟩)⟩

theorem same_opt {t u : Tree H A O W} {h k : H} (p : label h t=label k u)
    (P : Tariff A O) : opt h t P=opt k u P := by
  rw [opt,opt,← right_value,← right_value k,risk,risk,← right_forecast,
    ← right_forecast u k,p]

end Recovery

#print axioms Recovery.right_value
#print axioms Recovery.right_move
#print axioms Recovery.free_equal
#print axioms Recovery.same_move
#print axioms Recovery.same_opt

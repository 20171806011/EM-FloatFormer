import Assembly
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}


def rootOnly (t : Tree H A O W) := ∀ P, ∃ π, ∀ h, wins h t P π
def start (s : H) (t : Tree H A O W) := test s t 1 (fun _ => 1)

theorem ordinary (t : Tree H A O W) : rootOnly t ↔ localWin Set.univ t := by
  constructor
  · intro e P
    obtain ⟨π,p⟩ := e P
    exact ⟨π,fun h _ => p h⟩
  intro e P
  obtain ⟨π,p⟩ := e P
  exact ⟨π,fun h => p h (Set.mem_univ _)⟩

theorem economic_equality {t : Tree H A O W} (p : rootOnly t)
    (h k : H) (P : Tariff A O) : gain h t P=gain k t P := by
  cases t with
  | endAt d => rfl
  | ask r l n =>
    rw [bellman,bellman,← best_clamp,← best_clamp (bid r l n k P)]
    congr 1
    funext a
    have q := local_threshold _ _ _ ((ordinary _).mp p)
      (Set.mem_univ h) (Set.mem_univ k) P a
    have z : 0 ≤ price P a := le_max_left _ _
    rw [bid,bid,← clip_sub _ z,q,clip_sub _ z]

theorem root_frame (s : H) (t : Tree H A O W) :
    rootOnly t ↔ contract s 1 (fun _ => 1) t := by
  constructor
  · intro p
    refine ⟨?_,fun P _ => p P⟩
    intro h P
    rw [seen,seen,shift,shift,economic_equality p h s P,economic_equality p h s free]
  intro e P
  exact e.2 P ((min_le_right _ _).trans_lt
    (by rw [one_mul]; exact (shift_le _ _ _).trans_lt (stop_lt s t)))

theorem root_iff (s : H) (t : Tree H A O W) :
    rootOnly t ↔ start s t :=
  (root_frame s t).trans (exact_frame zero_lt_one (fun _ => zero_lt_one))

theorem independent_anchor (s k : H) (t : Tree H A O W) : start s t ↔ start k t :=
  (root_iff s t).symm.trans (root_iff k t)

end Recovery

#print axioms Recovery.ordinary
#print axioms Recovery.economic_equality
#print axioms Recovery.root_frame
#print axioms Recovery.root_iff
#print axioms Recovery.independent_anchor

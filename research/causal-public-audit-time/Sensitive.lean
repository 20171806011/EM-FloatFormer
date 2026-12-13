import Opportunity
noncomputable section
namespace Transcript

variable {Ω : Type} {n r : ℕ} (w : Ω → ℝ) (s : Finset Ω)

def stress (P : Plan Ω n) :=
  four fun h => risk w (adverse h) flexible s P

theorem probe_now (f : Bool → Ω → Bool) (k : Bool → Bool → Bool → Plan Ω n) :
    2*extent w s f ≤ stress w s (.act f k) := by
  unfold extent stress
  rw [← four_adverse]
  exact four_mono fun h => take_legal w s f k (adverse h)

theorem probe_later (f : Bool → Ω → Bool) (k : Bool → Bool → Bool → Plan Ω n) (t : 0<n) :
    mix (fun a z => stress w (cut s (f false) a) (k false a z)) ≤ stress w s (.act f k) := by
  unfold stress
  rw [← four_mix]
  exact four_mono fun h => wait_legal w s f k _ t

theorem stress_empty (P : Plan Ω n) : stress w ∅ P=0 := by
  simp [stress,four,adverse_empty]

theorem stop_two (nw : ∀ i, 0 ≤ w i) (P : Plan Ω n) (e : exactCell w s P r)
    (t : r<n) : 2*mass w s ≤ stress w s P ∧
      3*mass w s ≤ stress w s P + risk w wide (exactAt 0) s P := by
  induction P generalizing s r with
  | done => omega
  | @act m f k ih =>
    by_cases empty : s=∅
    · rw [empty,stress_empty,wide_empty]
      simp [mass]
    rcases (hard_node w s f k nw e.1 false).2 with b|b
    · obtain ⟨d,u,y⟩ := fair_children w s f k nw e empty b
      have g (a z : Bool) := ih false a z (cut s (f false) a) (y false a z) (by omega)
      have v := probe_later w s f k (by omega)
      have x := last_later w s f k (by omega)
      have z := split_mass w s (f false)
      unfold mix at v x
      constructor
      · linarith only [v,z,(g true true).1,(g true false).1,(g false true).1,(g false false).1]
      linarith only [v,x,z,(g true true).2,(g true false).2,(g false true).2,(g false false).2]
    have j := probe_now w s f k
    rw [b] at j
    refine ⟨j,?_⟩
    by_cases zero : r=0
    · have l := e.2.1.resolve_right empty
      rw [zero,pow_zero] at l
      exact (by linarith only [j,one_atom_last w s (.act f k) (by omega) l.le])
    exact le_add_of_le_of_nonneg (first_three w s f k nw e (by omega) b) (last_nonneg w s _)

theorem stop_first (nw : ∀ i, 0 ≤ w i)
    (P : Plan Ω (n+1)) (e : exactCell w s P r) (u : 0<r) (t : r<n+1) :
    2*mass w s + risk w wide (exactAt n) s P ≤ stress w s P := by
  have g := (stop_two w s nw P e t).1
  cases P with
  | act f k =>
    rw [risk,today,pick]
    change 2*mass w s+extent w s f ≤ _
    rcases (hard_node w s f k nw e.1 false).2 with b|b
    · rwa [b,add_zero]
    rw [b]
    have v : 3*mass w s ≤ stress w s (.act f k) := first_three w s f k nw e u b
    linarith only [v]

end Transcript
end

#print axioms Transcript.probe_now
#print axioms Transcript.probe_later
#print axioms Transcript.stress_empty
#print axioms Transcript.stop_two
#print axioms Transcript.stop_first

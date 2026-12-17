import StairIndices
import GraphOrder

/-! The staircase is an attaining finite panel for the two-support envelope.
The existential policy and lower bound refer to the same original row oracle
and the same row-Hamming ball (all trajectories, not just row deletions). -/
namespace M8Stair

open M8Lifetime M8Design M8Adaptive M8GraphEnvelope

def Allowed (m : Nat) (x : Trace (rows m) (ages m)) : Prop :=
  M8Audit.rowDist x (graph m).proxy ≤ 2

def CanAudit (m d : Nat) : Prop :=
  ∃ p : AdaptivePolicy (rows m) (ages m) d, Correct p (Allowed m) 1

theorem cap_mono {a b : Nat} (hab : a ≤ b) : cap a ≤ cap b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a = b+1
    · rw [h]; exact Nat.le_refl _
    · have h' := ih (by omega)
      cases b with
      | zero => exact h'
      | succ b => exact Nat.le_trans h' (by simp [cap])

theorem lower_depth {m d : Nat} (hm : 0 < m) (cert : CanAudit m d) : m+1 ≤ d := by
  obtain ⟨p,hp⟩ := cert
  have ub := graph_depth_envelope (graph m) p hp (no_isolates m)
  rw [rows_cap] at ub
  cases m with
  | zero => omega
  | succ m =>
    by_cases h : d ≤ m+1
    · have h' := cap_mono h
      change cap (m+1)+(m+2) ≤ cap d at ub
      omega
    · omega

theorem static_iff (m : Nat) (A : Mask (rows m)) :
    HasDecoder (Allowed m) 1 A ↔ ∀ i, A i = true := by
  constructor
  · intro h i
    exact graph_static_necessary (graph m) A h i (no_isolates m i)
  · intro allAudited
    apply (decoder_iff _ _ _).mpr
    intro x z _ _ agree
    have h : x = z := funext (fun i => funext (fun t => agree i (allAudited i) t))
    exact congrArg (fun w => lifetime w 1) h

theorem static_price (m : Nat) (A : Mask (rows m)) (h : HasDecoder (Allowed m) 1 A) :
    countRows A = m*(m+3)/2 := by
  have he : A = fun _ => true := funext ((static_iff m A).mp h)
  rw [he, ← rows_formula]
  simp [countRows]

theorem upper_depth (m d : Nat) (hd : m+1 ≤ d) : CanAudit m d := by
  exact M8GraphOrder.ordered_graph_upper (graph m) m d centerRow neighbors
    (by omega) (fun i => Nat.le_trans (Nat.le_of_eq (neighbor_budget i)) hd)
    centers_cover (fun i t _ => local_cover i t)

theorem exact_depth {m d : Nat} (hm : 0 < m) : CanAudit m d ↔ m+1 ≤ d :=
  ⟨lower_depth hm, upper_depth m d⟩

/-- There exists a graph with precisely cap(d) non-isolated rows that admits a
correct policy of depth d, for d=m+1. The universal reverse inequality is
graph_depth_envelope. -/
theorem envelope_attained (m : Nat) :
    ∃ T, ∃ g : EdgePanel (cap (m+1)) T, (∀ i, g.incident i) ∧
      ∃ p : AdaptivePolicy (cap (m+1)) T (m+1),
        Correct p (fun x => M8Audit.rowDist x g.proxy ≤ 2) 1 := by
  rw [← rows_cap]
  exact ⟨ages m,graph m,no_isolates m,upper_depth m (m+1) (Nat.le_refl _)⟩

#print axioms cap_mono
#print axioms lower_depth
#print axioms static_iff
#print axioms static_price
#print axioms upper_depth
#print axioms exact_depth
#print axioms envelope_attained

end M8Stair

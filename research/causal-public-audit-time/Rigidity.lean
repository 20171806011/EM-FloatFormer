import Uniform
noncomputable section
namespace Transcript
open Real

variable {Ω U : Type} [Fintype U] {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)

def slack (P : Plan Ω n) (A : Ask n) :=
  sourceInfo w s - (n*mass w s-panel w wide s P A)*log 2

def sharp (P : Plan Ω n) := ∀ A, slack w s P A=0

def exactCell (P : Plan Ω n) (r : ℕ) :=
  sharp w s P ∧ (s.card=2^r ∨ s=∅) ∧ ∃ a : ℝ, 0 < a ∧ ∀ i ∈ s, w i=a

theorem slack_pos (nw : ∀ i, 0 ≤ w i) (P : Plan Ω n) (A : Ask n) :
    0 ≤ slack w s P A := by
  unfold slack
  have t := mul_le_mul_of_nonneg_right (panel_var w s P A) (log_pos (by norm_num : (1:ℝ)<2)).le
  linarith only [t,reveal_ceiling w s nw (follow P A),reveal_floor w s nw (follow P A)]

theorem launch_cell (μ : U → ℝ) (P : U → Plan Ω n)
    (nw : ∀ i, 0 < w i) (p : ∀ i, 0 < μ i) (one : ∑ i, μ i=1) (pos : 0 < mass w s)
    {r : ℕ} (c : s.card ≤ 2^r) {D : ℝ} (safe : safeFixed w s μ P D)
    (tight : (n:ℝ)-r=4*n*D) (i : U) : exactCell w s (P i) r := by
  obtain ⟨b,g⟩ := source_cap w s r nw pos c
  have j (A : Ask n) := panel_point w s μ P (fun u => (nw u).le) p one b safe tight i A
  have t := slack_pos w s (fun u => (nw u).le) (P i) (fixed n)
  rw [slack,j] at t
  have e : sourceInfo w s = r*mass w s*log 2 := by linarith only [t,b]
  obtain ⟨k,z⟩ := g e
  refine ⟨fun A => ?_,Or.inl k,_,by positivity,z⟩
  rw [slack,j,e]
  ring

theorem mix_zero {f : Bool → Bool → ℝ} (p : ∀ a z, 0 ≤ f a z) (b : mix f ≤ 0) :
    ∀ a z, f a z=0 := by
  unfold mix at b
  intro a z
  cases a <;> cases z <;> linarith only [b,p true true,p true false,p false true,p false false]

variable (f : Bool → Ω → Bool) (k : Bool → Bool → Bool → Plan Ω n)

def extent := wide (bias w s (f false)) (bias w s (f true))

def nodeGap (q : Bool) := localInfo (mass w (cut s (f q) true)) (mass w (cut s (f q) false)) -
  (mass w s-extent w s f)*log 2

theorem node_le (q : Bool) : |bias w s (f q)| ≤ extent w s f := by
  cases q
  · exact le_max_left _ _
  exact le_max_right _ _

theorem node_pos (nw : ∀ i, 0 ≤ w i) (q : Bool) : 0 ≤ nodeGap w s f q := by
  have v := binary_gap _ _ (mass_pos w (cut s (f q) true) nw) (mass_pos w (cut s (f q) false) nw)
  rw [split_mass] at v
  have u := mul_le_mul_of_nonneg_right (node_le w s f q) (log_pos (by norm_num : (1:ℝ)<2)).le
  unfold bias at u
  unfold nodeGap
  linarith only [u,v]

theorem slack_step (q : Bool) (d : Bool → Bool → Ask n) :
    slack w s (.act f k) (.play q d) = nodeGap w s f q+
      mix fun a z => slack w (cut s (f q) a) (k q a z) (d a z) := by
  unfold slack nodeGap extent mix
  rw [panel,info_split w s (f q),Nat.cast_succ,← split_mass w s (f q)]
  unfold mix
  ring

theorem sharp_step (nw : ∀ i, 0 ≤ w i) (e : sharp w s (.act f k)) (q : Bool) :
    nodeGap w s f q=0 ∧ ∀ a z, sharp w (cut s (f q) a) (k q a z) := by
  have g (d : Bool → Bool → Ask n) :
      nodeGap w s f q=0 ∧ ∀ a z, slack w (cut s (f q) a) (k q a z) (d a z)=0 := by
    have b := e (.play q d)
    rw [slack_step] at b
    have u (a z : Bool) := slack_pos w (cut s (f q) a) nw (k q a z) (d a z)
    have v := mix_zero u (by linarith only [b,node_pos w s f nw q])
    rw [mix,v,v,v,v] at b
    exact ⟨by linarith only [b],v⟩
  exact ⟨(g (fun _ _ => fixed n)).1,fun a z A => (g (fun _ _ => A)).2 a z⟩

theorem hard_node (nw : ∀ i, 0 ≤ w i) (e : sharp w s (.act f k)) (q : Bool) :
    extent w s f=|bias w s (f q)| ∧ (extent w s f=0 ∨ extent w s f=mass w s) := by
  have g := (sharp_step w s f k nw e q).1
  unfold nodeGap at g
  have a := mass_pos w (cut s (f q) true) nw
  have b := mass_pos w (cut s (f q) false) nw
  obtain ⟨x,u⟩ := exact_chord a b (node_le w s f q) (by rw [split_mass]; linarith only [g])
  refine ⟨x,?_⟩
  rw [x,← split_mass w s (f q)]
  rcases u with h|h|h
  · simp [h]
  · simp [h,abs_of_nonneg b]
  simp [h,abs_of_nonneg a]

end Transcript
end

#print axioms Transcript.slack_pos
#print axioms Transcript.launch_cell
#print axioms Transcript.mix_zero
#print axioms Transcript.node_le
#print axioms Transcript.node_pos
#print axioms Transcript.slack_step
#print axioms Transcript.sharp_step
#print axioms Transcript.hard_node

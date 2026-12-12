import CarryForcing
import CarryPath

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {q : Law I} {c : I → ℝ}

theorem no_switch_loss (o : StrictMono c) (full : ∀ i, 0 < q.p i) :
    Feasible q c 0 (fun p => afterMark (⟨p,q⟩ : Pair I) ≤ 2/5) M ↔
      Fintype.card I ≤ Fintype.card M := by
  have w : ∀ i, i ∈ (univ : Finset I) ↔
      i = topI q ∨ ∃ _ : Unit, i ∈ (univ : Finset I) := by simp
  have d : Heavy q univ 0 := by
    refine ⟨fun i _ => full i,?_⟩
    simp [value,outside]
  have e := prescribed_price (q := fun _ : Unit => q) (M := M) (S := fun _ => univ)
    o (le_topI q) w (fun _ => d)
  rw [card_univ] at e
  constructor
  · rintro ⟨F,G,s,v⟩
    exact e.mp ⟨F,fun _ => G,fun _ => ⟨s,(after_zero _).mp v⟩⟩
  · intro v
    obtain ⟨F,G,s⟩ := e.mpr v
    exact ⟨F,G (),(s ()).1,(after_zero _).mpr (s ()).2⟩

variable {k : ℕ} [NeZero (spanN k)]

theorem switch_width :
    let q := uniform (spanN k)
    (Feasible q fare 0 (fun p => beforeMark (⟨p,q⟩ : Pair _) ≤ 2/5) M ↔
       2*k ≤ Fintype.card M) ∧
    (Feasible q fare 0 (fun p => afterMark (⟨p,q⟩ : Pair _) ≤ 2/5) M ↔
       spanN k ≤ Fintype.card M) := by
  intro q
  constructor
  · have m (p : Law (Fin (spanN k))) :
        beforeMark (⟨p,q⟩ : Pair _) ≤ 2/5 ↔ Weaker (⟨p,q⟩ : Pair _) standard :=
      (pre_standard _).trans ((one_suffix _ (fun _ _ => uniform_full _)).trans
        (contextual_iff (fun _ _ => uniform_full _) standard_ok))
    simp only [Feasible,m]
    exact count_profile
  · have o : StrictMono (fare (n := spanN k)) := by
      intro x y v
      exact Nat.cast_lt.mpr (Nat.add_lt_add_right v 1)
    simpa only [Fintype.card_fin] using no_switch_loss (M := M) o uniform_full

theorem switch_penalty (u : Fintype.card M = 2*k)
    {F : Channel (Fin (spanN k)) M} {G : Channel M (Fin (spanN k))}
    (s : Safe fare 0 F G) :
    let q := uniform (spanN k)
    let A := (⟨outputLaw q F G,q⟩ : Pair _)
    beforeMark A ≤ 2/5 → tv A = 1/3 ∧ beforeMark A = 2/5 ∧ afterMark A = 7/15 := by
  intro q A v
  have e : Shared A := fun _ _ => uniform_full _
  have r := (contextual_iff e standard_ok).mp
    ((one_suffix A e).mp ((pre_standard _).mp v))
  obtain ⟨h,t⟩ := names_needed (p := outputLaw q F G) fare_mono s (fun _ => le_rfl)
  have g : tv A = 1/3 := gap_tv u t r
  have d : 2/5 ≤ fixed A red := by
    rw [fixed_swap,fixed,Fintype.sum_bool]
    have m (j : Bool) : (red.left.p j - red.right.p j) ≤
        tail A (red.left.p j) (red.right.p j) :=
      (pp_large _).trans (tail_floor _ _ _)
    have f := m true
    norm_num [red,toss] at f ⊢
    linarith [show 0 ≤ tail A (1/5) (3/5) from sum_nonneg fun _ _ => pp_nonneg _]
  exact ⟨g,le_antisymm v (d.trans (le_max_left _ _)),by linarith [switched_narrow A v]⟩

variable {J : Type} [Fintype J]

/- An oracle for the finite suffix value can score each grid edge
directly. Its whole list of terminal likelihood ratios is not needed. -/
omit [LinearOrder I] in
theorem plan_edge (q p : Law I) (S : Finset I) (t : ℝ) (plan : Plan J)
    (g : ∀ i ∈ S, p.p i = t*q.p i) :
    ∑ i ∈ S, limit plan (p.p i) (q.p i) =
      limit plan (∑ i ∈ S, p.p i) (∑ i ∈ S, q.p i) := by
  have e : (∑ i ∈ S, p.p i) = (∑ i ∈ S, q.p i)*t := by
    rw [sum_mul]
    exact sum_congr rfl fun i v => (g i v).trans (mul_comm _ _)
  have w (a : ℝ) (k : 0 ≤ a) : limit plan (a*t) a = a*limit plan t 1 := by
    simpa only [mul_one] using (plan_shape plan).scale a t 1 k
  rw [e,w _ (sum_nonneg fun i _ => q.nn i),sum_mul]
  apply sum_congr rfl
  intro i h
  rw [g _ h,mul_comm,w _ (q.nn i)]

theorem plan_path {L : Tests} (a : Clean L) (o : Monotone c)
    (full : ∀ i, 0 < q.p i) (plan : Plan J) (s b : ℝ) :
    Feasible q c b
      (fun r => TestsMet L q r ∧ step (⟨r,q⟩ : Pair I) (limit plan) 1 1 ≤ s) M ↔
      ∃ (h : M → I) (p : Law I), GridRow q p ∧ Hits q p c b h ∧ PrefixChecks L q p ∧
        step (⟨p,q⟩ : Pair I) (limit plan) 1 1 ≤ s := by
  apply path_complete a o full
  intro p r g w
  exact (step_mono (fun i _ => full i) (fun i _ => full i) g
    (plan_shape plan) zero_le_one 1).trans w

end Carry

#print axioms Carry.no_switch_loss
#print axioms Carry.switch_width
#print axioms Carry.switch_penalty
#print axioms Carry.plan_edge
#print axioms Carry.plan_path

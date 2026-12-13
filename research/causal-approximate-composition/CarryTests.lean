import CarryEnvelope
import CarryEconomy

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- A finite list of tests. A pair (z,u) imposes phi(z) <= u. -/
abbrev Tests := List (ℝ × ℝ)

def Clean (L : Tests) := ∀ v ∈ L, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ 1-v.1 ≤ v.2

def ramp (z u x : ℝ) := 1-z*(1-x)-u

def hull (r : ℝ) : Tests → ℝ → ℝ
  | [] => fun x => max 0 (ramp r 0 x)
  | v::l => fun x => max (ramp v.1 v.2 x) (hull r l x)

variable {r : ℝ} {L : Tests}

theorem ramp_mono {z : ℝ} (a : 0 ≤ z) (u : ℝ) : Monotone (ramp z u) := by
  intro x y h
  unfold ramp
  linarith [mul_le_mul_of_nonneg_left h a]

theorem ramp_convex (z u : ℝ) : ConvexRay (ramp z u) := by
  intro x y w _ _ _
  unfold ramp
  exact le_of_eq (by ring)

theorem clean_tail {v : ℝ × ℝ} (h : Clean (v::L)) : Clean L :=
  fun _ a => h _ (List.mem_cons_of_mem _ a)

theorem hull_rising (b : 1 ≤ r) (h : Clean L) : Rising (hull r L) := by
  induction L with
  | nil =>
    rw [hull]
    refine ⟨fun _ _ k => max_le_max le_rfl (ramp_mono (zero_le_one.trans b) _ k),
      peak_convex ?_ (ramp_convex _ _),?_,?_⟩
    · intro _ _ _ _ _ _
      simp
    · simp [ramp,sub_nonpos.mpr b]
    · norm_num [ramp]
  | cons v l ih =>
    have i := ih (clean_tail h)
    obtain ⟨a,d,e⟩ := h v (List.mem_cons_self)
    rw [hull]
    exact ⟨fun _ _ k => max_le_max (ramp_mono a _ k) (i.mono k),
      peak_convex (ramp_convex _ _) i.convex, by
        rw [i.zero,max_eq_right (show ramp v.1 v.2 0 ≤ 0 by simp [ramp,e])],by
        rw [i.one,max_eq_right (show ramp v.1 v.2 1 ≤ 1 by simp [ramp,d])]⟩

theorem hull_le (t c : ℝ) :
    hull r L t ≤ c ↔ 0 ≤ c ∧ ramp r 0 t ≤ c ∧ ∀ v ∈ L, ramp v.1 v.2 t ≤ c := by
  induction L with
  | nil => simp [hull]
  | cons v l ih =>
    rw [hull,max_le_iff,ih]
    simp only [List.forall_mem_cons]
    tauto

theorem hull_covers (t : ℝ) (v : ℝ × ℝ) (h : v ∈ L) :
    ramp v.1 v.2 t ≤ hull r L t :=
  ((hull_le (r := r) (L := L) t _).mp le_rfl).2.2 v h

variable {I : Type} [Fintype I] [LinearOrder I] {q p : Law I}

def TestsMet (L : Tests) (q p : Law I) :=
  ∀ v ∈ L, profile (⟨p,q⟩ : Pair I) v.1 ≤ v.2

def ExtraLine (r : ℝ) (q : Law I) := ∀ (p : Law I) i, ramp r 0 (cdf q i) ≤ cdf p i

omit [LinearOrder I] in
theorem diagonal_met (h : Clean L) (q : Law I) : TestsMet L q q := by
  intro v k
  obtain ⟨_,a,b⟩ := h v k
  unfold profile tail
  apply le_trans (b := ∑ i, q.p i * v.2)
  · apply sum_le_sum
    intro i _
    change pp (1*q.p i - v.1*q.p i) ≤ _
    exact max_le (by linarith [mul_le_mul_of_nonneg_left b (q.nn i)]) (mul_nonneg (q.nn _) a)
  · rw [← sum_mul,q.total,one_mul]

theorem test_required {z u : ℝ} (h : profile (⟨p,q⟩ : Pair I) z ≤ u) (i : I) :
    ramp z u (cdf q i) ≤ cdf p i := by
  have w := (reward_le (⟨p,q⟩ : Pair I) 1 z (high i) (high_range i)).trans h
  simp only [high_value,one_mul] at w
  unfold ramp
  linarith

theorem test_floor (h : Clean L) (b : 1 ≤ r) (e : ExtraLine r q) :
    FloorLaw (TestsMet L q) q (increments q (hull_rising b h)) := by
  refine ⟨diagonal_met h q,?_,?_⟩
  · intro v k
    exact price_cap _ _ _ (h v k).2.1 fun x _ _ => hull_covers x v k
  · intro p g i
    rw [increments_below,hull_le]
    exact ⟨cdf_nn _ _,e p i,fun v k => test_required (g v k) i⟩

theorem extra_max (q : Law I) (b : 1 ≤ r) (f : 1 ≤ r*q.p (topI q)) : ExtraLine r q := by
  intro p i
  rcases (le_topI q i).eq_or_lt with u|u
  · rw [u,cdf_top,cdf_top]
    simp [ramp]
  · have g := (cdf_before q u).trans_eq
      (show before q (topI q) = 1 - q.p (topI q) by
        linarith [cdf_top q q,cdf_add q (topI q)])
    have a := mul_le_mul_of_nonneg_left g (zero_le_one.trans b)
    unfold ramp
    linarith [cdf_nn p i]

theorem tests_economy (h : Clean L) (b : 1 ≤ r) (e : ExtraLine r q)
    {c : I → ℝ} {s : ℝ} (o : Monotone c) (full : ∀ x, 0 < q.p x) (g : 0 ≤ s) :
    ∃ S D, Economy q (increments q (hull_rising b h)) c s (TestsMet L q) S D :=
  economy o full g (test_floor h b e)

end Carry

#print axioms Carry.ramp_mono
#print axioms Carry.ramp_convex
#print axioms Carry.clean_tail
#print axioms Carry.hull_rising
#print axioms Carry.hull_le
#print axioms Carry.hull_covers
#print axioms Carry.diagonal_met
#print axioms Carry.test_required
#print axioms Carry.test_floor
#print axioms Carry.extra_max
#print axioms Carry.tests_economy

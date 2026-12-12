import CarrySwitch
import CarryLower

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {k : ℕ} {M : Type} [Fintype M]

def forcing (k : ℕ) : Both k → Fin (spanN k)
  | .inl i => teeth k (.inl i)
  | .inr i => ⟨spanN k - run i.val - 1,by
      have w := run_strict i.isLt
      unfold spanN
      omega⟩

theorem force_low (i : Fin k) : rank (forcing k (.inl i)) = spike i := left_rank i
theorem force_high (i : Fin k) : rank (forcing k (.inr i)) = spanN k - run i.val := by
  have w := run_strict i.isLt
  change spanN k - run i.val - 1 + 1 = _
  unfold spanN
  omega

theorem low_side (i : Fin k) {x : ℕ}
    (g : Window (spanN k) (rank (forcing k (.inl i))) x) :
    spike i ≤ 2*x ∧ x ≤ spike i := by
  rw [force_low] at g
  exact ⟨g.2.1,g.1⟩

theorem high_side (i : Fin k) {x : ℕ}
    (g : Window (spanN k) (rank (forcing k (.inr i))) x) :
    spike i ≤ 2*(spanN k+1-x) ∧ spanN k+1-x ≤ spike i := by
  rw [force_high] at g
  have w := run_strict i.isLt
  unfold spike
  rw [run_step]
  unfold Window spanN at *
  omega

theorem forcing_separated {s t : Both k} {x : ℕ}
    (w : Window (spanN k) (rank (forcing k s)) x)
    (v : Window (spanN k) (rank (forcing k t)) x) : s = t := by
  cases s with
  | inl i =>
    obtain ⟨a,d⟩ := low_side i w
    cases t with
    | inl j =>
      obtain ⟨u,r⟩ := low_side j v
      exact congrArg Sum.inl (spike_unique (by omega) (by omega))
    | inr j =>
      obtain ⟨_,r⟩ := high_side j v
      have e := spike_small i
      have f := spike_small j
      unfold spanN at r
      omega
  | inr i =>
    obtain ⟨a,d⟩ := high_side i w
    cases t with
    | inl j =>
      obtain ⟨_,r⟩ := low_side j v
      have e := spike_small i
      have f := spike_small j
      unfold spanN at d
      omega
    | inr j =>
      obtain ⟨u,r⟩ := high_side j v
      exact congrArg Sum.inr (spike_unique (by omega) (by omega))

theorem forcing_edges {s : Both k} {x : ℕ}
    (w : Window (spanN k) (rank (forcing k s)) x) :
    x ≤ run k ∨ 2*run k < x := by
  cases s with
  | inl i => exact Or.inl ((low_side i w).2.trans (spike_small i))
  | inr i =>
    have h := (high_side i w).2.trans (spike_small i)
    unfold spanN at h
    omega

variable [NeZero (spanN k)]

theorem fill_names {p : Law (Fin (spanN k))} {h : M → Fin (spanN k)}
    (u : Fintype.card M = 2*k)
    (g : Hits (uniform (spanN k)) p fare 0 h)
    (a : Weaker (⟨p,uniform (spanN k)⟩ : Pair _) standard) (m : M) :
    rank (h m) ≤ run k ∨ 2*run k < rank (h m) := by
  have w (s : Both k) : ∃ y, Window (spanN k) (rank (forcing k s)) (rank (h y)) := by
    let i := forcing k s
    have d := prefix_floor standard_ok standard_sorted uniform_full a i
    obtain ⟨y,e,t⟩ := g i ((live_uniform _).trans_le d)
    exact ⟨y,(numeric_window _ _).mp ⟨e,d.trans t⟩⟩
  choose f t using w
  have d : Function.Injective f := by
    intro i j a
    exact forcing_separated (t i) (a.symm ▸ t j)
  have c : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨d,by simp [Both,u,two_mul]⟩
  obtain ⟨s,rfl⟩ := c.2 m
  exact forcing_edges (t s)

theorem gap_tv {p : Law (Fin (spanN k))} {h : M → Fin (spanN k)}
    (u : Fintype.card M = 2*k)
    (g : Hits (uniform (spanN k)) p fare 0 h)
    (a : Weaker (⟨p,uniform (spanN k)⟩ : Pair _) standard) :
    tv (⟨p,uniform (spanN k)⟩ : Pair _) = 1/3 := by
  have n : 0 < run k := by
    have w := Nat.pos_of_ne_zero (NeZero.ne (spanN k))
    unfold spanN at w
    omega
  let i : Fin (spanN k) := ⟨2*run k-1,by unfold spanN; omega⟩
  have r : rank i = 2*run k := by change 2*run k-1+1 = _; omega
  have d : 0 < (run k : ℝ) := Nat.cast_pos.mpr n
  have y : cdf (uniform (spanN k)) i = 2/3 := by
    rw [uniform_rank,r,spanN,Nat.cast_mul,Nat.cast_mul]
    norm_num
    field_simp
  have x : cdf p i ≤ 1/3 := by
    by_cases v : 0 < cdf p i
    · obtain ⟨m,w,e⟩ := g i v
      have k' := fare_rank.mp w
      have t := fill_names u g a m
      have j : rank (h m) ≤ run k := by omega
      apply e.trans
      rw [uniform_rank]
      have t : (spanN k:ℝ) = 3*(run k:ℝ) := by simp [spanN]
      rw [t]
      field_simp
      exact_mod_cast j
    · linarith
  have b : tv (⟨p,uniform (spanN k)⟩ : Pair _) ≤ 1/3 := (a 1 zero_le_one).trans_eq standard_values.2.2.2
  apply le_antisymm b
  have e := reward_le (⟨p,uniform (spanN k)⟩ : Pair _) 1 1 (high i) (high_range i)
  change 1*value p (high i)-1*value (uniform (spanN k)) (high i) ≤ tv _ at e
  rw [high_value,high_value,y] at e
  linarith

end Carry

#print axioms Carry.force_low
#print axioms Carry.force_high
#print axioms Carry.low_side
#print axioms Carry.high_side
#print axioms Carry.forcing_separated
#print axioms Carry.forcing_edges
#print axioms Carry.fill_names
#print axioms Carry.gap_tv

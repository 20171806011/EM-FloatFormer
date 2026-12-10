import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CapacityFront
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
def Live (s : ℕ → Prop) (a b : ℕ) : Prop := ∃ j, a < j ∧ j ≤ b ∧ s j

/-- One reversible line move, preserving all sites other than a positive i.
    Node zero is the permanent predecessor. Idle relaxations also satisfy this. -/
def Step (s t : ℕ → Prop) : Prop :=
  ∃ i, 0 < i ∧ s (i-1) ∧ (∀ j, j ≠ i → (s j ↔ t j))

/-- When a is absent, the segment (a,b] cannot transition between empty and nonempty. -/
theorem barrier_step {s t : ℕ → Prop} {a b : ℕ} (h : Step s t) (off : ¬s a) :
    Live s a b ↔ Live t a b := by
  obtain ⟨i,hi,hp,unch⟩ := h
  constructor
  · rintro ⟨j,hj,hb,hs⟩
    by_cases ne : j = i
    · subst j
      have aa : a < i-1 := by
        by_contra! z
        have eq : i-1=a := by omega
        exact off (eq ▸ hp)
      exact ⟨i-1,aa,by omega,(unch _ (by omega)).mp hp⟩
    · exact ⟨j,hj,hb,(unch _ ne).mp hs⟩
  · rintro ⟨j,hj,hb,ht⟩
    by_cases ne : j = i
    · subst j
      have aa : a < i-1 := by
        by_contra! z
        have eq : i-1=a := by omega
        exact off (eq ▸ hp)
      exact ⟨i-1,aa,by omega,hp⟩
    · exact ⟨j,hj,hb,(unch _ ne).mpr ht⟩

theorem barrier_path (s : ℕ → ℕ → Prop) (a b t : ℕ)
    (hs : ∀ k, k<t → Step (s k) (s (k+1))) (ha : ∀ k, k<t → ¬ s k a) :
    Live (s 0) a b ↔ Live (s t) a b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (ih (fun k h => hs k (by omega)) (fun k h => ha k (by omega))).trans
      (barrier_step (hs t (by omega)) (ha t (by omega)))

theorem forced_nonempty (s : ℕ → ℕ → Prop) (a b t : ℕ)
    (hs : ∀ k, k<t → Step (s k) (s (k+1))) (ha : ∀ k, k<t → ¬ s k a)
    (hb : a < b) (hend : s t b) : Live (s 0) a b :=
  (barrier_path s a b t hs ha).mpr ⟨b,hb,le_rfl,hend⟩

theorem forced_empty (s : ℕ → ℕ → Prop) (a b t : ℕ)
    (hs : ∀ k, k<t → Step (s k) (s (k+1))) (ha : ∀ k, k<t → ¬ s k a)
    (hend : ¬Live (s t) a b) : ¬Live (s 0) a b :=
  fun h => hend ((barrier_path s a b t hs ha).mp h)

/-- Occupation times of a once-placed site form an interval, possibly open at the end. -/
def One (s : ℕ → ℕ → Prop) (u : ℕ) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → s i u → s k u → s j u

theorem shifted_barrier (s : ℕ → ℕ → Prop) (a b t T : ℕ) (ht : t ≤ T)
    (hs : ∀ k, k<T → Step (s k) (s (k+1)))
    (off : ∀ k, t ≤ k → k<T → ¬s k a) :
    Live (s t) a b ↔ Live (s T) a b := by
  have hyp := barrier_path (fun k => s (t+k)) a b (T-t)
    (fun k h => by simpa [Nat.add_assoc] using hs (t+k) (by omega))
    (fun k h => off (t+k) (by omega) (by omega))
  simpa [Nat.add_sub_of_le ht] using hyp

theorem past_support (s : ℕ → ℕ → Prop) {u f t : ℕ}
    (uf : u<f) (initial : ¬Live (s 0) u f) (final : s t f)
    (hs : ∀ k, k<t → Step (s k) (s (k+1))) :
    ∃ k < t, s k u := by
  by_contra! h
  exact initial (forced_nonempty s u f t hs h uf final)

theorem no_return (s : ℕ → ℕ → Prop) {u t : ℕ} (seen : ∃ i≤t, s i u)
    (one : One s u) (off : ¬s t u) : ∀ k, t ≤ k → ¬s k u := by
  obtain ⟨i,hi,si⟩ := seen
  intro k hk sk
  exact off (one i t k hi hk si sk)

/-- At first placement of f, each previously seen once-placed internal node is
    present: at t the predecessor is needed, and the open interior is empty at T. -/
theorem pin_before_checkpoint (s : ℕ → ℕ → Prop) {u f t T : ℕ}
    (uf : u<f) (tt : t≤T) (seen : ∃ i ≤ t, s i u) (one : One s u)
    (pred : s t (f-1)) (noin : ¬Live (s T) u (f-1))
    (hs : ∀ k, k<T → Step (s k) (s (k+1))) : s t u := by
  by_contra off
  have nr := no_return s seen one off
  by_cases q : u=f-1
  · exact off (q ▸ pred)
  · have ae := shifted_barrier s u (f-1) t T tt hs (fun k t' _ => nr k t')
    exact noin (ae.mp ⟨f-1,by omega,le_rfl,pred⟩)

/-- Any earlier checkpoint interval containing a once-placed site stays occupied
   after that site has first been seen. -/
theorem earlier_interval_lock (s : ℕ → ℕ → Prop) {a u f t T : ℕ}
    (au : a<u) (uf : u≤f) (tt : t≤T) (seen : ∃ i ≤ t, s i u) (one : One s u)
    (last : s T f) (hs : ∀ k, k<T → Step (s k) (s (k+1))) : Live (s t) a f := by
  by_cases on : s t u
  · exact ⟨u,au,uf,on⟩
  · have nr := no_return s seen one on
    by_cases same : u=f
    · exact False.elim (nr T tt (same ▸ last))
    · have ae := shifted_barrier s u f t T tt hs (fun k t' _ => nr k t')
      obtain ⟨j,hj,hf,sj⟩ := ae.mpr ⟨f,by omega,le_rfl,last⟩
      exact ⟨j,by omega,hf,sj⟩

open Finset in
theorem ranked_sum (a : ℕ → ℕ) (k M : ℕ) (hk : k ≤ M)
    (h : ∀ j < k, a j + j ≤ M) :
    2 * ∑ j ∈ range k, a j ≤ M*(M+1) := by
  have aux : ∀ t ≤ k, 2*(∑ j ∈ range t, a j)+t*t ≤ 2*M*t+t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := ih (by omega)
      have h2 := h t (by omega)
      rw [sum_range_succ]
      nlinarith
  have h3 := aux k le_rfl
  zify at hk h3 ⊢
  nlinarith [sq_nonneg ((M:ℤ)-(k:ℤ))]

theorem leg_count (n a p k l : ℕ) (pa : n+(n-a) ≤ p)
    (moves : l+k=2*p) (aH : a ≤ H) :
    2*n+2*(n-H) ≤ l+k := by omega

theorem combined_legs (n H k l r : ℕ)
    (hl : 2*n+2*(n-H) ≤ l+k) (hr : 2*n+2*(n-H) ≤ r+k) :
    1+4*n+4*(n-H) ≤ (1+l+r)+2*k := by omega

theorem double_cap {M t j : ℕ} (hM : 8 ≤ M) (ht : 4*t ≤ M) (hj : j ≤ t) :
    M ≤ 4*((M-j)/2) := by omega

theorem coarse_upper {n e direct dual : ℕ} (he : e≤n)
    (h1 : direct ≤ 2*(n-e)) (h2 : dual ≤ 4*e) :
    1+2*(direct+dual) ≤ 1+4*n+4*e := by omega

theorem positive_gap (n S H : R) (sh : S ≤ H) :
    max 0 (n-S) - max 0 (n-H) ≤ H-S := by
  rcases le_total 0 (n-H) with h|h
  · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ n-S)]
    linarith
  · rw [max_eq_left h]; rcases le_total 0 (n-S) with g|g
    · rw [max_eq_right g]; linarith
    · rw [max_eq_left g]; linarith

/-- Pointwise supporting line for reciprocal clock energy. -/
theorem tangent (u t : R) (_hu : 0<u) (ht : 0<t) :
    2*u-t ≤ u^2 / t := (le_div_iff₀ ht).mpr (by nlinarith [sq_nonneg (u-t)])

open Finset in
theorem deadline_bound (L : ℕ) (τ : ℕ → R) (D : R)
    (hL : 0<L) (hD : 0<D) (ht : ∀ i<L, 0<τ i)
    (time : ∑ i ∈ range L, τ i ≤ D) :
    (L:R)^2 / D ≤ ∑ i ∈ range L, (1 / τ i) := by
  have hLp : 0 < (L:R) := by exact_mod_cast hL
  let u : R := D/(L:R)
  have hu : 0<u := div_pos hD hLp
  have S := sum_le_sum (s := range L) (f := fun i => 2*u-τ i)
    (g := fun i => u^2*(1/τ i)) (fun i hi => by
       simpa [div_eq_mul_inv] using tangent u (τ i) hu (ht i (mem_range.mp hi)))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at S
  have E : D ≤ u^2 * ∑ i ∈ range L, (1 / τ i) := by
    have huL : (L:R)*u=D := by dsimp [u]; field_simp
    linarith
  apply (div_le_iff₀ hD).mpr
  dsimp [u] at E
  rw [div_pow] at E
  have Et : D ≤ (D^2 * (∑ i ∈ range L, (1 / τ i))) / (L:R)^2 := by
    convert E using 1; ring
  have pp := (le_div_iff₀ (sq_pos_of_pos hLp)).mp Et
  nlinarith [mul_pos hD (sub_pos.mpr (lt_add_one (0:R)))]

theorem uniform_sandwich (m D l α γ : R)
    (unit : 0<α*l^2/D) (_hm : 0≤γ*m*D) (E : R)
    (floor : α*l^2/D ≤ E) (roof : E ≤ α*l^2/D+γ*m*D) :
    1 ≤ E/(α*l^2/D) ∧ E/(α*l^2/D) ≤ 1+(γ*m*D)/(α*l^2/D) := by
  constructor
  · apply (le_div_iff₀ unit).mpr
    simpa using floor
  · calc
      _ ≤ (α*l^2/D+γ*m*D)/(α*l^2/D) := (div_le_div_iff_of_pos_right unit).mpr roof
      _ = _ := by rw [add_div,div_self (ne_of_gt unit)]

open Finset in
/-- Sum of six times the direct-tapered capacities 1+i(i+1)/2. -/
theorem cubic_slots_weight (v : ℕ) :
    (∑ i ∈ range v, (6 + 3*(i:ℤ)*((i:ℤ)+1))) =
       6*(v:ℤ)+(v:ℤ)*((v:ℤ)+1)*((v:ℤ)-1) := by
  induction v with
  | zero => simp
  | succ v ih => rw [sum_range_succ,ih]; push_cast; ring

theorem three_level_peak (M : ℕ) (hM : 3 ≤ M) :
    1 + 3*((M+1)/3 -1) ≤ M-1 := by omega

#print axioms cubic_slots_weight
#print axioms three_level_peak
#print axioms shifted_barrier
#print axioms past_support
#print axioms no_return
#print axioms pin_before_checkpoint
#print axioms earlier_interval_lock
#print axioms barrier_step
#print axioms barrier_path
#print axioms forced_nonempty
#print axioms forced_empty
#print axioms ranked_sum
#print axioms leg_count
#print axioms combined_legs
#print axioms double_cap
#print axioms coarse_upper
#print axioms positive_gap
#print axioms tangent
#print axioms deadline_bound
#print axioms uniform_sandwich
end CapacityFront

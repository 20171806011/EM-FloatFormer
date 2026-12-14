import Std
namespace AutonomousHorizon
set_option maxHeartbeats 2000000

def Descending {A : Type} (P : Nat → A → Prop) :=
  ∀ {i j x}, i ≤ j → P j x → P i x

theorem finite_exclusion {A : Type} (P : Nat → A → Prop) (anti : Descending P)
    (pool : List A) (h : ∀ x ∈ pool, ∃ n, ¬ P n x) :
    ∃ N, ∀ x ∈ pool, ¬ P N x := by
  induction pool with
  | nil => exact ⟨0,by simp⟩
  | cons a pool ih =>
    obtain ⟨p,hp⟩ := h a (by simp)
    obtain ⟨q,hq⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨max p q,?_⟩
    intro x hx hgood
    rcases List.mem_cons.mp hx with rfl|hh
    · exact hp (anti (Nat.le_max_left ..) hgood)
    · exact hq x hh (anti (Nat.le_max_right ..) hgood)

theorem finite_compact {A : Type} (P : Nat → A → Prop) (anti : Descending P)
    (pool : List A) (h : ∀ n, ∃ x ∈ pool, P n x) :
    ∃ x ∈ pool, ∀ n, P n x := by
  classical
  apply Classical.byContradiction
  intro hn
  have hk (x : A) (hx : x ∈ pool) : ∃ n, ¬ P n x := by
    apply Classical.byContradiction
    intro no
    exact hn ⟨x,hx,fun n => Classical.byContradiction (fun hp => no ⟨n,hp⟩)⟩
  obtain ⟨N,hN⟩ := finite_exclusion P anti pool hk
  obtain ⟨x,hx,hp⟩ := h N
  exact hN x hx hp

theorem finite_failure_iff {A : Type} (P : Nat → A → Prop) (anti : Descending P)
    (pool : List A) :
    (¬ ∃ x ∈ pool, ∀ n, P n x) ↔ ∃ N, ∀ x ∈ pool, ¬ P N x := by
  classical
  constructor
  · intro h
    apply finite_exclusion P anti pool
    intro x hx
    apply Classical.byContradiction
    intro hh
    exact h ⟨x,hx,fun i => Classical.byContradiction (fun hi => hh ⟨i,hi⟩)⟩
  · rintro ⟨N,hN⟩ ⟨x,hx,h⟩
    exact hN x hx (h N)

def Clusters {A : Type} (near : Nat → A → A → Prop) :=
  ∀ u : Nat → A, ∃ x, ∃ j : Nat → Nat, (∀ n, n ≤ j n) ∧
    ∀ e, ∃ N, ∀ n ≥ N, near e x (u (j n))

def FailureOpen {A : Type} (near : Nat → A → A → Prop) (P : Nat → A → Prop) :=
  ∀ n x, ¬ P n x → ∃ e, ∀ y, near e x y → ¬ P n y

/-- With compactness and closedness supplied, the nested feasibility
    exchange applies to the same controller, not a sequence of policies. -/
theorem closed_exchange {A : Type} (near : Nat → A → A → Prop) (P : Nat → A → Prop)
    (compact : Clusters near) (closed : FailureOpen near P) (anti : Descending P)
    (h : ∀ n, ∃ x, P n x) :
    ∃ x, ∀ n, P n x := by
  classical
  let u (n : Nat) := Classical.choose (h n)
  obtain ⟨x,j,hj,hconv⟩ := compact u
  refine ⟨x,fun i => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨e,he⟩ := closed i x no
  obtain ⟨N,hN⟩ := hconv e
  let n := max i N
  have ha : i ≤ n := Nat.le_max_left ..
  have hb : N ≤ n := Nat.le_max_right ..
  have hp : P (j n) (u (j n)) := Classical.choose_spec (h (j n))
  exact he _ (hN n hb) (anti (Nat.le_trans ha (hj n)) hp)

def Through {A : Type} (R : Nat → A → Rat) (v : Nat → Rat) (n : Nat) (x : A) :=
  ∀ i ≤ n, R i x ≤ v i

theorem through_desc {A : Type} (R : Nat → A → Rat) (v : Nat → Rat) :
    Descending (Through R v) :=
  fun hij hR i hi => hR i (Nat.le_trans hi hij)

theorem through_all {A : Type} (R : Nat → A → Rat) (v : Nat → Rat) (x : A) :
    (∀ n, Through R v n x) ↔ ∀ n, R n x ≤ v n := by
  constructor
  · exact fun h n => h n n (Nat.le_refl n)
  · exact fun h _ i _ => h i

theorem anytime_exchange {A : Type} (near : Nat → A → A → Prop)
    (R : Nat → A → Rat) (v : Nat → Rat) (compact : Clusters near)
    (closed : FailureOpen near (Through R v))
    (h : ∀ n, ∃ x, ∀ i ≤ n, R i x ≤ v i) :
    ∃ x, ∀ n, R n x ≤ v n := by
  obtain ⟨x,hx⟩ := closed_exchange near (Through R v) compact closed (through_desc R v) h
  exact ⟨x,(through_all R v x).1 hx⟩

/-- Clearing a stopping-event denominator gives a closed inequality and
    does not force a conditional decision on a null event. -/
theorem clear_denominator (numer den limit : Rat) (h : 0 < den) :
    numer * den⁻¹ ≤ limit ↔ numer ≤ limit*den := by
  have hi : den * den⁻¹ = 1 := Rat.mul_inv_cancel den (Rat.ne_of_gt h)
  constructor
  · intro hl
    have hh := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt h)
    grind
  · intro hl
    have hh := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt (Rat.inv_pos.mpr h))
    grind

end AutonomousHorizon

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
A common-suffix dynamic program for finite controlled processes. A scorer state
includes the hidden model, legal observation history and current mode. An agent
sees only the row. Stage indices count down; time is public. One common setting
per layer. Commands may specify a contingent writer. Only the success of a
whole controller on the required support is demanded.
-/

noncomputable section
namespace SharedSuffix
open Finset

structure Law (A : Type*) [Fintype A] where
  weight : A → ℝ
  nn : ∀ a, 0 ≤ weight a
  unit : ∑ a, weight a = 1

variable {S Y G A : Type*} [Fintype S] [Fintype A]

structure Arena (S Y G A : Type*) [Fintype S] where
  row : ℕ → S → Y
  allowed : ℕ → G → S → A → Prop
  gap : ℕ → G → S → A → ℝ
  gap_nn : ∀ t g s a, 0 ≤ gap t g s a
  move : ℕ → G → S → A → Law S
  stop : S → Prop
  finalGap : S → ℝ
  final_nn : ∀ s, 0 ≤ finalGap s

inductive Program (Y G A : Type*) [Fintype A] : ℕ → Type _ where
  | done : Program Y G A 0
  | next {n : ℕ} (g : G) (π : Y → Law A) (tail : Program Y G A n) : Program Y G A (n+1)

def mean {I : Type*} [Fintype I] (p : Law I) (f : I → ℝ) : ℝ :=
  ∑ i, p.weight i * f i

theorem mean_nonneg {I : Type*} [Fintype I] (p : Law I) (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ mean p f :=
  sum_nonneg fun i _ => mul_nonneg (p.nn i) (hf i)

theorem mean_mono {I : Type*} [Fintype I] (p : Law I) (f g : I → ℝ)
    (hf : ∀ i, 0 < p.weight i → f i ≤ g i) : mean p f ≤ mean p g := by
  apply sum_le_sum
  intro i _
  rcases (p.nn i).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (hf i h) h.le

theorem mean_add {I : Type*} [Fintype I] (p : Law I) (f : I → ℝ) (d : ℝ) :
    mean p (fun i => f i + d) = mean p f + d := by
  unfold mean
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, p.unit, one_mul]

theorem mean_zero {I : Type*} [Fintype I] (p : Law I) (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    mean p f = 0 ↔ ∀ i, 0 < p.weight i → f i = 0 := by
  constructor
  · intro h i hi
    have hu : p.weight i * f i ≤ 0 := by
      rw [← h]
      exact single_le_sum (f := fun j => p.weight j * f j)
        (fun j _ => mul_nonneg (p.nn j) (hf j)) (mem_univ i)
    exact le_antisymm (le_of_mul_le_mul_left (by simpa using hu) hi) (hf i)
  intro h
  refine sum_eq_zero fun i _ => ?_
  rcases (p.nn i).eq_or_lt with hz|hz
  · simp [← hz]
  simp [h i hz]

theorem supported (p : Law A) : ∃ a, 0 < p.weight a := by
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ a, p.weight a ≠ 0 by rw [p.unit]; norm_num)
  exact ⟨a, lt_of_le_of_ne' (p.nn a) ha⟩

def point [DecidableEq A] (a : A) : Law A where
  weight b := if b = a then 1 else 0
  nn b := by split <;> norm_num
  unit := by simp

variable (M : Arena S Y G A)

def stepCost (n : ℕ) (g : G) (x : S) (p : Law A) (v : S → ℝ) : ℝ :=
  mean p fun a => M.gap n g x a + mean (M.move n g x a) v

def rowOK (n : ℕ) (g : G) (x : S) (p : Law A) (U : S → Prop) : Prop :=
  ∀ a, 0 < p.weight a → M.allowed n g x a ∧
    ∀ z, 0 < (M.move n g x a).weight z → U z

def good : {n : ℕ} → Program Y G A n → S → Prop
  | _, .done, x => M.stop x
  | n+1, .next g π Q, x => rowOK M n g x (π (M.row n x)) (good Q)

def risk (round : ℝ → ℝ) : {n : ℕ} → Program Y G A n → S → ℝ
  | _, .done, x => round (M.finalGap x)
  | n+1, .next g π Q, x => round (stepCost M n g x (π (M.row n x)) (risk round Q))

-- The entire suffix profile is bound before the universal row quantifier.
-- An upper grid operator can be substituted for id.
def frontier (round : ℝ → ℝ) : ℕ → (S → Prop) → (S → ℝ) → Prop
  | 0, D, v => ∀ x, D x → M.stop x ∧ v x = round (M.finalGap x)
  | n+1, D, v => ∃ (U : S → Prop) (w : S → ℝ), frontier round n U w ∧
      ∃ g, ∀ y, ∃ p : Law A, ∀ x, D x → M.row n x = y →
        rowOK M n g x p U ∧ v x = round (stepCost M n g x p w)

theorem step_congr (n : ℕ) (g : G) (x : S) (p : Law A) (U : S → Prop)
    (h : rowOK M n g x p U) (v w : S → ℝ) (hv : ∀ j, U j → v j = w j) :
    stepCost M n g x p v = stepCost M n g x p w := by
  unfold stepCost mean
  refine sum_congr rfl fun a _ => ?_
  rcases (p.nn a).eq_or_lt with ha|ha
  · simp [← ha]
  have he : (∑ z, (M.move n g x a).weight z * v z) =
      ∑ z, (M.move n g x a).weight z * w z := by
    refine sum_congr rfl fun z _ => ?_
    rcases ((M.move n g x a).nn z).eq_or_lt with hz|hz
    · simp [← hz]
    rw [hv z ((h a ha).2 z hz)]
  dsimp only
  rw [he]

theorem exact_profile (round : ℝ → ℝ) (n : ℕ) (D : S → Prop) (v : S → ℝ) :
    frontier M round n D v ↔
      ∃ P : Program Y G A n, ∀ x, D x → good M P x ∧ v x = risk M round P x := by
  induction n generalizing D v with
  | zero =>
    constructor
    · intro h
      exact ⟨.done,h⟩
    rintro ⟨P,h⟩
    cases P
    exact h
  | succ n ih =>
    constructor
    · rintro ⟨U,w,hw,g,hrows⟩
      obtain ⟨Q,hQ⟩ := (ih U w).mp hw
      choose π hπ using hrows
      refine ⟨.next g π Q, fun x hx => ?_⟩
      obtain ⟨hl,hv⟩ := hπ (M.row n x) x hx rfl
      constructor
      · intro a ha
        obtain ⟨hag,hok⟩ := hl a ha
        exact ⟨hag,fun z hz => (hQ z (hok z hz)).1⟩
      rw [risk,hv,step_congr M n g x _ U hl w (risk M round Q) (fun z hz => (hQ z hz).2)]
    rintro ⟨P,hP⟩
    cases P with
    | next g π Q =>
      refine ⟨good M Q, risk M round Q, (ih _ _).mpr ⟨Q,fun _ hz => ⟨hz,rfl⟩⟩, g,
        fun y => ⟨π y,fun x hx hy => ?_⟩⟩
      subst y
      exact hP x hx

theorem risk_nn {n : ℕ} (P : Program Y G A n) (x : S) : 0 ≤ risk M id P x := by
  induction P generalizing x with
  | done => exact M.final_nn x
  | next g π Q ih =>
    exact mean_nonneg _ _ fun a => add_nonneg (M.gap_nn _ _ _ a) (mean_nonneg _ _ ih)

theorem grid_error (round : ℝ → ℝ) (δ : ℝ)
    (hr : ∀ r, r ≤ round r ∧ round r ≤ r + δ)
    {n : ℕ} (P : Program Y G A n) (x : S) :
    risk M id P x ≤ risk M round P x ∧
      risk M round P x ≤ risk M id P x + (n+1:ℝ)*δ := by
  induction P generalizing x with
  | done =>
    simpa [risk] using hr (M.finalGap x)
  | @next n g π Q ih =>
    let p := π (M.row n x)
    let u := risk M id Q
    let v := risk M round Q
    let d := (n+1:ℝ)*δ
    have hlo : stepCost M n g x p u ≤ stepCost M n g x p v :=
      mean_mono _ _ _ fun a _ => add_le_add_right
        (mean_mono _ _ _ fun z _ => (ih z).1) _
    have hhi : stepCost M n g x p v ≤ stepCost M n g x p u + d := by
      unfold stepCost
      rw [← mean_add]
      refine mean_mono _ _ _ fun a _ => ?_
      rw [add_assoc, ← mean_add]
      exact add_le_add_right (mean_mono _ _ _ fun z _ => (ih z).2) _
    have hround := hr (stepCost M n g x p v)
    refine ⟨hlo.trans hround.1, hround.2.trans ?_⟩
    change stepCost M n g x p v + δ ≤ stepCost M n g x p u + ((↑(n+1):ℝ)+1)*δ
    rw [Nat.cast_add,Nat.cast_one]
    unfold d at hhi
    linarith


-- Zero excess: one common tail support must serve all visible rows.
def viable : ℕ → (S → Prop) → Prop
  | 0, D => ∀ x, D x → M.stop x ∧ M.finalGap x = 0
  | n+1, D => ∃ (U : S → Prop), viable n U ∧ ∃ g, ∀ y, ∃ a, ∀ x, D x → M.row n x = y →
       M.allowed n g x a ∧ M.gap n g x a = 0 ∧ ∀ z, 0 < (M.move n g x a).weight z → U z

theorem zero_step (n : ℕ) (g : G) (x : S) (p : Law A)
    (v : S → ℝ) (hv : ∀ z, 0 ≤ v z) :
    stepCost M n g x p v = 0 ↔ ∀ a, 0 < p.weight a →
      M.gap n g x a = 0 ∧ ∀ z, 0 < (M.move n g x a).weight z → v z = 0 := by
  unfold stepCost
  rw [mean_zero _ _ (fun a => add_nonneg (M.gap_nn _ _ _ a) (mean_nonneg _ _ hv))]
  constructor
  · intro h a ha
    have hsum := h a ha
    have hnn := M.gap_nn n g x a
    have hv' := mean_nonneg (M.move n g x a) v hv
    refine ⟨by linarith, (mean_zero _ _ hv).mp ?_⟩
    linarith
  intro h a ha
  rw [(h a ha).1, (mean_zero _ _ hv).mpr (h a ha).2, zero_add]

theorem zero_viable (n : ℕ) (D : S → Prop) :
    viable M n D ↔
      ∃ P : Program Y G A n, ∀ x, D x → good M P x ∧ risk M id P x = 0 := by
  classical
  induction n generalizing D with
  | zero =>
    constructor
    · intro h
      exact ⟨.done,h⟩
    rintro ⟨P,h⟩
    cases P
    exact h
  | succ n ih =>
    constructor
    · rintro ⟨U,hU,g,hrow⟩
      obtain ⟨Q,hQ⟩ := (ih U).mp hU
      choose a ha using hrow
      refine ⟨.next g (fun y => point (a y)) Q, fun x hx => ?_⟩
      obtain ⟨hl,hg,hm⟩ := ha (M.row n x) x hx rfl
      have only (b : A) (h : 0 < (point (a (M.row n x))).weight b) :
          b = a (M.row n x) := by
          by_contra hne
          simp [point,hne] at h
      constructor
      · intro b hb
        rw [only b hb]
        exact ⟨hl,fun z hz => (hQ z (hm z hz)).1⟩
      apply (zero_step M n g x (point (a (M.row n x))) (risk M id Q) (risk_nn M Q)).mpr
      intro b hb
      rw [only b hb]
      exact ⟨hg,fun z hz => (hQ z (hm z hz)).2⟩
    rintro ⟨P,hP⟩
    cases P with
    | next g π Q =>
      let U := fun z => good M Q z ∧ risk M id Q z = 0
      refine ⟨U,(ih U).mpr ⟨Q,fun _ h => h⟩,g,fun y => ?_⟩
      obtain ⟨a,ha⟩ := supported (π y)
      refine ⟨a,fun x hx hy => ?_⟩
      subst y
      obtain ⟨hok,hz⟩ := hP x hx
      have hp := (zero_step M n g x (π (M.row n x)) (risk M id Q) (risk_nn M Q)).mp hz a ha
      exact ⟨(hok a ha).1,hp.1,fun z h => ⟨(hok a ha).2 z h, hp.2 z h⟩⟩

theorem zero_slice (n : ℕ) (D : S → Prop) :
    frontier M id n D (fun _ => 0) ↔ viable M n D := by
  rw [exact_profile, zero_viable]
  constructor <;> rintro ⟨P,hP⟩ <;>
    exact ⟨P,fun x hx => ⟨(hP x hx).1,(hP x hx).2.symm⟩⟩

variable {E : Type*}

def initial (ρ : E → Law S) (x : S) := ∃ e, 0 < (ρ e).weight x

theorem aggregate_profile (ρ : E → Law S) (eRisk : E → ℝ)
    (n : ℕ) (round : ℝ → ℝ) :
    (∃ v, frontier M round n (initial ρ) v ∧ ∀ e, mean (ρ e) v = eRisk e) ↔
    (∃ P : Program Y G A n, (∀ x, initial ρ x → good M P x) ∧
       ∀ e, mean (ρ e) (risk M round P) = eRisk e) := by
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨P,hP⟩ := (exact_profile M round n _ v).mp hv
    refine ⟨P,fun x hx => (hP x hx).1,fun e => ?_⟩
    rw [← he e]
    exact le_antisymm
      (mean_mono _ _ _ fun x hx => (hP x ⟨e,hx⟩).2.ge)
      (mean_mono _ _ _ fun x hx => (hP x ⟨e,hx⟩).2.le)
  rintro ⟨P,hp,he⟩
  exact ⟨risk M round P,(exact_profile M round n _ _).mpr
    ⟨P,fun x hx => ⟨hp x hx,rfl⟩⟩,he⟩

theorem aggregate_zero (ρ : E → Law S) (n : ℕ) :
    (∃ P : Program Y G A n, (∀ x, initial ρ x → good M P x) ∧
       ∀ e, mean (ρ e) (risk M id P) = 0) ↔ viable M n (initial ρ) := by
  rw [zero_viable]
  constructor
  · rintro ⟨P,hp,he⟩
    refine ⟨P,fun x hx => ⟨hp x hx, ?_⟩⟩
    obtain ⟨e,h⟩ := hx
    exact (mean_zero (ρ e) _ (risk_nn M P)).mp (he e) x h
  rintro ⟨P,hp⟩
  exact ⟨P,fun x hx => (hp x hx).1,fun e =>
    (mean_zero (ρ e) _ (risk_nn M P)).mpr fun x hx => (hp x ⟨e,hx⟩).2⟩

end SharedSuffix
#print axioms SharedSuffix.mean_nonneg
#print axioms SharedSuffix.mean_mono
#print axioms SharedSuffix.mean_add
#print axioms SharedSuffix.mean_zero
#print axioms SharedSuffix.supported
#print axioms SharedSuffix.step_congr
#print axioms SharedSuffix.exact_profile
#print axioms SharedSuffix.risk_nn
#print axioms SharedSuffix.grid_error
#print axioms SharedSuffix.zero_step
#print axioms SharedSuffix.zero_viable
#print axioms SharedSuffix.zero_slice
#print axioms SharedSuffix.aggregate_profile
#print axioms SharedSuffix.aggregate_zero

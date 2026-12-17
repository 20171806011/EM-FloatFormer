import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
Exact implementation by hitting bad two-track trajectories.
Public stage, no retained data except one of w(t) cells.
No regularity condition is imposed on the original machine.
-/
namespace Labelled

inductive Word (A : Type) : ℕ → Type
| nil : Word A 0
| snoc {t : ℕ} : Word A t → A → Word A (t+1)

variable {A : Type} {w : ℕ → ℕ}

structure World (A : Type) where
  f : ℕ → A → ℝ → ℝ
  nonneg : ∀ t a x, 0 ≤ x → 0 ≤ f t a x
  mono : ∀ t a, Monotone (f t a)
  short : ∀ t a x y, x ≤ y → f t a y - f t a x ≤ y-x

def value (P : World A) : {t : ℕ} → Word A t → ℝ
| _, .nil => 0
| _, .snoc (t := t) h a => P.f t a (value P h)

theorem value_zero (P : World A) : value P .nil = 0 := rfl

theorem value_ge (P : World A) {t : ℕ} (h : Word A t) : 0 ≤ value P h := by
  induction h with
  | nil => exact le_rfl
  | snoc h a ih => exact P.nonneg _ a _ ih

structure Machine (A : Type) (w : ℕ → ℕ) where
  start : Fin (w 0)
  step : ∀ t, Fin (w t) → A → Fin (w (t+1))

def run (M : Machine A w) : {t : ℕ} → Word A t → Fin (w t)
| _, .nil => M.start
| _, .snoc (t := t) h a => M.step t (run M h) a

def Solves (P : World A) (w : ℕ → ℕ) (T : ℕ) (e : ℝ) : Prop :=
  ∃ (M : Machine A w) (out : Fin (w T) → ℝ),
    ∀ h : Word A T, |value P h - out (run M h)| ≤ e

def fiber (P : World A) (M : Machine A w) {t : ℕ} (q : Fin (w t)) : Set ℝ :=
  {x | ∃ h : Word A t, run M h = q ∧ value P h = x}

noncomputable def left (P : World A) (M : Machine A w) (t : ℕ) (q : Fin (w t)) : ℝ :=
  sInf (fiber P M (t := t) q)

theorem fiber_ge (P : World A) (M : Machine A w) (t : ℕ) (q : Fin (w t))
    (x : ℝ) (hx : x ∈ fiber P M (t := t) q) : 0 ≤ x := by
  obtain ⟨h,_,rfl⟩ := hx
  exact value_ge P h

theorem fiber_bdd (P : World A) (M : Machine A w) (t : ℕ) (q : Fin (w t)) :
    BddBelow (fiber P M (t := t) q) := ⟨0, fun x hx => fiber_ge P M t q x hx⟩

theorem left_le (P : World A) (M : Machine A w) {t : ℕ} (h : Word A t) :
    left P M t (run M h) ≤ value P h :=
  csInf_le (fiber_bdd P M _ _) ⟨h,rfl,rfl⟩

theorem left_ge (P : World A) (M : Machine A w) (t : ℕ) (q : Fin (w t)) :
    0 ≤ left P M t q := Real.sInf_nonneg (fiber_ge P M t q)

/-- The lower endpoint need not itself be reachable. -/
theorem pass_inf (P : World A) (M : Machine A w) {t : ℕ} (h : Word A t) (a : A) :
    left P M (t+1) (run M (.snoc h a)) ≤ P.f t a (left P M t (run M h)) := by
  let q := run M h
  let l := left P M t q
  let b := left P M (t+1) (M.step t q a)
  change b ≤ P.f t a l
  by_contra! hn
  have hlt : sInf (fiber P M (t := t) q) < l + (b - P.f t a l) :=
    lt_add_of_pos_right _ (sub_pos.mpr hn)
  have ne : (fiber P M (t := t) q).Nonempty := ⟨_,h,rfl,rfl⟩
  obtain ⟨x,hx,hxx⟩ := exists_lt_of_csInf_lt ne hlt
  have hlx : l ≤ x := csInf_le (fiber_bdd P M t q) hx
  have hb : b ≤ P.f t a x := by
    obtain ⟨k,kq,rfl⟩ := hx
    have hls := left_le P M (.snoc k a)
    rw [run, value, kq] at hls
    exact hls
  linarith [P.short t a l x hlx]

theorem terminal_span (P : World A) (M : Machine A w) {T : ℕ}
    (out : Fin (w T) → ℝ) {e : ℝ}
    (ok : ∀ h : Word A T, |value P h - out (run M h)| ≤ e) (h : Word A T) :
    value P h - left P M T (run M h) ≤ 2 * e := by
  have hl : out (run M h) - e ≤ left P M T (run M h) := by
    refine le_csInf ⟨_,h,rfl,rfl⟩ ?_
    intro x hx
    obtain ⟨k,kq,rfl⟩ := hx
    rw [← kq]
    linarith [(abs_le.mp (ok k)).1]
  linarith [(abs_le.mp (ok h)).2]

structure Grid (w : ℕ → ℕ) where
  mark : ∀ t, Fin (w t) → ℝ
  nonneg : ∀ t q, 0 ≤ mark t q
  zero : ∀ t, ∃ q, mark t q = 0

def Zeros (P : World A) : Prop := ∀ t, ∃ h : Word A t, value P h = 0

noncomputable def extracted (P : World A) (M : Machine A w) (z : Zeros P) : Grid w where
  mark := left P M
  nonneg := left_ge P M
  zero := by
    intro t
    obtain ⟨h,hz⟩ := z t
    exact ⟨run M h, le_antisymm ((left_le P M h).trans hz.le) (left_ge P M t _)⟩

/-- Evasive means no marker lies in (x', f(x)] at any step. -/
inductive Evasive (P : World A) (G : Grid w) : {t : ℕ} → Word A t → ℝ → Prop
| nil : Evasive P G .nil 0
| step {t : ℕ} {h : Word A t} {x y : ℝ} (a : A)
    (old : Evasive P G h x) (down : y ≤ P.f t a x)
    (miss : ∀ q, G.mark (t+1) q ≤ P.f t a x → G.mark (t+1) q ≤ y) :
    Evasive P G (.snoc h a) y

def Blocks (P : World A) (G : Grid w) (T : ℕ) (e : ℝ) : Prop :=
  ∀ (h : Word A T) x, Evasive P G h x → value P h - x ≤ 2*e

theorem extract_bound (P : World A) (M : Machine A w) (z : Zeros P)
    {t : ℕ} {h : Word A t} {x : ℝ} (ev : Evasive P (extracted P M z) h x) :
    left P M t (run M h) ≤ x := by
  induction ev with
  | nil => exact left_le P M .nil
  | step a _ _ miss ih =>
    exact miss _ ((pass_inf P M _ a).trans (P.mono _ a ih))

theorem extract_blocks (P : World A) (M : Machine A w) (z : Zeros P)
    {T : ℕ} (out : Fin (w T) → ℝ) {e : ℝ}
    (ok : ∀ h : Word A T, |value P h - out (run M h)| ≤ e) :
    Blocks P (extracted P M z) T e := by
  intro h x ev
  linarith [terminal_span P M out ok h, extract_bound P M z ev]

theorem best_exists (G : Grid w) (t : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ q, G.mark t q ≤ x ∧ ∀ j, G.mark t j ≤ x → G.mark t j ≤ G.mark t q := by
  classical
  let s := Finset.univ.filter fun i => G.mark t i ≤ x
  obtain ⟨i,hi⟩ := G.zero t
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.le.trans hx⟩⟩
  obtain ⟨q,hq,hmax⟩ := s.exists_max_image (G.mark t) hs
  exact ⟨q,(Finset.mem_filter.mp hq).2,fun j hj =>
    hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩

noncomputable def compiled (P : World A) (G : Grid w) : Machine A w where
  start := Classical.choose (G.zero 0)
  step t q a := Classical.choose (best_exists G (t+1) (P.f t a (G.mark t q))
    (P.nonneg t a _ (G.nonneg t q)))

theorem compiled_path (P : World A) (G : Grid w) {t : ℕ} (h : Word A t) :
    Evasive P G h (G.mark t (run (compiled P G) h)) := by
  induction h with
  | nil =>
    change Evasive P G .nil (G.mark 0 (Classical.choose (G.zero 0)))
    rw [Classical.choose_spec (G.zero 0)]
    exact .nil
  | @snoc t h a ih =>
    let q := run (compiled P G) h
    have s := Classical.choose_spec (best_exists G (t+1) (P.f t a (G.mark t q))
      (P.nonneg t a _ (G.nonneg t q)))
    exact .step a ih s.1 s.2

theorem evasive_le (P : World A) (G : Grid w) {t : ℕ} {h : Word A t}
    {x : ℝ} (ev : Evasive P G h x) : x ≤ value P h := by
  induction ev with
  | nil => exact le_rfl
  | step a _ down _ ih => exact down.trans (P.mono _ a ih)

theorem compile_ok (P : World A) (G : Grid w) {T : ℕ} {e : ℝ} (ok : Blocks P G T e)
    (h : Word A T) : |value P h - (G.mark T (run (compiled P G) h) + e)| ≤ e := by
  have ev := compiled_path P G h
  have hl := evasive_le P G ev
  have hu := ok h _ ev
  rw [abs_le]
  constructor <;> linarith

/-- Equivalence for any prescribed vector of widths, arbitrary real input symbols,
    deterministic terminal decisions and no regularity imposed on encoders. -/
theorem exact_hitting (P : World A) (w : ℕ → ℕ) (z : Zeros P) (T : ℕ) (e : ℝ) :
    Solves P w T e ↔ ∃ G : Grid w, Blocks P G T e := by
  constructor
  · rintro ⟨M,out,ok⟩
    exact ⟨extracted P M z, extract_blocks P M z out ok⟩
  · rintro ⟨G,ok⟩
    exact ⟨compiled P G, fun q => G.mark T q + e, compile_ok P G ok⟩

/-- Right discontinuity destroys the infimum pass: every positive point can
    require action one while its infimum requires zero. -/
theorem jump_fails (c : ℝ) (hc : 0 < c) :
    ∃ x : ℝ, 0 < x ∧ x < c ∧ x ≤ 1 ∧
      (if x > 0 then (1:ℝ) else 0) ≠ (if (0:ℝ) > 0 then (1:ℝ) else 0) := by
  let x := min (c/2) 1
  have hx : 0 < x := lt_min (by linarith) (by norm_num)
  exact ⟨x,hx,lt_of_le_of_lt (min_le_left _ _) (by linarith),min_le_right _ _,
    by rw [ite_eq_left hx,ite_eq_right (lt_irrefl _)]; norm_num⟩

/-- On a chain of integer ranks one big drop is exactly a string of
    predecessor edges whose source ranks are all unmarked. -/
theorem predecessor_edges (S : Set ℕ) (u v : ℕ) :
    (∀ q ∈ S, q ≤ u → q ≤ v) ↔ (∀ i : ℕ, v ≤ i → i < u → i+1 ∉ S) := by
  constructor
  · intro h i hlo hhi hm
    have := h (i+1) hm hhi
    omega
  · intro h q hq hu
    by_contra! hv
    exact h (q-1) (by omega) (by omega) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ q)])

#print axioms value_zero
#print axioms value_ge
#print axioms fiber_ge
#print axioms fiber_bdd
#print axioms left_le
#print axioms left_ge
#print axioms pass_inf
#print axioms terminal_span
#print axioms extract_bound
#print axioms extract_blocks
#print axioms best_exists
#print axioms compiled_path
#print axioms evasive_le
#print axioms compile_ok
#print axioms exact_hitting
#print axioms jump_fails
#print axioms predecessor_edges

end Labelled

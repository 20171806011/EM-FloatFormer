import Ceiling
namespace Probe
open TapeGap Weave Dimension
noncomputable section
variable {U R : Type} {m j n g d r L : ℕ} {F : Word → Bool}

/-- Only the mask law is varied, not the core, storage, or mandatory queue operation. -/
def feasible (e : Core U m F) (d T r : ℕ) :=
  ∃ R : Type, ∃ _ : Fintype R, ∃ μ : Law R, ∃ f : R → Mask d,
    (∀ x, (f x).card≤r) ∧ 99/100 < mass μ (T*d) (win e f T)

def outside (e : Core U m F) (head : Fin d) (T r : ℕ) :=
  ∃ R : Type, ∃ _ : Fintype R, ∃ μ : Law R, ∃ f : R → Mask d,
    (∀ x, ((f x).erase head).card≤r) ∧ 99/100 < mass μ (T*d) (win e f T)

theorem shortfall [Fintype R] (e : Core U m F) (w : Witness e j) (u : m≤j)
    (span : j≤n*831) (μ : Law R) (f : R → Mask d)
    (cap : ∀ x, (f x).card≤r) (short : r<d) :
    mass μ ((j+n)*d) (win e f (j+n))<1979/2000 := by
  have q : j*d≤n*d*831 := by
    rw [Nat.mul_right_comm n d]
    exact Nat.mul_le_mul_right d span
  exact lt_of_le_of_lt (binomial_bound μ f e w u n cap short) (uniform_bound μ f q)

theorem needed (e : Core U m F) (w : Witness e j) (u : m≤j)
    (span : j≤n*831) (ok : feasible e d (j+n) r) : d≤r := by
  obtain ⟨R,_,μ,f,cap,won⟩ := ok
  by_contra! short
  exact (not_lt_of_ge (by norm_num : (1979:ℝ)/2000≤99/100))
    (won.trans (shortfall e w u span μ f cap short))

theorem remote_needed (e : Core U m F) (w : Witness e j) (u : m≤j)
    (span : j≤n*831) {head : Fin d} (ok : outside e head (j+n) r) : d-1≤r := by
  obtain ⟨R,_,μ,f,cap,won⟩ := ok
  have plus (x : R) : (f x).card≤r+1 := by
    by_cases c : head∈f x
    · have t := cap x
      rw [Finset.card_erase_of_mem c] at t
      omega
    · have t := cap x
      rw [Finset.erase_eq_of_notMem c] at t
      omega
  have b := needed e w u span (d:=d) (r:=r+1) ⟨R,inferInstance,μ,f,plus,won⟩
  omega

def allOrNone (d : ℕ) (b : Bool) : Mask d := if b then Finset.univ else ∅

theorem entire (e : Core U m F) (d : ℕ) :
    checkStep e (allOrNone d)=alarm e.D e.A := by
  funext b z a
  cases z with
  | none => rfl
  | some v =>
    have test : touches e.A v (allOrNone d b) ↔ b=true ∧ awake e.A v := by
      cases b <;> simp [touches,allOrNone,awake]
    by_cases q : b=true ∧ awake e.A v
    · have seen := test.mpr q
      obtain ⟨rfl,lit⟩ := q
      simp [checkStep,alarm,seen,lit]
    · have missed := mt test.mp q
      simp [checkStep,alarm,missed,q]

theorem broadcast (e : Core U m F) (safe : Guard e g) (pos : 0<d) (tail : 0<n)
    (span : n*760≤g) :
    ∃ μ : Law Bool, 99/100 < mass μ ((m+g+n)*d) (win e (allOrNone d) (m+g+n)) := by
  obtain ⟨p,lo,hi,ok⟩ := high e safe pos tail span
  refine ⟨law p lo hi,?_⟩
  rw [win,entire]
  exact ok

theorem full_ok (e : Core U m F) (safe : Guard e g) (pos : 0<d) (tail : 0<n)
    (span : n*760≤g) (room : d≤r) : feasible e d (m+g+n) r := by
  obtain ⟨μ,q⟩ := broadcast e safe pos tail span
  refine ⟨Bool,inferInstance,μ,allOrNone d,?_,q⟩
  intro x
  cases x <;> simp [allOrNone,room]

theorem remote_ok (e : Core U m F) (safe : Guard e g) (head : Fin d) (tail : 0<n)
    (span : n*760≤g) (room : d-1≤r) : outside e head (m+g+n) r := by
  obtain ⟨μ,q⟩ := broadcast e safe (Nat.zero_lt_of_lt head.isLt) tail span
  refine ⟨Bool,inferInstance,μ,allOrNone d,?_,q⟩
  intro x
  cases x with
  | false => simp [allOrNone]
  | true =>
    rw [Finset.card_erase_of_mem (by simp [allOrNone])]
    simpa [allOrNone] using room

theorem sharp (h : Layout m L) (f : Colors m L) (dpos : 0<d)
    (upper : m+L≤n*831) (lower : (n+1)*760≤L-1) :
    feasible (ring h f) d (m+L+n) r ↔ d≤r := by
  have room := h.room
  refine ⟨needed _ (on_ring h f) (by omega) upper,?_⟩
  intro cap
  rw [show m+L+n=m+(L-1)+(n+1) by omega]
  exact full_ok _ (ring_guard h f) dpos (by omega) lower cap

theorem sharp_remote (h : Layout m L) (f : Colors m L) (head : Fin d)
    (upper : m+L≤n*831) (lower : (n+1)*760≤L-1) :
    outside (ring h f) head (m+L+n) r ↔ d-1≤r := by
  have room := h.room
  refine ⟨remote_needed _ (on_ring h f) (by omega) upper,?_⟩
  intro cap
  rw [show m+L+n=m+(L-1)+(n+1) by omega]
  exact remote_ok _ (ring_guard h f) head (by omega) lower cap

def fixed (M : ℕ) (p : 11637≤M) := ring (layout M p) (color 7 1661 M)

theorem for_blocks {M : ℕ} (p : 11637≤M) (dpos : 0<d) (r : ℕ) :
    (feasible (fixed M p) d (horizon M) r ↔ d≤r) ∧
    (outside (fixed M p) ⟨0,dpos⟩ (horizon M) r ↔ d-1≤r) := by
  unfold horizon fixed
  exact ⟨sharp _ _ dpos (by omega) (by omega),sharp_remote _ _ _ (by omega) (by omega)⟩

theorem first_example (dpos : 0<d) (r : ℕ) :
    (feasible (fixed 184698 (by decide)) d 307152784 r ↔ d≤r) ∧
    (outside (fixed 184698 (by decide)) ⟨0,dpos⟩ 307152784 r ↔ d-1≤r) :=
  for_blocks (by decide) dpos r

theorem second_example (dpos : 0<d) (r : ℕ) :
    (feasible (fixed 92349 (by decide)) d 153576397 r ↔ d≤r) ∧
    (outside (fixed 92349 (by decide)) ⟨0,dpos⟩ 153576397 r ↔ d-1≤r) :=
  for_blocks (by decide) dpos r

#print axioms shortfall
#print axioms needed
#print axioms remote_needed
#print axioms entire
#print axioms broadcast
#print axioms full_ok
#print axioms remote_ok
#print axioms sharp
#print axioms sharp_remote
#print axioms for_blocks
#print axioms first_example
#print axioms second_example
end
end Probe

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic

/-!
Finite labelled loading, one update per input. The cursor t counts already
consumed letters. Period zero denotes fully public time (n % 0 = n).
An element of B can be an entire terminal probe/decoder policy.
-/
namespace PhaseCost

structure Machine (A B M : Type) where
  start : M
  write : ℕ → M → A → M
  out : M → B

variable {A B M : Type}

def run (m : Machine A B M) (p : ℕ) (x : ℕ → A) : ℕ → M
  | 0 => m.start
  | t+1 => m.write ((t+1) % p) (run m p x t) (x t)

def Fits (test : (ℕ → A) → B → Prop) (T p W : ℕ) : Prop :=
  ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ W ∧
    ∃ m : Machine A B M, ∀ x, test x (m.out (run m p x T))

def Optimal (test : (ℕ → A) → B → Prop) (T p W : ℕ) : Prop :=
  Fits test T p W ∧ ∀ w, Fits test T p w → W ≤ w

def slots (T p : ℕ) := (T-1) / p + 1

def previous (p r : ℕ) := (r + (p-1)) % p

def tick (p q r : ℕ) := p*q + previous p r + 1

theorem previous_phase {p : ℕ} (hp : 0 < p) (t : ℕ) :
    previous p ((t+1) % p) = t % p := by
  unfold previous
  rw [Nat.mod_add_mod, show t + 1 + (p-1) = t+p by omega, Nat.add_mod_right]

theorem tick_exact {p : ℕ} (hp : 0 < p) (t : ℕ) :
    tick p (t / p) ((t+1) % p) = t+1 := by
  unfold tick
  rw [previous_phase hp, Nat.div_add_mod]

theorem before_last {T p t : ℕ} (ht : t < T) : t / p < slots T p :=
  Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : t ≤ T-1))

theorem slot_small {T p : ℕ} (hT : 0 < T) (h : T ≤ p) : slots T p = 1 := by
  unfold slots
  rw [Nat.div_eq_of_lt (by omega : T-1 < p)]

theorem slots_ceiling {T p : ℕ} (hT : 0 < T) (hp : 0 < p) :
    T ≤ p * slots T p ∧ p * slots T p < T + p := by
  have h := Nat.div_add_mod (T-1) p
  have h' := Nat.mod_lt (T-1) hp
  unfold slots
  rw [Nat.mul_add, Nat.mul_one]
  omega

def counter (p : ℕ) {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨(t/p)%k, Nat.mod_lt _ hk⟩

def advance {k : ℕ} (hk : 0 < k) (q : Fin k) (r : ℕ) : Fin k :=
  ⟨(q.val + if r = 0 then 1 else 0) % k, Nat.mod_lt _ hk⟩

theorem advance_ok {p k : ℕ} (hk : 0 < k) (t : ℕ) :
    advance hk (counter p hk t) ((t+1)%p) = counter p hk (t+1) := by
  apply Fin.ext
  simp only [advance, counter, Nat.mod_add_mod, Nat.succ_div, Nat.dvd_iff_mod_eq_zero]

/-- This actual single write has no T input, date input or final flush. -/
def compile (m : Machine A B M) (p d : ℕ) {k : ℕ} (hk : 0 < k) :
    Machine A B (Fin k × M) where
  start := (counter p hk 0, m.start)
  write r z a := (advance hk z.1 r, m.write ((tick p z.1.val r) % d) z.2 a)
  out z := m.out z.2

def Tags (T p d k : ℕ) : Prop :=
  ∀ t, t < T → tick p ((t/p)%k) ((t+1)%p) % d = (t+1) % d

theorem run_compile {T p d k : ℕ} (hk : 0 < k) (tag : Tags T p d k)
    (m : Machine A B M) (x : ℕ → A) (t : ℕ) (ht : t ≤ T) :
    run (compile m p d hk) p x t = (counter p hk t, run m d x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih (by omega)]
    change (advance hk (counter p hk t) ((t+1)%p),
      m.write (tick p ((t/p)%k) ((t+1)%p) % d) (run m d x t) (x t)) = _
    rw [advance_ok, tag t ht]
    rfl

variable {test : (ℕ → A) → B → Prop} {T p d k W : ℕ}

theorem compile_cost (hk : 0 < k) (tag : Tags T p d k) (h : Fits test T d W) :
    Fits test T p (k*W) := by
  obtain ⟨M, hM, card, m, ok⟩ := h
  let _ : Fintype M := hM
  refine ⟨Fin k × M, inferInstance, ?_, compile m p d hk, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ card
  · intro x
    rw [run_compile hk tag m x T le_rfl]
    exact ok x

theorem public_to_phase (hp : 0 < p) (h : Fits test T 0 W) :
    Fits test T p (slots T p * W) := by
  apply compile_cost (k:=slots T p) (Nat.succ_pos _) _ h
  intro t ht
  rw [Nat.mod_eq_of_lt (before_last (p:=p) ht), tick_exact hp]

theorem period_tags (hp : 0 < p) (div : d ∣ p*k) : Tags T p d k := by
  intro t _
  have eq := (Nat.mod_modEq (t/p) k).mul_left' p
  have e := ((eq.add_right (previous p ((t+1)%p))).add_right 1).of_dvd div
  change tick p ((t/p)%k) ((t+1)%p) % d = tick p (t/p) ((t+1)%p) % d at e
  rwa [tick_exact hp] at e

theorem periodic_to_phase (hp : 0 < p) (hk : 0 < k) (div : d ∣ p*k)
    (h : Fits test T d W) : Fits test T p (k*W) := by
  exact compile_cost hk (period_tags hp div) h

theorem to_autonomous (hp : 0 < p) (h : Fits test T p W) :
    Fits test T 1 (p*W) :=
  periodic_to_phase (by decide) hp (by simp) h

theorem gcd_period (p d : ℕ) : d ∣ p * (d / Nat.gcd p d) := by
  have hg := Nat.gcd_dvd_right p d
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left p d
  refine ⟨a, ?_⟩
  calc
    _ = (Nat.gcd p d * a) * (d / Nat.gcd p d) := congrArg (· * _) ha
    _ = (d / Nat.gcd p d * Nat.gcd p d) * a := by ac_rfl
    _ = _ := by rw [Nat.div_mul_cancel hg]

theorem gcd_cost (hp : 0 < p) (hd : 0 < d) (h : Fits test T d W) :
    Fits test T p ((d / Nat.gcd p d) * W) := by
  have hg := Nat.gcd_dvd_right p d
  have hk := Nat.div_pos (Nat.le_of_dvd hd hg) (Nat.gcd_pos_of_pos_right p hd)
  exact periodic_to_phase hp hk (gcd_period p d) h

theorem refinement (hp : 0 < p) (div : d ∣ p) (h : Fits test T d W) :
    Fits test T p W := by
  simpa using periodic_to_phase hp (k:=1) (by decide) (by simpa using div) h

def expose (m : Machine A B M) (p : ℕ) : Machine A B M :=
  { m with write := fun t => m.write (t%p) }

theorem run_expose (m : Machine A B M) (x : ℕ → A) (t p : ℕ) :
    run (expose m p) 0 x t = run m p x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, Nat.mod_zero]; rfl

theorem to_public (h : Fits test T p W) : Fits test T 0 W := by
  obtain ⟨M, hM, card, m, ok⟩ := h
  refine ⟨M, hM, card, expose m p, ?_⟩
  intro x
  rw [run_expose]
  exact ok x

theorem finite_sandwich {P U : ℕ} (hp : 0 < p)
    (pub : Optimal test T 0 P) (aut : Optimal test T 1 U)
    (phase : Optimal test T p W) :
    P ≤ W ∧ U ≤ p*W ∧ W ≤ slots T p * P ∧ W ≤ U :=
  ⟨pub.2 _ (to_public phase.1), aut.2 _ (to_autonomous hp phase.1),
   phase.2 _ (public_to_phase hp pub.1), phase.2 _ (refinement hp (one_dvd _) aut.1)⟩

theorem fully_public_iff (hT : 0 < T) (hle : T ≤ p) :
    Fits test T p W ↔ Fits test T 0 W := by
  refine ⟨to_public, fun h => ?_⟩
  simpa [slot_small hT hle] using public_to_phase (hT.trans_le hle) h

def Late (test : (ℕ → A) → B → Prop) (T p W : ℕ) : Prop :=
  ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ W ∧
    ∃ (m : Machine A B M) (read : ℕ → M → B),
       ∀ x, test x (read (T%p) (run m 1 x T))

theorem terminal_only : Late test T p W ↔ Fits test T 1 W := by
  constructor
  · rintro ⟨M, hM, card, m, read, ok⟩
    refine ⟨M, hM, card, {m with out := read (T%p)}, ?_⟩
    intro x
    have eq : ∀ t, run {m with out := read (T%p)} 1 x t = run m 1 x t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [run, ih]; rfl
    rw [eq]
    exact ok x
  · rintro ⟨M, hM, card, m, ok⟩
    exact ⟨M, hM, card, m, fun _ => m.out, ok⟩

/-- Exact state cost for a separate device that emits a requested time tag
on every write, including the last one.  It has no letter dependence. -/
def needed (T p d : ℕ) : ℕ :=
  if d = 0 then slots T p else min (slots T p) (d / Nat.gcd p d)

def Converts (T p d W : ℕ) : Prop :=
  ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ W ∧
    ∃ (state : ℕ → M) (next : M → ℕ → M) (emit : M → ℕ → ℕ),
      ∀ t, t < T → state (t+1) = next (state t) ((t+1)%p) ∧
        emit (state t) ((t+1)%p) = (t+1)%d

theorem needed_le_slots (T p d : ℕ) : needed T p d ≤ slots T p := by
  unfold needed
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem converter_tags (hp : 0 < p) :
    0 < needed T p d ∧ Tags T p d (needed T p d) := by
  by_cases bound : needed T p d = slots T p
  · rw [bound]
    refine ⟨Nat.succ_pos _, ?_⟩
    intro t ht
    rw [Nat.mod_eq_of_lt (before_last (p:=p) ht), tick_exact hp]
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => bound (by simp [needed, h])
  have hd' := Nat.ne_of_gt hd
  have eq : needed T p d = d / Nat.gcd p d := by
    simp only [needed, ite_eq_right hd'] at bound ⊢
    exact min_eq_right (le_of_not_ge fun h => bound (min_eq_left h))
  rw [eq]
  refine ⟨Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right p d))
    (Nat.gcd_pos_of_pos_right p hd), ?_⟩
  exact period_tags hp (gcd_period p d)

theorem distinct_visits (hT : 0 < T) (hp : 0 < p)
    (z : ℕ → M) (emit : M → ℕ → ℕ)
    (ok : ∀ t, t < T → emit (z t) ((t+1)%p) = (t+1)%d) :
    Function.Injective (fun i : Fin (needed T p d) => z (p*i.val)) := by
  have visits (i : Fin (needed T p d)) :
      emit (z (p*i.val)) (1%p) = (p*i.val+1)%d := by
    have hi : i.val ≤ (T-1)/p := Nat.le_of_lt_succ
      (lt_of_lt_of_le i.isLt (needed_le_slots T p d))
    have lt : p*i.val < T := by
      have a := (Nat.mul_le_mul_left p hi).trans (Nat.mul_div_le (T-1) p)
      omega
    have tag : (p*i.val+1)%p = 1%p := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    exact tag ▸ ok (p*i.val) lt
  intro i j h
  change z (p*i.val) = z (p*j.val) at h
  have e : p*i.val+1 ≡ p*j.val+1 [MOD d] := by
    change (p*i.val+1)%d = (p*j.val+1)%d
    rw [← visits, ← visits, h]
  have f := Nat.ModEq.add_right_cancel' 1 e
  apply Fin.ext
  by_cases hd : d = 0
  · apply Nat.mul_left_cancel hp
    simpa [Nat.ModEq, hd] using f
  · have reduced := f.cancel_left_div_gcd (Nat.pos_of_ne_zero hd)
    rw [Nat.gcd_comm] at reduced
    have le : needed T p d ≤ d / Nat.gcd p d := by
      simp only [needed, ite_eq_right hd]
      exact min_le_right _ _
    exact reduced.eq_of_lt_of_lt (i.isLt.trans_le le) (j.isLt.trans_le le)

theorem exact_converter (hT : 0 < T) (hp : 0 < p) :
    Converts T p d W ↔ needed T p d ≤ W := by
  constructor
  · rintro ⟨M, hM, card, z, _, emit, ok⟩
    have inj := distinct_visits hT hp z emit (fun t ht => (ok t ht).2)
    have lower := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at lower
    exact lower.trans card
  · intro hw
    obtain ⟨hk, tag⟩ := converter_tags (T:=T) (d:=d) hp
    refine ⟨Fin (needed T p d), inferInstance, by simpa using hw, counter p hk,
      advance hk, fun q r => tick p q.val r % d, ?_⟩
    intro t ht
    exact ⟨(advance_ok (p:=p) hk t).symm, tag t ht⟩

theorem optimal_compiler (hp : 0 < p) (h : Fits test T d W) :
    Fits test T p (needed T p d * W) :=
  compile_cost (converter_tags hp).1 (converter_tags hp).2 h

#print axioms needed_le_slots
#print axioms gcd_period
#print axioms converter_tags
#print axioms distinct_visits
#print axioms exact_converter
#print axioms optimal_compiler
#print axioms previous_phase
#print axioms tick_exact
#print axioms before_last
#print axioms slot_small
#print axioms slots_ceiling
#print axioms advance_ok
#print axioms run_compile
#print axioms compile_cost
#print axioms public_to_phase
#print axioms period_tags
#print axioms periodic_to_phase
#print axioms to_autonomous
#print axioms gcd_cost
#print axioms refinement
#print axioms run_expose
#print axioms to_public
#print axioms finite_sandwich
#print axioms fully_public_iff
#print axioms terminal_only
end PhaseCost

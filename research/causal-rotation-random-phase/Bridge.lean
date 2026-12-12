import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq

/-! Free external seed, fresh private values (not their positions),
and a terminal policy.  The criterion may inspect the entire coupled outcome
map, so in particular it may prescribe probabilities under any *fixed* law.
We do not assume a machine has access to its criterion or to the tape. -/
namespace RandomPhase

abbrev Tag := ℕ → ℕ
def phase (p : ℕ) : Tag := fun i => (i+1)%p
def pub : Tag := fun i => i+1
def aut : Tag := fun _ => 0
def slots (T p : ℕ) := (T-1)/p+1

structure Rows (A S C B M : Type) where
  start : S → C → M
  put : ℕ → S → M → A → C → M
  stop : S → M → B

variable {A S C B M : Type} {T p k N U W P K H : ℕ} {e d : Tag}

def run (r : Rows A S C B M) (e : Tag) (x : ℕ → A) (s : S) (c : ℕ → C) : ℕ → M
  | 0 => r.start s (c 0)
  | i+1 => r.put (e i) s (run r e x s c i) (x i) (c (i+1))

abbrev Criterion (A S C B : Type) :=
  ((ℕ → A) → S → (ℕ → C) → B) → Prop

def result (r : Rows A S C B M) (e : Tag) (T : ℕ) :=
  fun x s c => r.stop s (run r e x s c T)

def fits (G : Criterion A S C B) (T : ℕ) (e : Tag) (w : ℕ) :=
  ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ w ∧
    ∃ r : Rows A S C B M, G (result r e T)

def opt (G : Criterion A S C B) (T : ℕ) (e : Tag) (w : ℕ) :=
  fits G T e w ∧ ∀ v, fits G T e v → w ≤ v

structure Trans (T : ℕ) (e d : Tag) (k : ℕ) where
  path : ℕ → Fin k
  row : ℕ → Fin k → ℕ × Fin k
  sound : ∀ i, i < T → row (e i) (path i) = (d i, path (i+1))

def attach (u : Trans T e d k) (r : Rows A S C B M) :
    Rows A S C B (Fin k × M) where
  start s v := (u.path 0, r.start s v)
  put a s z x v :=
    let t := u.row a z.1
    (t.2, r.put t.1 s z.2 x v)
  stop s z := r.stop s z.2

theorem same_path (u : Trans T e d k) (r : Rows A S C B M)
    (x : ℕ → A) (s : S) (c : ℕ → C) (i : ℕ) (hi : i ≤ T) :
    run (attach u r) e x s c i = (u.path i, run r d x s c i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, run, ih (by omega)]
    simp only [attach, u.sound i hi]

theorem same_result (u : Trans T e d k) (r : Rows A S C B M) :
    result (attach u r) e T = result r d T := by
  funext x s c
  unfold result
  rw [same_path u r x s c T le_rfl]
  rfl

variable {G : Criterion A S C B}

theorem transport (u : Trans T e d k) (h : fits G T d W) : fits G T e (k*W) := by
  obtain ⟨M, inst, bound, r, ok⟩ := h
  let _ : Fintype M := inst
  refine ⟨Fin k × M, inferInstance, ?_, attach u r, (same_result u r).symm ▸ ok⟩
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ bound

theorem relabel (f : ℕ → ℕ) (hf : ∀ i, i < T → f (e i) = d i)
    (h : fits G T d W) : fits G T e W := by
  let u : Trans T e d 1 := ⟨fun _ => 0, fun a _ => (f a, 0),
    fun i hi => Prod.ext (hf i hi) rfl⟩
  simpa using transport u h

theorem hide (h : fits G T aut U) : fits G T e U :=
  relabel (fun _ => 0) (fun _ _ => rfl) h

theorem reveal (h : fits G T e W) : fits G T pub W :=
  relabel (fun j => e (j-1)) (fun _ _ => rfl) h

def modCursor (hk : 0 < k) (j : ℕ) : Fin k := ⟨j%k, Nat.mod_lt _ hk⟩

def generate (ht : 0 < T) (hp : 0 < p) : Trans T aut (phase p) (min p T) where
  path := modCursor (by omega)
  row _ z := ((z.val+1)%p, modCursor (by omega) (z.val+1))
  sound i hi := by
    apply Prod.ext
    · change (i % (min p T) + 1) % p = (i+1) % p
      rcases le_total p T with h|h
      · rw [min_eq_left h, Nat.mod_add_mod]
      · rw [min_eq_right h, Nat.mod_eq_of_lt hi]
    · apply Fin.ext
      exact Nat.mod_add_mod _ _ _

def quotient (hp : 0 < p) : Trans T (phase p) pub (slots T p) where
  path i := modCursor (Nat.succ_pos _) (i/p)
  row a z := (p*z.val + (a+(p-1))%p + 1,
      modCursor (Nat.succ_pos _) (z.val + if a = 0 then 1 else 0))
  sound i hi := by
    have small : i/p < slots T p :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i ≤ T-1))
    apply Prod.ext
    · change p*((i/p) % slots T p) + ((i+1)%p+(p-1))%p + 1 = i+1
      rw [Nat.mod_eq_of_lt small, Nat.mod_add_mod, show i+1+(p-1) = i+p by omega,
        Nat.add_mod_right, Nat.div_add_mod]
    · apply Fin.ext
      simp only [modCursor, phase, Nat.mod_add_mod, Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
      rfl

theorem finite (ht : 0 < T) (hp : 0 < p)
    (pe : opt G T pub P) (au : opt G T aut U) (ph : opt G T (phase p) W) :
    P ≤ W ∧ W ≤ U ∧ U ≤ min p T * W ∧ W ≤ slots T p * P :=
  ⟨pe.2 _ (reveal ph.1), ph.2 _ (hide au.1), au.2 _ (transport (generate ht hp) ph.1),
   ph.2 _ (transport (quotient hp) pe.1)⟩

theorem bill (ht : 0 < T) (_hp : 0 < p) : min p T * slots T p ≤ 2*T := by
  rcases le_total p T with h|h
  · rw [min_eq_left h, slots, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (T-1) p
    omega
  · rw [min_eq_right h, slots, Nat.div_eq_of_lt (by omega : T-1 < p)]
    omega

theorem rates (ht : 0 < T) (hp : 0 < p)
    (pe : opt G T pub P) (au : opt G T aut U) (ph : opt G T (phase p) W)
    (lo : T^4 ≤ H*U) (up : P ≤ K*T^3) :
    slots T p * T^3 ≤ (2*H)*W ∧ W ≤ K*(slots T p * T^3) ∧
    slots T p * P ≤ (K*(2*H))*W := by
  have z := finite ht hp pe au ph
  have lower : slots T p * T^3 ≤ (2*H)*W := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < min p T)
    calc
      _ = (min p T * slots T p) * T^3 := by ac_rfl
      _ ≤ (2*T)*T^3 := Nat.mul_le_mul_right _ (bill ht hp)
      _ = 2*T^4 := by rw [show T^4 = T^3*T by rfl]; ac_rfl
      _ ≤ 2*(H*U) := Nat.mul_le_mul_left _ lo
      _ ≤ 2*(H*(min p T * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z.2.2.1)
      _ = _ := by ac_rfl
  have upper : slots T p * P ≤ K*(slots T p * T^3) := by
    calc
      _ ≤ slots T p * (K*T^3) := Nat.mul_le_mul_left _ up
      _ = _ := by ac_rfl
  exact ⟨lower, z.2.2.2.trans upper,
    upper.trans (by rw [Nat.mul_assoc K (2*H)]; exact Nat.mul_le_mul_left K lower)⟩

def late (G : Criterion A S C B) (T p W : ℕ) :=
  ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ W ∧
    ∃ (r : Rows A S C B M) (finish : ℕ → S → M → B),
      G (fun x s c => finish (T%p) s (run r aut x s c T))

theorem terminal : late G T p W ↔ fits G T aut W := by
  constructor
  · rintro ⟨M, inst, b, r, finish, ok⟩
    let r' := { r with stop := finish (T%p) }
    have eq (x : ℕ → A) (s : S) (c : ℕ → C) (i : ℕ) :
        run r' aut x s c i = run r aut x s c i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [run, run, ih]
    refine ⟨M, inst, b, r', ?_⟩
    unfold result
    simp only [eq]
    exact ok
  · rintro ⟨M, inst, b, r, ok⟩
    exact ⟨M, inst, b, r, fun _ => r.stop, ok⟩

#print axioms same_path
#print axioms same_result
#print axioms transport
#print axioms relabel
#print axioms hide
#print axioms reveal
#print axioms finite
#print axioms bill
#print axioms rates
#print axioms terminal

end RandomPhase

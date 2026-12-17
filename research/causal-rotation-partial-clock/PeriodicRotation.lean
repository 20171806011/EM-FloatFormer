import PhysicalLower
import JointStream

noncomputable section
namespace PhaseCost.Rotation
open PhaseCost.Paths PhaseCost.Angles

def noise (T : ℕ) := 1 / Real.sqrt (T:ℝ)
def experiment (T : ℕ) := task T (noise T)
def period (T : ℕ) := T^2+T+1
def pitch (T : ℕ) := 2*(noise T)^3 / T

theorem period_pos (T : ℕ) : 0 < period T := Nat.succ_pos _

theorem noise_sq {T : ℕ} (hT : 0 < T) : (noise T)^2*T = 1 := by
  rw [noise, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem pitch_ok {T : ℕ} (hT : 0 < T) :
    0 < pitch T ∧ T*pitch T/2 = (noise T)^3 ∧
    2*((noise T)^3 + noise T) < pitch T * period T := by
  have pos : 0 < pitch T := by unfold pitch noise; positivity
  have eq : T*pitch T/2 = (noise T)^3 := by unfold pitch; field_simp
  refine ⟨pos, eq, ?_⟩
  have unit := noise_sq hT
  have id : (noise T)^3*T = noise T := by rw [pow_succ', mul_assoc, unit, mul_one]
  have sep : pitch T * period T = 2*((noise T)^3 + noise T) + pitch T := by
    unfold period
    push_cast
    linear_combination 2 * (T+1:ℝ) * eq + 2 * id
  rw [sep]
  linarith

def term (T t : ℕ) (u : Input) := coord (frame T t * u.val / T)

def parts (T : ℕ) (x : ℕ → Input) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | n+1 => parts T x n ++ [term T (n+1) (x n)]

theorem parts_length (T : ℕ) (x : ℕ → Input) (n : ℕ) : (parts T x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [parts, ih]

theorem target_snoc (s : List (ℝ × ℝ)) (z : ℝ × ℝ) :
    JointStream.target (s++[z]) = RotatingLower.add (JointStream.target s) z := by
  induction s with
  | nil => simp [JointStream.target, RotatingLower.add]
  | cons u v ih => simp [JointStream.target, ih, RotatingLower.add, add_assoc]

theorem target_progress {T : ℕ} (x : ℕ → Input) {n : ℕ} (hn : n ≤ T) :
    JointStream.target (parts T x n) = coord (R^T * sumWord T (prefixOf x n)) := by
  induction n with
  | zero => simp [parts, JointStream.target, prefixOf, sumWord, value, coord]
  | succ n ih =>
    rw [parts, target_snoc, ih (by omega), prefix_snoc, sum_word_snoc,
      prefix_size, mul_add]
    have act : R^T*(ρ^n*contribution T (x n)) = frame T (n+1)*(x n).val/T := by
      simpa [frame] using per_letter (T:=T) (i:=0) (l:=n) (by omega) (x n)
    rw [act]
    rfl

theorem correct_target (T : ℕ) (x : ℕ → Input) :
    JointStream.target (parts T x T) = coord (plant x T / T) := by
  rw [target_progress x le_rfl, real_dynamics]

abbrev Register (T : ℕ) := Fin (period T) × Fin (period T)

def modular (T : ℕ) : Machine Input Policy (Register T) where
  start := JointStream.pack (period_pos T) (period_pos T) false (0,0)
  write t m u := JointStream.step (period_pos T) (period_pos T) false (pitch T) m (term T t u)
  out m := ⟨id, fun q r => pitch T * JointStream.unwrap (pitch T) r
    (if q then m.1 else m.2)⟩

theorem actual_register (T : ℕ) (x : ℕ → Input) (n : ℕ) :
    run (modular T) 0 x n = JointStream.load (period_pos T) (period_pos T)
      false (pitch T) (parts T x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, Nat.mod_zero, parts, ih, JointStream.load, JointStream.load, List.foldl_append]
    rfl

theorem register_correct {T : ℕ} (hT : 0 < T) (x : ℕ → Input) :
    experiment T x ((modular T).out (run (modular T) 0 x T)) := by
  obtain ⟨step, err, safe⟩ := pitch_ok hT
  have sep : 2*((parts T x T).length * pitch T/2 + noise T) < pitch T * period T := by
    rw [parts_length, err]
    exact safe
  rw [actual_register]
  intro q r obs
  have positive : 0 ≤ noise T := by unfold noise; positivity
  have recover (a b : ℝ)
      (ha : |(JointStream.target (parts T x T)).1 - a| ≤ noise T)
      (hb : |(JointStream.target (parts T x T)).2 - b| ≤ noise T) :=
    JointStream.direct_one_read (period_pos T) (period_pos T) step (parts T x T) ha hb sep sep
  rw [abs_sub_comm] at obs
  cases q
  · have got := (recover (plant x T / T).re r
        (by rw [correct_target]; simpa [coord] using positive)
        (by rw [correct_target]; exact obs)).2
    rw [parts_length, err, correct_target] at got
    exact got
  · have got := (recover r (plant x T / T).im
        (by rw [correct_target]; exact obs)
        (by rw [correct_target]; simpa [coord] using positive)).1
    rw [parts_length, err, correct_target] at got
    exact got

theorem public_register {T : ℕ} (hT : 0 < T) : Fits (experiment T) T 0 ((period T)^2) := by
  refine ⟨Register T, inferInstance, ?_, modular T, register_correct hT⟩
  simp [Register, Fintype.card_prod, sq]

theorem period_bound {T : ℕ} (hT : 2 ≤ T) : (period T)^2 ≤ 4*T^4 := by
  have ps : period T ≤ 2*T^2 := by
    unfold period
    nlinarith
  exact (Nat.pow_le_pow_left ps 2).trans (le_of_eq (by ring))

theorem attained {T p : ℕ} (hT : 0 < T) : ∃ W, Fits (experiment T) T p W := by
  by_cases h : p = 0
  · subst p; exact ⟨_, public_register hT⟩
  exact ⟨_, public_to_phase (Nat.pos_of_ne_zero h) (public_register hT)⟩

open Classical in
def width (T p : ℕ) :=
  if ht : 0 < T then Nat.find (attained (p:=p) ht) else 0

theorem is_optimal {T : ℕ} (hT : 0 < T) (p : ℕ) :
    Optimal (experiment T) T p (width T p) := by
  classical
  unfold width
  rw [dite_eq_left hT]
  exact ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩

/-- The closed statement.  Here q is a positive strict record, and period
zero denotes the public reference.  The proof supplies both machines. -/
theorem main {q p : ℕ} (hq : 0 < q) (record : Record q θ) (hp : 0 < p) :
    (2*q)^5 < 2^96 * (min p (2*q) * width (2*q) p) ∧
    slots (2*q) p * (2*q)^4 < 2^97 * width (2*q) p ∧
    slots (2*q) p * width (2*q) 0 < 2^99 * width (2*q) p ∧
    width (2*q) p ≤ slots (2*q) p * width (2*q) 0 := by
  have pos : 0 < 2*q := by omega
  have pub := is_optimal pos 0
  have aut := is_optimal pos 1
  apply uniform pos hp pub aut (is_optimal pos p)
  · apply physical_lower record
    simpa [experiment, noise] using aut.1
  · exact (pub.2 _ (public_register pos)).trans (period_bound (by omega))

theorem late_width {T : ℕ} (ht : 0 < T) (p : ℕ) :
    Late (experiment T) T p (width T 1) ∧
    ∀ W, Late (experiment T) T p W → width T 1 ≤ W := by
  have opt := is_optimal ht 1
  exact ⟨terminal_only.mpr opt.1, fun W h => opt.2 W (terminal_only.mp h)⟩

theorem high_period {T p : ℕ} (ht : 0 < T) (expose : T ≤ p) :
    width T p = width T 0 := by
  have one := is_optimal ht p
  have two := is_optimal ht 0
  exact Nat.le_antisymm (one.2 _ ((fully_public_iff ht expose).mpr two.1))
    (two.2 _ (to_public one.1))

theorem exact_period_transfer {T p d : ℕ} (ht : 0 < T) (hp : 0 < p) :
    width T p ≤ needed T p d * width T d :=
  (is_optimal ht p).2 _ (optimal_compiler hp (is_optimal ht d).1)

#print axioms period_pos
#print axioms noise_sq
#print axioms pitch_ok
#print axioms parts_length
#print axioms target_snoc
#print axioms target_progress
#print axioms correct_target
#print axioms actual_register
#print axioms register_correct
#print axioms public_register
#print axioms period_bound
#print axioms attained
#print axioms is_optimal
#print axioms main
#print axioms late_width
#print axioms high_period
#print axioms exact_period_transfer

end PhaseCost.Rotation

import ThresholdLower
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.ByContra

/-! Parallel comparisons of one held scalar. The transition sees the entire physical
bit vector, with no ordering or distinctness requirement on the comparator settings. -/
namespace M6.ParallelADC

structure Reader (k H : Nat) (α O : Type) where
  initial : Fin H
  threshold : Nat → Fin H → Fin k → α
  branch : Nat → Fin H → (Fin k → Bool) → Sum (Fin H) O
  finish : Fin H → O

variable {k H : Nat} {α O : Type} [LinearOrder α]

def run (m : Reader k H α O) (x : α) : Nat → Sum (Fin H) O
  | 0 => .inl m.initial
  | j+1 =>
    match run m x j with
    | .inl q => m.branch j q (fun i => decide (m.threshold j q i ≤ x))
    | .inr y => .inr y

def read (m : Reader k H α O) (x : α) (T : Nat) : O := (run m x T).elim m.finish id

def live (k H j : Nat) := min ((k+1)^j) H

def budget (k H : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => budget k H j + k * live k H j

def capacity (k s T : Nat) := budget k (2^s) T + 1

theorem closedForm (k s T : Nat) (hk : 1 ≤ k) :
    let m := min T (Nat.clog (k+1) (2^s))
    capacity k s T = (k+1)^m + k * 2^s * (T-m) := by
  let h := Nat.clog (k+1) (2^s)
  have hb : 1 < k+1 := by omega
  change capacity k s T = (k+1)^(min T h) + k * 2^s * (T-min T h)
  induction T with
  | zero => simp [capacity, budget]
  | succ j ih =>
    change budget k (2^s) j + k * live k (2^s) j + 1 = _
    unfold capacity at ih
    by_cases hj : j < h
    · have hpow := Nat.pow_lt_of_lt_clog hj
      rw [Nat.min_eq_left (by omega : j ≤ h), Nat.sub_self] at ih
      rw [Nat.min_eq_left (by omega : j+1 ≤ h), Nat.sub_self, Nat.mul_zero, Nat.add_zero,
        Nat.pow_succ, Nat.mul_succ, Nat.mul_comm ((k+1)^j) k]
      simp only [live, Nat.min_eq_left hpow.le]
      omega
    · have hj' : h ≤ j := by omega
      have hpow := (Nat.clog_le_iff_le_pow hb).1 hj'
      rw [Nat.min_eq_right hj'] at ih
      rw [Nat.min_eq_right (by omega : h ≤ j+1),
        show j+1-h = (j-h)+1 by omega, Nat.mul_succ]
      simp only [live, Nat.min_eq_right hpow]
      omega

omit [LinearOrder α] in
private theorem count_growth (l : List α) (p q : α → Bool)
    (mono : ∀ c, p c = true → q c = true) :
    l.countP q = l.countP p + l.countP (fun c => q c && !(p c)) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    cases hp : p c <;> cases hq : q c <;> simp_all <;> omega

private def below (l : List α) (x : α) : Nat := l.countP (fun c => decide (c ≤ x))

/-- Sorting is unnecessary: counting passed cuts recovers every comparator bit, ties included. -/
private theorem recover_bit (l : List α) (c x : α) (mem : c ∈ l) :
    (below l c ≤ below l x) ↔ c ≤ x := by
  constructor
  · intro hc
    by_contra! h
    have grow := count_growth l (fun z => decide (z ≤ x)) (fun z => decide (z ≤ c))
      (by intro z; simp only [decide_eq_true_eq]; exact fun hz => hz.trans h.le)
    have pos : 0 < l.countP (fun z => decide (z ≤ c) && !decide (z ≤ x)) :=
      List.countP_pos_iff.mpr ⟨c, mem, by simp [not_le.mpr h]⟩
    unfold below at hc
    omega
  · intro h
    have grow := count_growth l (fun z => decide (z ≤ c)) (fun z => decide (z ≤ x))
      (by intro z; simp only [decide_eq_true_eq]; exact fun hz => hz.trans h)
    unfold below
    omega

private def advance (m : Reader k H α O) (j : Nat) (r : Fin (k+1)) :
    Sum (Fin H) O → Sum (Fin H) O
  | .inr y => .inr y
  | .inl q =>
    let cuts := List.ofFn (m.threshold j q)
    m.branch j q (fun i => decide (below cuts (m.threshold j q i) ≤ r.val))

private def nodes (m : Reader k H α O) : Nat → List (Sum (Fin H) O)
  | 0 => [.inl m.initial]
  | j+1 => (nodes m j).flatMap (fun a => List.ofFn (fun r => advance m j r a))

private theorem flat_length {β γ : Type} (l : List β) (f : β → Fin k → γ) :
    (l.flatMap fun v => List.ofFn (f v)).length = k*l.length := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih, Nat.mul_add, Nat.add_comm]

private theorem nodes_length (m : Reader k H α O) (j : Nat) :
    (nodes m j).length = (k+1)^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [nodes, flat_length, ih, Nat.pow_succ, Nat.mul_comm]

private theorem live_mem_nodes (m : Reader k H α O) (x : α) (j : Nat) :
    run m x j ∈ nodes m j := by
  induction j with
  | zero => simp [run, nodes]
  | succ j ih =>
    apply List.mem_flatMap.mpr
    refine ⟨run m x j, ih, List.mem_ofFn.mpr ?_⟩
    cases eq : run m x j with
    | inr y => exact ⟨0, by simp [run, eq, advance]⟩
    | inl q =>
      let l := List.ofFn (m.threshold j q)
      have hr : below l x ≤ k := by
        simpa only [below, l, List.length_ofFn] using
          (List.countP_le_length (l := l) (p := fun c => decide (c ≤ x)))
      refine ⟨⟨below l x, by omega⟩, ?_⟩
      simp only [run, eq, advance]
      congr 1
      funext i
      exact decide_eq_decide.mpr (recover_bit l _ x (List.mem_ofFn.mpr ⟨i, rfl⟩))

private def active? : Sum (Fin H) O → Option (Fin H)
  | .inl q => some q
  | .inr _ => none

private def states (m : Reader k H α O) (j : Nat) : List (Fin H) :=
  if (k+1)^j ≤ H then (nodes m j).filterMap active? else List.ofFn id

private theorem states_length (m : Reader k H α O) (j : Nat) :
    (states m j).length ≤ live k H j := by
  unfold states live
  split
  · rename_i h
    simpa [Nat.min_eq_left h, nodes_length] using List.length_filterMap_le active? (nodes m j)
  · rename_i h
    simp [Nat.min_eq_right (Nat.le_of_not_ge h)]

private theorem live_mem (m : Reader k H α O) (x : α) (j : Nat) (q : Fin H)
    (hq : run m x j = .inl q) : q ∈ states m j := by
  unfold states
  split
  · exact List.mem_filterMap.mpr ⟨.inl q, hq ▸ live_mem_nodes m x j, rfl⟩
  · exact List.mem_ofFn.mpr ⟨q, rfl⟩

def cuts (m : Reader k H α O) : Nat → List α
  | 0 => []
  | j+1 => cuts m j ++ (states m j).flatMap fun q => List.ofFn (m.threshold j q)

theorem cuts_length (m : Reader k H α O) (T : Nat) :
    (cuts m T).length ≤ budget k H T := by
  induction T with
  | zero => rfl
  | succ j ih =>
    simpa only [cuts, List.length_append, flat_length, budget] using
      Nat.add_le_add ih (Nat.mul_le_mul_left k (states_length m j))

private theorem run_eq (m : Reader k H α O) (x y : α) (T : Nat)
    (same : ∀ c ∈ cuts m T, (c ≤ x) ↔ c ≤ y) : run m x T = run m y T := by
  induction T with
  | zero => rfl
  | succ j ih =>
    have prev := ih (fun c hc => same c (List.mem_append_left _ hc))
    cases hx : run m x j with
    | inr o => simp [run, ←prev, hx]
    | inl q =>
      have bits : ∀ i, decide (m.threshold j q i ≤ x) = decide (m.threshold j q i ≤ y) := by
        intro i
        apply decide_eq_decide.mpr
        apply same
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, live_mem m x j q hx,
          List.mem_ofFn.mpr ⟨i, rfl⟩⟩)
      simp [run, ←prev, hx, bits]

theorem read_eq (m : Reader k H α O) (x y : α) (T : Nat)
    (same : ∀ c ∈ cuts m T, (c ≤ x) ↔ c ≤ y) : read m x T = read m y T :=
  congrArg (fun a => a.elim m.finish id) (run_eq m x y T same)

/-- One may supply any covering list of thresholds, e.g. the persistent ROM alphabet. -/
theorem grid_jumps_by_list [DecidableEq O] (m : Reader k H α O) (grid : Nat → α)
    (mono : Monotone grid) (T n : Nat) (l : List α)
    (covers : ∀ c ∈ cuts m T, c ∈ l) :
    ThresholdLower.jumps (fun i => read m (grid i) T) n ≤ l.length := by
  have step : ∀ i, ThresholdLower.jumps (fun v => read m (grid v) T) i ≤ below l (grid i) := by
    intro i
    induction i with
    | zero => simp [ThresholdLower.jumps]
    | succ i ih =>
      have h := mono (Nat.le_succ i)
      have grow := count_growth l (fun c => decide (c ≤ grid i)) (fun c => decide (c ≤ grid (i+1)))
        (by intro c; simp only [decide_eq_true_eq]; exact fun hc => hc.trans h)
      simp only [ThresholdLower.jumps]
      split
      · unfold below at *; omega
      · rename_i diff
        have pos : 0 < l.countP (fun c => decide (c ≤ grid (i+1)) && !decide (c ≤ grid i)) := by
          by_contra! hz
          apply diff
          apply read_eq
          intro c hc
          constructor
          · exact fun hci => hci.trans h
          · intro hci
            by_contra hl
            have hp := (List.countP_pos_iff (l := l)
              (p := fun z => decide (z ≤ grid (i+1)) && !decide (z ≤ grid i))).mpr
              ⟨c, covers c hc, by simp [hci, hl]⟩
            omega
        unfold below at *
        omega
  exact (step n).trans List.countP_le_length

theorem grid_jumps_le [DecidableEq O] (m : Reader k H α O) (grid : Nat → α)
    (mono : Monotone grid) (T n : Nat) :
    ThresholdLower.jumps (fun i => read m (grid i) T) n ≤ budget k H T :=
  (grid_jumps_by_list m grid mono T n (cuts m T) (fun _ => id)).trans (cuts_length m T)

/-- Rank of a held sample in a fixed threshold list, retaining repeated cuts. -/
def rankIndex {J : Nat} (l : List α) (short : l.length < J) (x : α) : Fin J :=
  ⟨l.countP (fun c => decide (c ≤ x)), Nat.lt_of_le_of_lt List.countP_le_length short⟩

theorem rankIndex_monotone {J : Nat} (l : List α) (short : l.length < J) :
    Monotone (fun x => (rankIndex l short x).val) := by
  intro x y h
  have grow := count_growth l (fun c => decide (c ≤ x)) (fun c => decide (c ≤ y))
    (by intro c; simp only [decide_eq_true_eq]; exact fun hc => hc.trans h)
  change l.countP (fun c => decide (c ≤ x)) ≤ l.countP (fun c => decide (c ≤ y))
  omega

/-- A reader with a bank of at most R thresholds factors, pointwise on the whole
ordered sample space, through counts in one list and a public output table. -/
theorem bankFactorization {s R : Nat} (m : Reader k (2^s) α O) (T : Nat) (bank : List α)
    (words : bank.length ≤ R) (covers : ∀ c ∈ cuts m T, c ∈ bank) :
    ∃ (l : List α) (short : l.length < min (capacity k s T) (R+1))
      (label : Fin (min (capacity k s T) (R+1)) → O),
      (∀ c ∈ cuts m T, c ∈ l) ∧ ∀ x, read m x T = label (rankIndex l short x) := by
  classical
  have small : ∃ l : List α, l.length < min (capacity k s T) (R+1) ∧
      ∀ c ∈ cuts m T, c ∈ l := by
    by_cases h : capacity k s T ≤ R+1
    · exact ⟨cuts m T, by rw [Nat.min_eq_left h]; exact Nat.lt_succ_of_le (cuts_length m T),
        fun _ => id⟩
    · exact ⟨bank, by rw [Nat.min_eq_right (by omega : R+1 ≤ capacity k s T)]; omega, covers⟩
  obtain ⟨l, short, incl⟩ := small
  have constancy (x y : α) (same : rankIndex l short x = rankIndex l short y) :
      read m x T = read m y T := by
    have eq : below l x = below l y := congrArg Fin.val same
    apply read_eq
    intro c hc
    rw [← recover_bit l c x (incl c hc), ← recover_bit l c y (incl c hc), eq]
  let label (i : Fin (min (capacity k s T) (R+1))) : O :=
    if found : ∃ x, rankIndex l short x = i then read m found.choose T else m.finish m.initial
  refine ⟨l, short, label, incl, ?_⟩
  intro x
  have found : ∃ y, rankIndex l short y = rankIndex l short x := ⟨x, rfl⟩
  simp only [label, dite_eq_left found]
  exact constancy x found.choose found.choose_spec.symm

/-! Each live node has k+1 ordered children. The first live(k,H,j+1) children
in global order remain live. All others are singleton early outputs. Backward
endpoint computation assigns exact widths even on the partially full layer. -/

private def extend (f : Nat → Nat) (h i : Nat) : Nat := f (min i h) + (i-h)

private def boundary (k H : Nat) : (j n : Nat) → Nat → Nat
  | _, 0, q => q
  | j, n+1, q => extend (boundary k H (j+1) n) (live k H (j+1)) (q*(k+1))

private theorem boundary_zero (k H j n : Nat) : boundary k H j n 0 = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [boundary, extend, ih]

private theorem live_branch (k H j : Nat) : live k H (j+1) ≤ live k H j * (k+1) := by
  by_cases h : (k+1)^j ≤ H
  · simp [live, Nat.min_eq_left h, Nat.pow_succ]
  · have hb : H ≤ H*(k+1) := by rw [Nat.mul_succ]; omega
    exact (Nat.min_le_right _ _).trans (by simpa [live, Nat.min_eq_right (Nat.le_of_not_ge h)] using hb)

private theorem boundary_total (k H j n : Nat) :
    boundary k H j n (live k H j) + budget k H j = live k H j + budget k H (j+n) := by
  induction n generalizing j with
  | zero => simp [boundary]
  | succ n ih =>
    have hb := live_branch k H j
    have outer := ih (j+1)
    simp only [budget] at outer
    rw [boundary, extend, Nat.min_eq_right hb]
    rw [Nat.mul_succ, Nat.mul_comm (live k H j) k] at hb ⊢
    rw [show j + (n+1) = (j+1)+n by omega]
    omega

private def digit : (t : Nat) → (Fin t → Bool) → Nat
  | 0, _ => 0
  | t+1, bits => if bits (Fin.last t) then t+1 else digit t (fun i => bits i.castSucc)

private theorem digit_cell (f : Nat → Nat) (u t x : Nat)
    (lo : f u ≤ x) (hi : x < f (u+t+1)) :
    let d := digit t (fun i => decide (f (u+i.val+1) ≤ x))
    f (u+d) ≤ x ∧ x < f (u+d+1) := by
  induction t with
  | zero => simpa [digit] using And.intro lo hi
  | succ t ih =>
    simp only [digit, Fin.val_last, decide_eq_true_eq, Fin.val_castSucc]
    split
    · rename_i h
      simpa [Nat.add_assoc] using And.intro h hi
    · rename_i h
      exact ih (by omega)

private def splitpoint (k H T j : Nat) : Nat → Nat :=
  extend (boundary k H (j+1) (T-(j+1))) (live k H (j+1))

/-- A converter computed from k, H, T, public tick and live state. Inputs reach
the transition function exclusively through the k comparator pins. -/
def converter (k s T : Nat) : Reader k (2^s) Nat Nat where
  initial := ⟨0, Nat.pow_pos (by decide)⟩
  threshold j q i := splitpoint k (2^s) T j (q.val*(k+1)+i.val+1)
  branch j q bits :=
    let v := q.val*(k+1) + digit k bits
    if h : v < live k (2^s) (j+1) then
      .inl ⟨v, h.trans_le (Nat.min_le_right _ _)⟩
    else .inr (splitpoint k (2^s) T j v)
  finish q := q.val

private def validAt (k H j n x : Nat) : Sum (Fin H) Nat → Prop
  | .inr y => y = x
  | .inl q => boundary k H j n q.val ≤ x ∧ x < boundary k H j n (q.val+1)

theorem converter_correct (k s T x : Nat) (hx : x < capacity k s T) :
    read (converter k s T) x T = x := by
  let H := 2^s
  have h1 : live k H 0 = 1 := by simp [live, H, Nat.one_le_pow]
  let m := converter k s T
  have inv : ∀ j ≤ T, validAt k H j (T-j) x (run m x j) := by
    intro j hj
    induction j with
    | zero =>
      have ht := boundary_total k H 0 T
      simp only [h1, budget, Nat.add_zero, Nat.zero_add] at ht
      change boundary k H 0 (T-0) 0 ≤ x ∧ x < boundary k H 0 (T-0) 1
      simp only [Nat.sub_zero, boundary_zero, Nat.zero_le, true_and, ht]
      simpa [H, capacity, Nat.add_comm] using hx
    | succ j ih =>
      have hj' : j ≤ T := by omega
      have prev := ih hj'
      rw [run]
      cases hs : run m x j with
      | inr y => simpa only [hs, validAt] using prev
      | inl q =>
        simp only [hs, validAt] at prev
        have time : T-j = (T-(j+1))+1 := by omega
        let f := splitpoint k H T j
        let u := q.val*(k+1)
        have lo : f u ≤ x := by simpa only [time, boundary, f, u, splitpoint] using prev.1
        have hi : x < f (u+k+1) := by
          simpa only [time, boundary, f, u, splitpoint, Nat.succ_mul, Nat.add_assoc] using prev.2
        let d := digit k (fun i => decide (f (u+i.val+1) ≤ x))
        let v := u+d
        obtain ⟨low, high⟩ := digit_cell f u k x lo hi
        change f v ≤ x at low
        change x < f (v+1) at high
        simp only [m, converter]
        change validAt k H (j+1) (T-(j+1)) x (if h : v < live k H (j+1) then
          (Sum.inl (⟨v, h.trans_le (Nat.min_le_right _ _)⟩ : Fin H)) else Sum.inr (f v))
        by_cases hv : v < live k H (j+1)
        · simp only [dite_eq_left hv, validAt]
          simpa only [f, splitpoint, extend, Nat.min_eq_left hv.le,
            Nat.min_eq_left (show v+1 ≤ live k H (j+1) by omega),
            Nat.sub_eq_zero_of_le hv.le, Nat.sub_eq_zero_of_le (show v+1 ≤ live k H (j+1) by omega),
            Nat.add_zero] using And.intro low high
        · simp only [dite_eq_right hv, validAt]
          have hv' : live k H (j+1) ≤ v := by omega
          simp only [f, splitpoint, extend, Nat.min_eq_right hv',
            Nat.min_eq_right (show live k H (j+1) ≤ v+1 by omega)] at low high ⊢
          omega
  have done := inv T (Nat.le_refl _)
  unfold read
  cases h : run (converter k s T) x T with
  | inr y => simpa [m, h, validAt] using done
  | inl q =>
    simp only [m, h, validAt, Nat.sub_self, boundary] at done
    change q.val = x
    omega

theorem exactRanks (k s T n : Nat) :
    (∃ m : Reader k (2^s) Nat Nat, ∀ x < n, read m x T = x) ↔ n ≤ capacity k s T := by
  constructor
  · rintro ⟨m, good⟩
    cases n with
    | zero => omega
    | succ n =>
      have jumps : ∀ j ≤ n, ThresholdLower.jumps (fun i => read m i T) j = j := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih => simp [ThresholdLower.jumps, ih (by omega), good j (by omega), good (j+1) (by omega)]
      have bound := grid_jumps_le m id monotone_id T n
      change ThresholdLower.jumps (fun i => read m i T) n ≤ budget k (2^s) T at bound
      rw [jumps n (Nat.le_refl _)] at bound
      exact Nat.succ_le_succ bound
  · exact fun h => ⟨converter k s T, fun x hx => converter_correct k s T x (hx.trans_le h)⟩

#print axioms closedForm
#print axioms cuts_length
#print axioms read_eq
#print axioms grid_jumps_by_list
#print axioms grid_jumps_le
#print axioms bankFactorization
#print axioms rankIndex_monotone
#print axioms converter_correct
#print axioms exactRanks

end M6.ParallelADC


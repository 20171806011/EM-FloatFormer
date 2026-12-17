import Std

/-!
One held observation; a clocked threshold comparator, with a finite active state
and an absorbing write-only early output. The comparator is abstract in the
structural theorem. On any ordered test grid each actual threshold is monotone.
-/
namespace M6.ThresholdLower

structure Reader (H : Nat) (Cut Output : Type) where
  initial : Fin H
  threshold : Nat → Fin H → Cut
  branch : Nat → Fin H → Bool → Sum (Fin H) Output
  finish : Fin H → Output

variable {H : Nat} {Cut Output X : Type}

def advance (m : Reader H Cut Output) (j : Nat) (b : Bool) :
    Sum (Fin H) Output → Sum (Fin H) Output
  | .inl s => m.branch j s b
  | .inr o => .inr o

def run (m : Reader H Cut Output) (side : Cut → X → Bool) (x : X) :
    Nat → Sum (Fin H) Output
  | 0 => .inl m.initial
  | j+1 =>
    match run m side x j with
    | .inl s => m.branch j s (side (m.threshold j s) x)
    | .inr o => .inr o

def read (m : Reader H Cut Output) (side : Cut → X → Bool) (x : X) (T : Nat) :
    Output := (run m side x T).elim m.finish id

private def fork (m : Reader H Cut Output) (j : Nat) :
    List (Sum (Fin H) Output) → List (Sum (Fin H) Output)
  | [] => []
  | h :: t => advance m j false h :: advance m j true h :: fork m j t

private theorem fork_length (m : Reader H Cut Output) (j : Nat)
    (l : List (Sum (Fin H) Output)) : (fork m j l).length = 2*l.length := by
  induction l with
  | nil => simp [fork]
  | cons _ _ ih => simp [fork, ih]; omega

private theorem fork_mem (m : Reader H Cut Output) (j : Nat) (b : Bool)
    {u : Sum (Fin H) Output} {l : List (Sum (Fin H) Output)} (hu : u ∈ l) :
    advance m j b u ∈ fork m j l := by
  induction l with
  | nil => simp at hu
  | cons h t ih =>
    rcases List.mem_cons.mp hu with eq | mem
    · subst h; cases b <;> simp [fork]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih mem))

private def nodes (m : Reader H Cut Output) : Nat → List (Sum (Fin H) Output)
  | 0 => [.inl m.initial]
  | j+1 => fork m j (nodes m j)

private theorem nodes_length (m : Reader H Cut Output) (j : Nat) :
    (nodes m j).length = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [nodes, fork_length, ih, Nat.pow_succ, Nat.mul_comm]

private theorem run_mem (m : Reader H Cut Output) (side : Cut → X → Bool) (x : X)
    (j : Nat) : run m side x j ∈ nodes m j := by
  induction j with
  | zero => simp [run, nodes]
  | succ j ih =>
    cases h : run m side x j with
    | inl s =>
      have hh := fork_mem m j (side (m.threshold j s) x) (h ▸ ih)
      simpa [run, nodes, h, advance] using hh
    | inr o =>
      have hh := fork_mem m j false (h ▸ ih)
      simpa [run, nodes, h, advance] using hh

private def active? : Sum (Fin H) Output → Option (Fin H)
  | .inl s => some s
  | .inr _ => none

private def states (m : Reader H Cut Output) (j : Nat) : List (Fin H) :=
  if 2^j ≤ H then (nodes m j).filterMap active? else List.ofFn id

private theorem states_length (m : Reader H Cut Output) (j : Nat) :
    (states m j).length ≤ min (2^j) H := by
  unfold states
  split
  · rename_i h
    simpa [Nat.min_eq_left h, nodes_length] using
      List.length_filterMap_le active? (nodes m j)
  · rename_i h
    simp [Nat.min_eq_right (Nat.le_of_not_ge h)]

private theorem live_mem (m : Reader H Cut Output) (side : Cut → X → Bool)
    (x : X) (j : Nat) (s : Fin H) (hs : run m side x j = .inl s) :
    s ∈ states m j := by
  unfold states
  split
  · exact List.mem_filterMap.mpr ⟨.inl s, hs ▸ run_mem m side x j, rfl⟩
  · exact List.mem_ofFn.mpr ⟨s, rfl⟩

def budget (H : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => budget H j + min (2^j) H

def cuts (m : Reader H Cut Output) : Nat → List Cut
  | 0 => []
  | j+1 => cuts m j ++ (states m j).map (m.threshold j)

theorem cuts_length (m : Reader H Cut Output) (T : Nat) :
    (cuts m T).length ≤ budget H T := by
  induction T with
  | zero => simp [cuts, budget]
  | succ j ih =>
    simpa [cuts, budget] using Nat.add_le_add ih (states_length m j)

private theorem run_eq (m : Reader H Cut Output) (side : Cut → X → Bool)
    (x y : X) (T : Nat) (same : ∀ c ∈ cuts m T, side c x = side c y) :
    run m side x T = run m side y T := by
  induction T with
  | zero => rfl
  | succ j ih =>
    have prev := ih (fun c hc => same c (List.mem_append_left _ hc))
    cases hx : run m side x j with
    | inr o => simp [run, ←prev, hx]
    | inl s =>
      have hs := live_mem m side x j s hx
      have hside := same (m.threshold j s)
        (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
      simp [run, ←prev, hx, hside]

/-- A global list of cuts suffices for every observation, even after early emission. -/
theorem read_eq (m : Reader H Cut Output) (side : Cut → X → Bool)
    (x y : X) (T : Nat) (same : ∀ c ∈ cuts m T, side c x = side c y) :
    read m side x T = read m side y T := by
  simp only [read, run_eq m side x y T same]

private theorem count_growth (l : List Cut) (p q : Cut → Bool)
    (mono : ∀ c, p c = true → q c = true) :
    l.countP q = l.countP p + l.countP (fun c => q c && !(p c)) := by
  induction l with
  | nil => simp
  | cons c t ih =>
    cases hp : p c <;> cases hq : q c <;>
      simp_all <;> omega

/-- Number of unequal adjacent outputs amongst samples numbered 0 through n. -/
def jumps [DecidableEq Output] (o : Nat → Output) : Nat → Nat
  | 0 => 0
  | n+1 => jumps o n + if o n = o (n+1) then 0 else 1

/-- Each threshold may switch from false to true once along the ordered grid.
The observation type and the output alphabet are otherwise unrestricted. -/
theorem grid_jumps_le [DecidableEq Output] (m : Reader H Cut Output)
    (side : Cut → X → Bool) (grid : Nat → X)
    (mono : ∀ c i, side c (grid i) = true → side c (grid (i+1)) = true)
    (T n : Nat) :
    jumps (fun i => read m side (grid i) T) n ≤ budget H T := by
  let l := cuts m T
  let bit := fun i c => side c (grid i)
  have accumulated : ∀ k,
      jumps (fun i => read m side (grid i) T) k ≤ l.countP (bit k) := by
    intro k
    induction k with
    | zero => simp [jumps]
    | succ k ih =>
      have grow := count_growth l (bit k) (bit (k+1)) (fun c => mono c k)
      simp only [jumps]
      split
      · omega
      · rename_i diff
        have pos : 0 < l.countP (fun c => bit (k+1) c && !(bit k c)) := by
          apply Nat.pos_of_ne_zero
          intro hz
          apply diff
          apply read_eq
          intro c hc
          cases hp : side c (grid k) <;> cases hq : side c (grid (k+1))
          · rfl
          · have member : c ∈ l := hc
            have gt := (List.countP_pos_iff
              (l := l) (p := fun z => bit (k+1) z && !(bit k z))).mpr
              ⟨c, member, by simp [bit, hp, hq]⟩
            omega
          · have hh := mono c k hp
            simp_all
          · rfl
        omega
  exact Nat.le_trans (accumulated n)
    (Nat.le_trans List.countP_le_length (cuts_length m T))

private theorem all_jumps [DecidableEq Output] (o : Nat → Output) (n : Nat)
    (hne : ∀ i < n, o i ≠ o (i+1)) : jumps o n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih fun i hi => hne i (by omega)
    simp [jumps, hp, hne n (by omega)]

/-- Successfully separating each neighbouring pair of n+1 ordered labels
requires n cuts, even if non-neighbouring labels may be equal. -/
theorem ordered_capacity [DecidableEq Output] (m : Reader H Cut Output)
    (side : Cut → X → Bool) (grid : Nat → X)
    (mono : ∀ c i, side c (grid i) = true → side c (grid (i+1)) = true)
    (T n : Nat) (ok : ∀ i < n, read m side (grid i) T ≠
      read m side (grid (i+1)) T) :
    n + 1 ≤ budget H T + 1 := by
  have hb := grid_jumps_le m side grid mono T n
  rw [all_jumps _ _ ok] at hb
  omega

#print axioms cuts_length
#print axioms read_eq
#print axioms grid_jumps_le
#print axioms ordered_capacity

end M6.ThresholdLower

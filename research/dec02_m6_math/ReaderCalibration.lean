import ParallelADC
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Card

/-! Threshold dictionary, public control, and a calibrated time-varying comparator.
Unused pins are tied high and consume no threshold word. -/
namespace M6.ReaderCalibration
open ParallelADC

structure Table (k H R w : ℕ) where
  bank : Fin R → Fin (2^w)
  initial : Fin H
  slot : ℕ → Fin H → Fin k → Option (Fin R)
  branch : ℕ → Fin H → (Fin k → Bool) → Sum (Fin H) ℕ
  finish : Fin H → ℕ

def Table.reader (p : Table k H R w) : Reader k H ℕ ℕ where
  initial := p.initial
  threshold j q i := ((p.slot j q i).map (fun z => (p.bank z).val)).getD 0
  branch := p.branch
  finish := p.finish

private theorem same_bank (p : Table k H R w) (x y : ℕ)
    (same : ∀ z, ((p.bank z).val ≤ x) ↔ (p.bank z).val ≤ y) (T : ℕ) :
    run p.reader x T = run p.reader y T := by
  induction T with
  | zero => rfl
  | succ j ih =>
    simp only [run, ih]
    cases h : run p.reader y j with
    | inr => rfl
    | inl q =>
      apply congrArg (p.branch j q)
      funext i
      cases hs : p.slot j q i with
      | none => simp [Table.reader, hs]
      | some z => simpa only [Table.reader, hs, Option.map_some, Option.getD_some] using
          (decide_eq_decide.mpr (same z))

private theorem bank_hits (p : Table k H R w) {T n : ℕ}
    (ok : ∀ x < n, read p.reader x T = x) (x : Fin (n-1)) :
    ∃ z, (p.bank z).val = x.val+1 := by
  by_contra! missing
  have h := same_bank p x.val (x.val+1) (fun z => by have := missing z; omega) T
  have eq : read p.reader x.val T = read p.reader (x.val+1) T :=
    congrArg (fun a => a.elim p.reader.finish id) h
  have hx := x.isLt
  rw [ok _ (by omega), ok _ (by omega)] at eq
  omega

/-- Compile virtual cuts to the consecutive dictionary 1,...,n-1. Virtual rail
tests are wired constants. A rank never supplies its identity to the controller. -/
def compile (m : Reader k H ℕ ℕ) (n R w : ℕ) (hr : n ≤ R+1) (hw : n ≤ 2^w) :
    Table k H R w where
  bank z := ⟨if z.val+1 < n then z.val+1 else 0, by split <;> first | omega | positivity⟩
  initial := m.initial
  slot j q i :=
    let c := m.threshold j q i
    if h : 0 < c ∧ c < n then some ⟨c-1, by omega⟩ else none
  branch j q bits := m.branch j q fun i =>
    let c := m.threshold j q i
    if c = 0 then true else if c < n then bits i else false
  finish := m.finish

private theorem compile_run (m : Reader k H ℕ ℕ) {n R w : ℕ} (hr : n ≤ R+1)
    (hw : n ≤ 2^w) {x : ℕ} (hx : x < n) (T : ℕ) :
    run (compile m n R w hr hw).reader x T = run m x T := by
  induction T with
  | zero => rfl
  | succ j ih =>
    simp only [run, ih]
    cases hs : run m x j with
    | inr => rfl
    | inl q =>
      change m.branch j q _ = m.branch j q _
      congr 1
      funext i
      by_cases hz : m.threshold j q i = 0
      · simp [hz]
      · by_cases hn : m.threshold j q i < n
        · have hp : 0 < m.threshold j q i := by omega
          have hback : m.threshold j q i - 1 + 1 = m.threshold j q i := by omega
          simp [Table.reader, compile, hz, hn, hp, hback]
        · simp [hz, hn, show ¬ m.threshold j q i ≤ x by omega]

theorem exact_rom (k s T R w n : ℕ) :
    (∃ p : Table k (2^s) R w, ∀ x < n, read p.reader x T = x) ↔
    n ≤ min (capacity k s T) (min (R+1) (2^w)) := by
  constructor
  · rintro ⟨p,ok⟩
    classical
    have hits := bank_hits p ok
    let addr (x : Fin (n-1)) := (hits x).choose
    have addr_spec (x : Fin (n-1)) : (p.bank (addr x)).val = x.val+1 := (hits x).choose_spec
    have inj : Function.Injective addr := by
      intro x y h
      have eq := congrArg (fun z => (p.bank z).val) h
      change (p.bank (addr x)).val = (p.bank (addr y)).val at eq
      rw [addr_spec, addr_spec] at eq
      exact Fin.ext (by omega)
    have bound : n-1 ≤ R := by simpa using Fintype.card_le_of_injective addr inj
    have word : n ≤ 2^w := by
      by_contra! small
      have pos : 0 < 2^w := by positivity
      let x : Fin (n-1) := ⟨2^w-1,by omega⟩
      have he := addr_spec x
      have lt := (p.bank (addr x)).isLt
      change (p.bank (addr x)).val = 2^w-1+1 at he
      omega
    exact le_min ((exactRanks k s T n).mp ⟨p.reader,ok⟩) (le_min (by omega) word)
  · intro h
    obtain ⟨cap,hr,hw⟩ := (le_min_iff.mp h).imp_right le_min_iff.mp
    obtain ⟨m,ok⟩ := (exactRanks k s T n).mpr cap
    refine ⟨compile m n R w hr hw, fun x hx => ?_⟩
    unfold ParallelADC.read
    rw [compile_run m hr hw hx]
    exact ok x hx

/-- The comparator may see a different held value on every tick. -/
noncomputable def observedRun {O : Type} (m : Reader k H ℝ O) (y : ℕ → ℝ) : ℕ → Sum (Fin H) O
  | 0 => .inl m.initial
  | j+1 => match observedRun m y j with
    | .inl q => m.branch j q (fun i => decide (m.threshold j q i ≤ y j))
    | .inr o => .inr o

theorem margin_run {O : Type} (m : Reader k H ℝ O) (y : ℕ → ℝ) (x E : ℝ) (T : ℕ)
    (noise : ∀ j < T, |y j-x| ≤ E)
    (margin : ∀ j < T, ∀ q i, m.threshold j q i ≤ x-E ∨ x+E < m.threshold j q i) :
    observedRun m y T = run m x T := by
  induction T with
  | zero => rfl
  | succ j ih =>
    have prev := ih (fun t ht => noise t (by omega)) (fun t ht => margin t (by omega))
    simp only [observedRun, run, prev]
    cases hs : run m x j with
    | inr => rfl
    | inl q =>
      apply congrArg (m.branch j q)
      funext i
      obtain ⟨hl,hr⟩ := abs_le.mp (noise j (by omega))
      have he : 0 ≤ E := (abs_nonneg _).trans (noise j (by omega))
      rcases margin j (by omega) q i with h | h
      · simp [show m.threshold j q i ≤ x by linarith, show m.threshold j q i ≤ y j by linarith]
      · simp [show ¬m.threshold j q i ≤ x by linarith, show ¬m.threshold j q i ≤ y j by linarith]

#print axioms exact_rom
#print axioms margin_run
end M6.ReaderCalibration


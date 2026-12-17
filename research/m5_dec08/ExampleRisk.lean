import Examples
import RiskBridge

/-! The five-row obstruction in the *original* finite-grid risk at its
unchanged entry point. All risks below are numerators in units 1/(2N³).
The protocol sees the same stored label at both late queries. -/
namespace M5Dec08.ExampleRisk
open M5Dec08.Examples M5Grid

def effective {k : Nat} (e : Row → Fin k) (a : Fin k → Query → Action)
    (q : Query) (x : Row) : Nat := start q (a (e x) q) x

/-- The partition test selects one action for each entire (message,query)
cell, yielding precisely the effective columns used in the loss. -/
theorem packed_iff_gaps {k : Nat} (g : Nat) (e : Row → Fin k) :
    packed g e ↔ ∃ a : Fin k → Query → Action, ∀ q, Gap (effective e a q) e g := by
  classical
  constructor
  · intro h
    let a (m : Fin k) (q : Query) : Action :=
      if column g (fun x => decide (e x = m)) q false then false else true
    have pick (m : Fin k) (q : Query) :
        column g (fun x => decide (e x = m)) q (a m q) := by
      unfold a
      split
      · assumption
      · exact (h m q).resolve_left (by assumption)
    refine ⟨a, fun q x y ne eq => ?_⟩
    have apart := pick (e x) q x y ne (by simp) (by simp [eq])
    simpa only [effective, ←eq] using apart
  · rintro ⟨a,h⟩ m q
    have col : column g (fun x => decide (e x = m)) q (a m q) := by
      intro x y ne hx hy
      have hm : e x = m := of_decide_eq_true hx
      have hn : e y = m := of_decide_eq_true hy
      simpa [effective, hm, hn] using h q x y ne (hm.trans hn.symm)
    cases hact : a m q with
    | false => exact Or.inl (hact ▸ col)
    | true => exact Or.inr (hact ▸ col)

/-- A fully specified encoder and action rule; the decoder is the original
nearest feasible sheet and clipped coordinate from GridRisk. -/
def encodeThree (x : Row) : Fin 3 := ([0,0,0,1,2] : List (Fin 3)).get x
def readThree (m : Fin 3) (_ : Query) : Action := decide (m = 0)

theorem three_columns : ∀ q, Gap (effective encodeThree readThree q) encodeThree 2 := by
  unfold Gap
  decide

theorem three_risk_upper (N h : Nat) (small : 2*h ≤ N) (q : Query) (x : Row) :
    let j := effective encodeThree readThree q
    risk j encodeThree N h (decoder j encodeThree N h h) x ≤ (N+N)*(h*h) := by
  exact robust_upper _ _ _ _ small (three_columns q) x

/-- Every attempted two-message protocol has a bad query and two rows
whose summed normalized risks are at least h/N. Thus some row has risk
at least h/(2N), uniformly over encoders, selectors and decoders. -/
theorem two_risk_lower (N h : Nat) (small : 2*h ≤ N)
    (e : Row → Fin 2) (a : Fin 2 → Query → Action)
    (d : Query → Fin 2 → Nat → Row × Nat) :
    ∃ q x y, x ≠ y ∧
      N*N*(2*h) ≤ risk (effective e a q) e N h (d q) x +
                    risk (effective e a q) e N h (d q) y := by
  classical
  have bad : ¬∀ q, Gap (effective e a q) e 2 :=
    fun hall => joint_no_two e ((packed_iff_gaps 2 e).mpr ⟨a,hall⟩)
  obtain ⟨q,fail⟩ := Classical.not_forall.mp bad
  exact ⟨q, failed_gap_lower _ e N h small (d q) fail⟩

def one (_ : Row) : Fin 1 := 0

theorem first_column_exact_gap : ∀ q, Gap (start q false) one 1 := by
  unfold Gap
  decide

/-- Zero noise, one constant message, one fixed action. The original
decoder recovers both the branch and coordinate at every grid resolution. -/
theorem zero_noise_risk (N : Nat) (q : Query) (x : Row) :
    risk (start q false) one N 0 (decoder (start q false) one N 0 0) x = 0 := by
  have h := noiseless_code_linear_upper _ one N 0 (by omega) (first_column_exact_gap q) x
  simpa using h

/-- Even the constant message suffices for the matching linear upper rate
below the three-message transition. -/
theorem one_risk_linear_upper (N h : Nat) (small : 2*h ≤ N) (q : Query) (x : Row) :
    risk (start q false) one N h (decoder (start q false) one N 0 h) x ≤
      (N+(N-2*h))*(h*h) + (2*h)*(N*N+N*N) :=
  noiseless_code_linear_upper _ one N h small (first_column_exact_gap q) x

private theorem larger_budget {N h K L : Nat} (pos : 0<h) (small : 2*h<N)
    (le : K ≤ L) (feasible : M5.Dec08.Budget start N h K) :
    M5.Dec08.Budget start N h L := by
  let rows : List Row := [0,1,2,3,4]
  have covers : ∀ x, x ∈ rows := by decide
  obtain ⟨e,prop⟩ := (M5.Dec08.budget_iff_obstructions rows covers start K pos small).1 feasible
  apply (M5.Dec08.budget_iff_obstructions rows covers start L pos small).2
  refine ⟨fun x => (e x).castLE le, ?_⟩
  intro q x y u v b c hxy hxu hxv
  have same (i j : Row) (eq : (e i).castLE le = (e j).castLE le) : e i = e j :=
    Fin.ext (congrArg (fun w : Fin L => w.val) eq)
  exact prop q x y u v b c (same x y hxy) (same x u hxu) (same x v hxv)

/-- Exact finite-grid risk threshold for every alphabet size, with
the original `Budget` existential over encoders, selectors and decoders. -/
theorem five_budget_iff (N h k : Nat) (pos : 0<h) (small : 2*h<N) :
    M5.Dec08.Budget start N h k ↔ 3 ≤ k := by
  constructor
  · intro feasible
    apply Classical.byContradiction
    intro less
    obtain ⟨e,a,works⟩ := larger_budget pos small (show k ≤ 2 by omega) feasible
    have gap := (M5.Obstructions.safe_iff_gaps start 2 e a).1
      ((M5.Dec08.achieves_iff_safe start e a pos small).1 works)
    exact joint_no_two e ((packed_iff_gaps 2 e).2 ⟨a,gap⟩)
  · intro le
    apply larger_budget pos small le
    refine ⟨encodeThree,readThree,fun q => decoder (effective encodeThree readThree q)
      encodeThree N h h,fun q x => three_risk_upper N h (by omega) q x⟩

#print axioms packed_iff_gaps
#print axioms three_columns
#print axioms three_risk_upper
#print axioms two_risk_lower
#print axioms first_column_exact_gap
#print axioms zero_noise_risk
#print axioms one_risk_linear_upper
#print axioms larger_budget
#print axioms five_budget_iff
end M5Dec08.ExampleRisk

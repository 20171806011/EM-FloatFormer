import Charges

/-! Full information sets, including nonclosed sets and arbitrary
deterministic postselected probes. There are no regularity assumptions. -/
noncomputable section
namespace PhaseCost.Rotation

variable {I : Type} {σ : ℝ} {z : I → ℂ} {allowed : I → Prop} {probe : Bool → Bool}

def PairwiseLegal (σ : ℝ) (z : I → ℂ) (allowed : I → Prop) (probe : Bool → Bool) : Prop :=
  ∀ i, allowed i → ∀ j, allowed j → ∀ q,
    |proj (probe q) (z i - z j)| ≤ 2*σ → |proj q (z i - z j)| ≤ 2*σ^3

/-- Supremum of the lower ends of all admissible answer intervals.
If no receipt is possible, the returned value is immaterial. -/
def decoder (σ : ℝ) (z : I → ℂ) (allowed : I → Prop) (probe : Bool → Bool) : Policy :=
  ⟨probe,fun q r => sSup {a : ℝ | ∃ i, allowed i ∧
    |r-proj (probe q) (z i)| ≤ σ ∧ a = proj q (z i) - σ^3}⟩

theorem decoder_correct (ok : PairwiseLegal σ z allowed probe) (i : I) (hi : allowed i) :
    Accurate σ (decoder σ z allowed probe) (z i) := by
  intro q r hi_r
  change |r - proj (probe q) (z i)| ≤ σ at hi_r
  let A := {a : ℝ | ∃ j, allowed j ∧ |r-proj (probe q) (z j)| ≤ σ ∧ a = proj q (z j) - σ^3}
  have bot : proj q (z i) - σ^3 ∈ A := ⟨i,hi,hi_r,rfl⟩
  have top : ∀ a ∈ A, a ≤ proj q (z i) + σ^3 := by
    rintro _ ⟨j,hj,hj_r,rfl⟩
    have small : |proj (probe q) (z j-z i)| ≤ 2*σ := by
      rw [proj_sub]
      rw [abs_le] at hi_r hj_r ⊢
      constructor <;> linarith
    have ans := ok j hj i hi q small
    rw [proj_sub, abs_le] at ans
    linarith
  have lower := le_csSup (show BddAbove A from ⟨_,top⟩) bot
  have upper := csSup_le (show A.Nonempty from ⟨_,bot⟩) top
  change |sSup A - proj q (z i)| ≤ σ^3
  rw [abs_le]
  constructor <;> linarith

theorem policy_iff :
    (∃ p : Policy, p.probe = probe ∧ ∀ i, allowed i → Accurate σ p (z i)) ↔
      PairwiseLegal σ z allowed probe := by
  constructor
  · rintro ⟨p,rfl,ok⟩ i hi j hj q
    exact common_receipt (ok i hi) (ok j hj) q
  · intro h
    exact ⟨decoder σ z allowed probe,rfl,decoder_correct h⟩

/-- Literal skipping is represented by a receipt-independent answer. -/
structure OptionalPolicy where
  select : Bool → Option Bool
  answer : Bool → Option ℝ → ℝ

def OptionalPolicy.valid (p : OptionalPolicy) (σ : ℝ) (y : ℂ) :=
  ∀ q, match p.select q with
  | none => |p.answer q none - proj q y| ≤ σ^3
  | some a => ∀ r, |r - proj a y| ≤ σ → |p.answer q (some r) - proj q y| ≤ σ^3

def OptionalPolicy.encode (p : OptionalPolicy) : Policy :=
  ⟨fun q => (p.select q).getD q, fun q r => p.answer q ((p.select q).map (fun _ => r))⟩

def Policy.optional (p : Policy) : OptionalPolicy :=
  ⟨fun q => some (p.probe q),fun q r => p.reply q (r.getD 0)⟩

theorem allow_skip {p : OptionalPolicy} {y : ℂ} (ok : p.valid σ y) :
    Accurate σ p.encode y := by
  intro q r h
  specialize ok q
  cases eq : p.select q <;> simp only [OptionalPolicy.encode,eq] at *
  · exact ok
  · exact ok r h

theorem use_read {p : Policy} {y : ℂ} (ok : Accurate σ p y) :
    p.optional.valid σ y := ok

def map_policy {B C M : Type} (f : B → C) (m : Machine Input B M) : Machine Input C M :=
  ⟨m.start,m.write,fun s => f (m.out s)⟩

theorem map_run {B C M : Type} (f : B → C) (m : Machine Input B M)
    (p : ℕ) (x : ℕ → Input) (t : ℕ) : run (map_policy f m) p x t = run m p x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, run, ih]; rfl

def optional_experiment (T : ℕ) (x : ℕ → Input) (p : OptionalPolicy) :=
  p.valid (noise T) (plant x T / T)

theorem skip_iff {T p W : ℕ} :
    UnionCap (optional_experiment T) T p W ↔ UnionCap (experiment T) T p W := by
  constructor
  · rintro ⟨M,m,V,h,cover,ok⟩
    refine ⟨M,map_policy OptionalPolicy.encode m,V,h,?_,?_⟩
    · intro x t ht
      rw [map_run]; exact cover x t ht
    · intro x
      rw [map_run]; exact allow_skip (ok x)
  · rintro ⟨M,m,V,h,cover,ok⟩
    refine ⟨M,map_policy Policy.optional m,V,h,?_,?_⟩
    · intro x t ht
      rw [map_run]; exact cover x t ht
    · intro x
      rw [map_run]; exact use_read (ok x)

#print axioms decoder_correct
#print axioms policy_iff
#print axioms allow_skip
#print axioms use_read
#print axioms map_run
#print axioms skip_iff

end PhaseCost.Rotation

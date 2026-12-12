import Projection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Sealed.Rate
open Finset
noncomputable section
variable {I U Ω R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Arbitrary mass on a finite complete random tape. Zero-mass atoms may
be removed. Exactness is required on every remaining deterministic table. -/
structure Law (Ω R : Type) [Fintype Ω] [Field R] [LinearOrder R] where
  weight : Ω → R
  nonneg : ∀ w, 0≤weight w
  total : ∑ w, weight w=1

open scoped Classical in
def flag (R : Type) [Zero R] [One R] (p : Prop) := if p then (1:R) else 0
theorem flag_yes {R : Type} [Zero R] [One R] {p : Prop} (h : p) : flag R p=1 := by simp [flag,h]
theorem flag_no {R : Type} [Zero R] [One R] {p : Prop} (h : ¬p) : flag R p=0 := by simp [flag,h]

variable [Fintype Ω]

def prob (μ : Law Ω R) (p : Ω → Prop) := ∑ w, μ.weight w * flag R (p w)

theorem flag_sum {R : Type} [AddCommMonoidWithOne R] {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (∑ a,flag R (p a))=↑(univ.filter p).card := by
  rw [←Finset.sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [flag,h]

theorem prob_mono (μ : Law Ω R) {p q : Ω → Prop} (le : ∀ w, p w → q w) :
    prob μ p≤prob μ q := by
  apply sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg _)
  by_cases h : p w
  · rw [flag_yes h,flag_yes (le _ h)]
  · rw [flag_no h];unfold flag;split <;> simp

omit [IsStrictOrderedRing R] in
theorem prob_true (μ : Law Ω R) {p : Ω → Prop} (h : ∀ w, p w) : prob μ p=1 := by
  simp [prob,flag,h,μ.total]

def uniform (Ω R : Type) [Fintype Ω] [Nonempty Ω]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] : Law Ω R where
  weight := fun _ => (Fintype.card Ω : R)⁻¹
  nonneg := fun _ => by positivity
  total := by
    have pos : (0:R)<Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    simp [pos.ne']

theorem uniform_prob [Nonempty Ω] (p : Ω → Prop) [DecidablePred p] :
    prob (uniform Ω R) p=(Fintype.card Ω : R)⁻¹ * ↑(univ.filter p).card := by
  unfold prob
  simp only [uniform]
  rw [←Finset.mul_sum,flag_sum]

abbrev World (I : Type) := Bool × Pattern I
abbrev Draw (I U Ω : Type) := Ω → Encoder I U

def exactAt (E : Draw I U Ω) (D : Decoder I U) :=
  ∀ w, answers (unrestricted I) (E w) D

def pass (E : Encoder I U) (D : Decoder I U) (x : World I) (B : I → Bool) (i : I) :=
  let out := output E D (logbook x.1 x.2) B i
  verify (logbook x.1 x.2) i (B i) out.1 out.2

/-- One old draw for the archive, common deterministic decoder for every index. -/
def marginal (μ : Law Ω R) (E : Draw I U Ω) (D : Decoder I U) (δ : R) :=
  exactAt E D ∧ ∀ x B i, prob μ (fun w => ¬pass (E w) D x B i)≤δ

def feasible (I : Type) (δ : R) (W : ℕ) :=
  ∃ U : Type, ∃ _ : Fintype U, Fintype.card U≤W ∧ ∃ Ω : Type, ∃ _ : Fintype Ω,
    ∃ μ : Law Ω R, ∃ E : Draw I U Ω, ∃ D, marginal μ E D δ

def pick (D : Decoder I U) (u : U) (i : I) := (D.report u i (some false)).2
def sign (D : Decoder I U) (a : I) (u : U) := (D.report u a (some false)).1
def message (E : Encoder I U) (x : World I) := E (logbook x.1 x.2)

theorem knows_sign {e : Encoder I U} {D : Decoder I U}
    (h : answers (unrestricted I) e D) (x : World I) (a : I) :
    sign D a (message e x)=x.1 := by
  have g := h x.1 x.2 trivial (fun _ => false) a
  rw [transcript h x.1 x.2 trivial] at g
  simpa [sign,message] using g

theorem zero_report {e : Encoder I U} {D : Decoder I U}
    (h : answers (unrestricted I) e D) (x : World I) (i : I) :
    pass e D x (fun _ => false) i ↔ x.2 i∈(pick D (message e x) i).val := by
  unfold pass
  dsimp only
  rw [authentic,transcript h x.1 x.2 trivial]
  exact and_iff_right (by simpa [sign,message] using knows_sign h x i)

#print axioms flag_yes
#print axioms flag_no
#print axioms flag_sum
#print axioms prob_mono
#print axioms prob_true
#print axioms uniform_prob
#print axioms knows_sign
#print axioms zero_report
end
end Sealed.Rate

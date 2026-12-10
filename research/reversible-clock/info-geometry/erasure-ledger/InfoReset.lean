import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InfoReset
open Finset

/-- Weighted log-ratio cancellation underpinning the finite KL access identity.
    Zero mass cells are allowed, and do not require a reference. -/
theorem weightedLogChain {m p q r : ℝ} (hm : 0 ≤ m)
    (hp : 0 < m → 0 < p) (hq : 0 < m → 0 < q) (hr : 0 < m → 0 < r) :
    m*Real.log (p/r) = m*Real.log (p/q)+m*Real.log (q/r) := by
  rcases eq_or_lt_of_le hm with h | h
  · simp [← h]
  · rw [Real.log_div (ne_of_gt (hp h)) (ne_of_gt (hr h)),
      Real.log_div (ne_of_gt (hp h)) (ne_of_gt (hq h)),
      Real.log_div (ne_of_gt (hq h)) (ne_of_gt (hr h))]
    ring

theorem weightedLogChainSum {ι : Type*} [Fintype ι] (m p q r : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i)
    (hp : ∀ i, 0 < m i → 0 < p i) (hq : ∀ i, 0 < m i → 0 < q i)
    (hr : ∀ i, 0 < m i → 0 < r i) :
    (∑ i, m i*Real.log (p i/r i)) =
      (∑ i, m i*Real.log (p i/q i))+(∑ i, m i*Real.log (q i/r i)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact weightedLogChain (hm i) (hp i) (hq i) (hr i)

/-- Finite-dimensional accounting for a local noisy reset; HC/HB are before/after
    conditional entropies relative to accessible/full side information. -/
theorem hiddenLoss {HC HC' HB HB' I I' : ℝ}
    (h : HC=HB+I) (h' : HC'=HB'+I') :
    HC-HC' = (HB-HB')+(I-I') := by linarith

/-- Cancellation of unchanged retained-reference entropy. -/
theorem unchangedSide {HS HS' HB HB' ref : ℝ}
    (joint : HS=ref+HB) (joint' : HS'=ref+HB') :
    HS-HS'=HB-HB' := by linarith

structure Step where
  before : ℝ
  after : ℝ
  localCharge : ℝ
  fee : ℝ
  ledger : localCharge = before-after+fee

inductive Trace : ℝ → ℝ → List Step → Prop
| nil (a : ℝ) : Trace a a []
| cons {a b c : ℝ} {s : Step} {tl : List Step} :
    s.before=a → s.after=b → Trace b c tl → Trace a c (s::tl)

theorem telescope {a b : ℝ} {tr : List Step} (h : Trace a b tr) :
    (tr.map Step.localCharge).sum = a-b+(tr.map Step.fee).sum := by
  induction h with
  | nil => simp
  | @cons a b c s tl hb ha _ ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [s.ledger,hb,ha,ih]
    ring

theorem sumNonneg (l : List ℝ) (h : ∀ x∈l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ah := h a (by simp)
    have th : ∀ x∈tl, 0≤x := by intro x hx; exact h x (by simp [hx])
    exact add_nonneg ah (ih th)

theorem endpointBound {a b : ℝ} {tr : List Step} (h : Trace a b tr)
    (fee : ∀ s∈tr, 0 ≤ s.fee) :
    a-b≤(tr.map Step.localCharge).sum := by
  rw [telescope h]
  have hn : 0≤(tr.map Step.fee).sum := by
    apply sumNonneg
    intro x hx
    rcases List.mem_map.1 hx with ⟨s,hs,rfl⟩
    exact fee s hs
  linarith

theorem sumZeroIff (l : List ℝ) (h : ∀ x∈l, 0 ≤ x) :
    l.sum=0 ↔ ∀ x∈l, x=0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ah := h a (by simp)
    have th : ∀ x∈tl, 0≤x := by intro x hx; exact h x (by simp [hx])
    have nh := sumNonneg tl th
    constructor
    · intro all x hx
      rw [List.sum_cons] at all
      have az : a=0 := by linarith
      have tz : tl.sum=0 := by linarith
      rcases List.mem_cons.1 hx with rfl | hx
      · exact az
      · exact (ih th).1 tz x hx
    · intro all
      have az := all a (by simp)
      have tz := (ih th).2 (by intro x hx; exact all x (by simp [hx]))
      simp [az,tz]

/-- A randomized lossless access table can choose any nonempty output support,
    but output supports must be disjoint across distinct posterior types. -/
theorem posteriorAddress [Finite β] [Fintype γ] [Fintype ω]
    (p : β → γ) (surj : Function.Surjective p)
    (supp : β → Set ω) (nonempty : ∀ b, (supp b).Nonempty)
    (lossless : ∀ {b b' c}, c∈supp b → c∈supp b' → p b=p b') :
    Fintype.card γ ≤ Fintype.card ω := by
  classical
  choose rep hrep using surj
  choose code hcode using nonempty
  apply Fintype.card_le_of_injective (fun g => code (rep g))
  intro g g' same
  change code (rep g) = code (rep g') at same
  have other : code (rep g) ∈ supp (rep g') := by rw [same]; exact hcode _
  have h := lossless (hcode (rep g)) other
  simpa only [hrep] using h

def canonicalSupport (p : β → γ) (b : β) : Set γ := {p b}

theorem canonicalLossless (p : β → γ) {b b' : β} {c : γ}
    (h : c∈canonicalSupport p b) (h' : c∈canonicalSupport p b') :
    p b=p b' := by simpa [canonicalSupport] using h.symm.trans h'

/-- Exact entropy-vs-heat ledger for a finite bath: use bath Gibbs/free-energy
    identity, joint entropy invariance and mutual-information definitions. -/
theorem heatLedger {H H' B B' Joint Joint' I I' d d' betaQ : ℝ}
    (inv : Joint=Joint') (corr : Joint=H+B-I) (corr' : Joint'=H'+B'-I')
    (gibbs : betaQ=B'-B+d'-d) :
    betaQ=H-H'+(I'-I)+(d'-d) := by linarith

/-- Controlled joint reversibility and independent initial bath imply that
    inaccessible-reference information lost from A is in the spent bath. -/
theorem bathLeak {input output leak joint : ℝ}
    (start : joint=input) (finish : joint=output+leak) :
    input-output=leak := by linarith

theorem finiteBathNoExact {states bath : ℕ} (h : 1 < states) (hb : 0 < bath) :
    bath < states*bath := by
  calc
    bath = 1*bath := (one_mul _).symm
    _ < states*bath := Nat.mul_lt_mul_of_pos_right h hb

theorem swapsOpposite {gap eps : ℝ} (hg : 0<gap) (hp : 0<eps) (hq : eps<1/2) :
    0 < (1/2-eps)*gap ∧ -eps*gap<0 ∧
      (1/2-eps)*gap-(-eps*gap)=gap/2 := by
  constructor; exact mul_pos (sub_pos.mpr hq) hg
  constructor
  · nlinarith only [mul_pos hg hp]
  · ring

/-- If randomized access is a mixture of deterministic tables, and conditioning
    on the table lowers cost, one deterministic table meets the mixture benchmark. -/
theorem someTable {ι : Type*} [Fintype ι] [Nonempty ι] (w f : ι → ℝ) (price : ℝ)
    (nonneg : ∀ i, 0≤w i) (norm : (∑ i, w i)=1)
    (avg : (∑ i, w i*f i)≤price) :
    ∃ i, f i≤price := by
  classical
  by_contra! h
  have existsPositive : ∃ i, 0<w i := by
    by_contra! bad
    have zero : (∑ i, w i)=0 := Finset.sum_eq_zero (by
      intro x _; exact le_antisymm (bad x) (nonneg x))
    linarith
  obtain ⟨p,hp⟩ := existsPositive
  have strict : (∑ i, w i*price) < (∑ i, w i*f i) := by
    apply Finset.sum_lt_sum
    · intro i _; exact mul_le_mul_of_nonneg_left (le_of_lt (h i)) (nonneg i)
    · exact ⟨p,Finset.mem_univ p,mul_lt_mul_of_pos_left (h p) hp⟩
  rw [← Finset.sum_mul, norm, one_mul] at strict
  linarith

end InfoReset
#print axioms InfoReset.weightedLogChain
#print axioms InfoReset.weightedLogChainSum
#print axioms InfoReset.hiddenLoss
#print axioms InfoReset.unchangedSide
#print axioms InfoReset.telescope
#print axioms InfoReset.sumNonneg
#print axioms InfoReset.endpointBound
#print axioms InfoReset.sumZeroIff
#print axioms InfoReset.posteriorAddress
#print axioms InfoReset.canonicalLossless
#print axioms InfoReset.heatLedger
#print axioms InfoReset.bathLeak
#print axioms InfoReset.finiteBathNoExact
#print axioms InfoReset.swapsOpposite
#print axioms InfoReset.someTable


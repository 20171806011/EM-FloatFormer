import OldNoise
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
namespace Q4OldNoise
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
/-- Every value in a sum of symmetric bounded-error intervals is achievable. -/
theorem bounded_sum_attained (A : Finset I) (r : I → R) (s : R)
    (hr : ∀ i ∈ A, 0 ≤ r i) (hs : |s| ≤ ∑ i ∈ A, r i) :
    ∃ q : I → R, (∀ i ∈ A, |q i| ≤ r i) ∧ ∑ i ∈ A, q i = s := by
  let D := ∑ i ∈ A, r i
  have hd : 0 ≤ D := Finset.sum_nonneg hr
  by_cases hz : D = 0
  · have h := abs_le.mp hs
    have sg : s = 0 := le_antisymm (hz ▸ h.2) (by have k := h.1; change -D ≤ s at k; rw [hz,neg_zero] at k; exact k)
    exact ⟨fun _ => 0, by simpa using hr, by simp [sg]⟩
  · have hp : 0 < D := lt_of_le_of_ne hd (Ne.symm hz)
    refine ⟨fun i => (s/D)*r i, ?_, ?_⟩
    · intro i hi
      rw [abs_mul, abs_of_nonneg (hr i hi), abs_div, abs_of_nonneg hd]
      exact mul_le_of_le_one_left (hr i hi) ((div_le_one₀ hp).mpr hs)
    · rw [← Finset.mul_sum]
      exact div_mul_cancel₀ s hz

def repaired (U : Finset I) (cal : I → R) (e : I) (i : I) : R :=
  cal i - if i=e then (∑ j ∈ U, cal j) else 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem repaired_on (U A : Finset I) (cal : I → R) (e : I) :
    ∑ i ∈ A, repaired U cal e i =
      (∑ i ∈ A, cal i) - if e∈A then (∑ i ∈ U, cal i) else 0 := by
  unfold repaired
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq']

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Closure forces the one unconstrained edge once all other current edges are given. -/
theorem repair_complete (U : Finset I) (cal current : I → R) (e : I)
    (he : e∈U) (hc : ∑ i ∈ U,current i=0)
    (agree : ∀ i ∈ U, i≠e → current i=cal i) :
    ∀ i∈U, current i = repaired U cal e i := by
  intro i hi
  by_cases h : i=e
  · subst i
    have hE : (∑ j ∈ U.erase e,current j) = ∑ j ∈ U.erase e,cal j := by
      exact Finset.sum_congr rfl (fun j hj =>
        agree j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have X := Finset.sum_erase_add U current he
    have Y := Finset.sum_erase_add U cal he
    rw [hE,hc] at X
    simp only [repaired,ite_true]
    linear_combination X - Y
  · simpa [repaired,h] using agree i hi h

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The affine coefficient functions used by the planner depend only on
the designated fault's two membership bits, not its identity. -/
theorem compress_faults (A B : Finset I) (e f : I)
    (ha : e∈A ↔ f∈A) (hb : e∈B ↔ f∈B) (i : I) :
    (((if i∈A then (1:R) else 0) - (if e∈A then 1 else 0)) =
      ((if i∈A then 1 else 0) - (if f∈A then 1 else 0))) ∧
    (((if i∈B then (1:R) else 0) - (if e∈B then 1 else 0)) =
      ((if i∈B then 1 else 0) - (if f∈B then 1 else 0))) := by
  simp only [ha,hb,and_self]

theorem repaired_in_uses_complement (U A : Finset I) (cal : I → R)
    (hA : A ⊆ U) (e : I) (he : e ∈ A) :
    ∑ i ∈ A, repaired U cal e i = -(∑ i ∈ U \ A, cal i) := by
  rw [repaired_on, ite_eq_left he]
  linarith [Finset.sum_sdiff (f:=cal) hA]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem repaired_out_uses_arc (U A : Finset I) (cal : I → R)
    (e : I) (he : e ∉ A) :
    ∑ i ∈ A, repaired U cal e i = ∑ i ∈ A, cal i := by
  simp [repaired_on,he]

def splice (A : Finset I) (x y : I → R) (i : I) : R :=
  if i∈A then x i else y i

/-- Two one-bad-file explanations on opposite sides can share one calibrated box vector,
while preserving both original target answers exactly. -/
theorem splice_preserves_opposite_targets (U A : Finset I) (x y raw r : I → R)
    (e f : I) (hA : A ⊆ U) (he : e ∈ A) (hf : f ∉ A)
    (hx : ∀ i ∈ U, i≠f → |x i-raw i| ≤ r i)
    (hy : ∀ i ∈ U, i≠e → |y i-raw i| ≤ r i) :
    let z := splice A x y
    (∀ i ∈ U, |z i-raw i| ≤ r i) ∧
    (∑ i ∈ A, repaired U z f i) = (∑ i ∈ A, repaired U x f i) ∧
    (∑ i ∈ A, repaired U z e i) = (∑ i ∈ A, repaired U y e i) := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · intro i hi
    by_cases h : i∈A
    · have hI : i≠f := by intro w; exact hf (w ▸ h)
      simpa [splice,h] using hx i hi hI
    · have hI : i≠e := by intro w; exact h (w.symm ▸ he)
      simpa [splice,h] using hy i hi hI
  · rw [repaired_out_uses_arc U A _ f hf,repaired_out_uses_arc U A _ f hf]
    exact Finset.sum_congr rfl (fun i hi => by simp [splice,hi])
  · rw [repaired_in_uses_complement U A _ hA e he,repaired_in_uses_complement U A _ hA e he]
    congr 1
    exact Finset.sum_congr rfl (fun i hi => by simp [splice,(Finset.mem_sdiff.mp hi).2])

/-- For the same-box repairs, any single-coordinate pair comparison separates no more
than a target arc that contains exactly one of the candidate faults. -/
theorem opposite_targets_dominate_probes (U A B : Finset I) (z : I → R)
    (e f : I) (he : e∈A) (hf : f∉A) :
    |(∑ i ∈ B, repaired U z f i) - (∑ i ∈ B, repaired U z e i)| ≤
      |(∑ i ∈ A, repaired U z f i) - (∑ i ∈ A, repaired U z e i)| := by
  simp only [repaired_on,ite_eq_left he,ite_eq_right hf]
  simp only [sub_zero,sub_sub_cancel]
  by_cases h1 : e∈B <;> by_cases h2 : f∈B <;>
    simp [h1,h2,abs_neg,sub_eq_add_neg,add_assoc,add_left_comm]

/-- For sign-aligned same-branch changes, an arbitrary other arc captures at most
the target's signed total; this applies even to arbitrary subsets of edge indices. -/
theorem signed_cut_dominates (U A B : Finset I) (d : I → R)
    (hA : A ⊆ U) (hB : B ⊆ U)
    (hPlus : ∀ i ∈ A, 0 ≤ d i) (hNeg : ∀ i ∈ U \ A, d i ≤ 0)
    (hZero : ∑ i ∈ U,d i=0) :
    |∑ i ∈ B,d i| ≤ ∑ i ∈ A,d i := by
  have hPosB : ∑ i ∈ B ∩ A,d i ≤ ∑ i ∈ A,d i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i hi _ => hPlus i hi)
  have hsub : B \ A ⊆ U \ A := fun i hi =>
    Finset.mem_sdiff.mpr ⟨hB (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
  have hNegB : ∑ i ∈ U \ A,d i ≤ ∑ i ∈ B \ A,d i :=
    Finset.sum_le_sum_of_subset_of_nonpos hsub (fun i hi _ => hNeg i hi)
  have n : ∑ i ∈ B \ A,d i ≤ 0 := Finset.sum_nonpos (fun i hi => hNeg i (hsub hi))
  have p : 0 ≤ ∑ i ∈ B ∩ A,d i := Finset.sum_nonneg (fun i hi => hPlus i (Finset.mem_inter.mp hi).2)
  have K := Finset.sum_sdiff (f:=d) hA
  have J := Finset.sum_inter_add_sum_sdiff B A d
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The same-branch error change can be made sign-aligned for two ordered linear
interpolants of the bounded symmetric box. -/
theorem monotone_box_change (r a b : R) (hr : 0 ≤ r) (hab : a ≤ b) :
    0 ≤ b*r-a*r := sub_nonneg.mpr (mul_le_mul_of_nonneg_right hab hr)

def boxLine (C : Finset I) (raw r : I → R) (w : R) (i : I) : R :=
  raw i + if i ∈ C then w * r i else 0

/-- Uniform allocation along one branch preserves the prescribed old error box. -/
theorem boxLine_within (C : Finset I) (raw r : I → R) (w : R) (i : I)
    (hw : |w| ≤ 1) (hr : 0 ≤ r i) : |boxLine C raw r w i-raw i| ≤ r i := by
  by_cases h : i∈C
  · have q : boxLine C raw r w i - raw i = w*r i := by
      simp only [boxLine,ite_eq_left h]; linarith
    rw [q,abs_mul,abs_of_nonneg hr]
    exact mul_le_of_le_one_left hr hw
  · simpa [boxLine,h] using hr

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem boxLine_arc (C : Finset I) (raw r : I → R) (w : R) :
    ∑ i ∈ C, boxLine C raw r w i = (∑ i ∈ C, raw i)+w*(∑ i ∈ C,r i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi => by simp [boxLine,hi])

/-- Explicit same-candidate contraction on the effective (nonfault) arc C.
If the real target is the other arc, its difference is the sign reverse by closure. -/
theorem same_fault_line_dominates_probes (U C B : Finset I) (raw r : I → R) (e : I) (a b : R)
    (hab : a ≤ b) (hC : C ⊆ U) (hB : B ⊆ U) (he : e ∈ U) (hEC : e ∉ C)
    (hr : ∀ i ∈ C, 0 ≤ r i) :
    let x := repaired U (boxLine C raw r b) e
    let y := repaired U (boxLine C raw r a) e
    |(∑ i ∈ B,x i)-(∑ i ∈ B,y i)| ≤ (∑ i ∈ C,x i)-(∑ i ∈ C,y i) := by
  dsimp
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  let x := repaired U (boxLine C raw r b) e
  let y := repaired U (boxLine C raw r a) e
  let d : I → R := fun i => x i-y i
  change |∑ i ∈ B,d i| ≤ ∑ i ∈ C,d i
  have cal (i : I) : 0 ≤ boxLine C raw r b i-boxLine C raw r a i := by
    by_cases h : i∈C
    · have hm := monotone_box_change (r i) a b (hr i h) hab
      simp only [boxLine,ite_eq_left h]; linarith
    · simp [boxLine,h]
  apply signed_cut_dominates U C B d hC hB
  · intro i hi
    have hne : i≠e := by intro h; exact hEC (h ▸ hi)
    simpa [d,x,y,repaired,hne] using cal i
  · intro i hi
    have hn := (Finset.mem_sdiff.mp hi).2
    by_cases hei : i=e
    · have hS : (∑ j ∈ U,boxLine C raw r a j) ≤ ∑ j ∈ U,boxLine C raw r b j :=
        Finset.sum_le_sum (fun j _ => sub_nonneg.mp (cal j))
      simp only [d,x,y,repaired,hei,ite_true,boxLine,ite_eq_right hEC,add_zero]
      dsimp [boxLine] at hS
      linarith
    · simp [d,x,y,repaired,hei,boxLine,hn]
  · simp [d,x,y,Finset.sum_sub_distrib,repaired_on,he]

theorem common_report_after_contraction (probeX probeY targetX targetY etaDirect etaActual : R)
    (htarget : |targetX-targetY| ≤ 2*etaDirect) (hEta : etaDirect ≤ etaActual)
    (hContraction : |probeX-probeY| ≤ |targetX-targetY|) :
    ∃ o : R, |probeX-o|≤etaActual ∧ |probeY-o|≤etaActual := by
  apply (common_report_iff probeX probeY etaActual).mpr
  linarith

section Policy
variable {W Q : Type*}

/-- Compatibility for a common actual transcript of a deterministic adaptive menu policy. -/
def fits (read : W → Q → R) (eta : Q → R) (pick : List R → Q)
    (w : W) (history : List R) : List R → Prop
  | [] => True
  | o :: os => |read w (pick history)-o| ≤ eta (pick history) ∧
    fits read eta pick w (history++[o]) os

theorem shared_adaptive_transcript (read : W → Q → R) (eta : Q → R)
    (pick : List R → Q) (w1 w2 : W)
    (h : ∀ q, |read w1 q-read w2 q| ≤ 2*eta q) (n : ℕ) (prior : List R) :
    ∃ os : List R, os.length=n ∧ fits read eta pick w1 prior os ∧ fits read eta pick w2 prior os := by
  induction n generalizing prior with
  | zero => exact ⟨[],rfl,trivial,trivial⟩
  | succ n ih =>
    obtain ⟨o,ho1,ho2⟩ := (common_report_iff (read w1 (pick prior)) (read w2 (pick prior)) (eta (pick prior))).mpr (h _)
    obtain ⟨tail,ht,hy1,hy2⟩ := ih (prior++[o])
    exact ⟨o::tail,by simp [ht],⟨ho1,hy1⟩,⟨ho2,hy2⟩⟩
end Policy

#print axioms bounded_sum_attained
#print axioms repair_complete
#print axioms compress_faults
#print axioms repaired_on
#print axioms repaired_in_uses_complement
#print axioms repaired_out_uses_arc
#print axioms splice_preserves_opposite_targets
#print axioms opposite_targets_dominate_probes
#print axioms signed_cut_dominates
#print axioms monotone_box_change
#print axioms boxLine_within
#print axioms boxLine_arc
#print axioms same_fault_line_dominates_probes
#print axioms common_report_after_contraction
#print axioms shared_adaptive_transcript
end Q4OldNoise

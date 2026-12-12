import Boxes
namespace Sealed.Rate
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [Fintype Ω]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {δ : R} {E : Draw I U Ω} {D : Decoder I U} {μ : Law Ω R}

theorem miss_risk (h : marginal μ E D δ) (x : World I) (i : I) :
    prob μ (fun w => i∈missed (pick D (message (E w) x)) x)≤δ := by
  have a := h.2 x (fun _ => false) i
  exact (prob_mono μ (fun w b => mt (zero_report (h.1 w) x i).mp
    ((missed_mem i).mp b))).trans a

/-- No averaging assumption on the indices. Test the same per-index risk
guarantees against any nonnegative integer prices chosen for this old world. -/
theorem priced (h : marginal μ E D δ) (x : World I) (price : I → ℕ) (s : ℕ)
    (each : ∀ w, s≤∑ i∈missed (pick D (message (E w) x)) x, price i) :
    (s:R)≤δ*(↑(∑ i, price i) : R) := by
  let bad (w : Ω) (i : I) := i∈missed (pick D (message (E w) x)) x
  have localBound (w : Ω) : (s:R)≤∑ i, flag R (bad w i)*↑(price i) := by
    have u := Nat.cast_le (α:=R) |>.mpr (each w)
    rw [Nat.cast_sum] at u
    have filter : (univ.filter (bad w))=missed (pick D (message (E w) x)) x := by
      ext i;simp [bad]
    calc
      (s:R) ≤ ∑ i∈univ.filter (bad w), (price i:R) := by rw [filter];exact u
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases e : bad w i <;> unfold bad at e ⊢ <;> simp [flag,e]
  calc
    (s:R) = ∑ w, μ.weight w * (s:R) := by rw [←sum_mul,μ.total,one_mul]
    _ ≤ ∑ w, μ.weight w * (∑ i, flag R (bad w i)*↑(price i)) :=
      sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (localBound w) (μ.nonneg w))
    _ = ∑ i, prob μ (fun w => bad w i)*↑(price i) := by
      simp only [prob,mul_sum,←mul_assoc]
      rw [sum_comm]
      simp only [sum_mul]
    _ ≤ ∑ i, δ*↑(price i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (miss_risk h x i) (Nat.cast_nonneg _)
    _ = _ := by rw [←mul_sum,Nat.cast_sum]

theorem radius (h : marginal μ E D δ) (x : World I) (k : ℕ)
    (cut : δ*Fintype.card I < (k:R)+1) :
    ∃ w, (missed (pick D (message (E w) x)) x).card≤k := by
  by_contra! high
  have low := priced h x (fun _ => 1) (k+1) (fun w => by simpa using (Nat.succ_le_of_lt (high w)))
  simp at low
  exact not_lt_of_ge low cut

variable [Fintype U]

theorem price_two (val : U → Bool) (book : U → I → Slot) (x : World I) (u : U)
    (e : val u=x.1) (no : ¬inside (val u) (book u) x) :
    2≤∑ i∈missed (book u) x, (1+neighbors val book x i) := by
  have pos : 0<(missed (book u) x).card := by
    rw [card_pos,nonempty_iff_ne_empty]
    exact fun empty => no (empty_box.mpr ⟨e,empty⟩)
  by_cases one : (missed (book u) x).card=1
  · obtain ⟨i,g⟩ := card_eq_one.mp one
    rw [g,sum_singleton]
    have a := one_neighbor (bk:=book) (val:=val) e g
    omega
  · rw [sum_add_distrib]
    simp
    omega

theorem local_incidence (h : marginal μ E D δ) (a : I) (x : World I)
    (L : ℕ) (nonneg : 0≤δ) (cut : δ*↑(Fintype.card I+L-1)<(2:R)) :
    L≤L*(∑ u,flag ℕ (inside (sign D a u) (pick D u) x))+
      ∑ i, neighbors (sign D a) (pick D) x i := by
  by_cases full : ∃ u, inside (sign D a u) (pick D u) x
  · obtain ⟨u,e⟩ := full
    have v := single_le_sum
      (f:=fun z => flag ℕ (inside (sign D a z) (pick D z) x))
      (fun _ _ => Nat.zero_le _) (mem_univ u)
    rw [flag_yes e] at v
    exact le_trans (by simpa using Nat.mul_le_mul_left L v) (Nat.le_add_right ..)
  · push Not at full
    have lo := priced h x (fun i => 1+neighbors (sign D a) (pick D) x i) 2
      (fun w => price_two _ _ _ _ (knows_sign (h.1 w) x a) (full _))
    have rewrite : (∑ i, (1+neighbors (sign D a) (pick D) x i)) =
        Fintype.card I+∑ i, neighbors (sign D a) (pick D) x i := by simp [sum_add_distrib]
    rw [rewrite,Nat.cast_ofNat] at lo
    by_contra! fail
    have t : Fintype.card I+∑ i, neighbors (sign D a) (pick D) x i≤
        Fintype.card I+L-1 := by omega
    exact not_lt_of_ge (lo.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t) nonneg)) cut

#print axioms miss_risk
#print axioms priced
#print axioms radius
#print axioms price_two
#print axioms local_incidence
end
end Sealed.Rate

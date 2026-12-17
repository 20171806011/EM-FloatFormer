import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

namespace Q15BlindLedger
open Finset

structure Table where
  both : ℕ
  onlyA : ℕ
  onlyB : ℕ
  neither : ℕ

def Table.listed (t : Table) : ℕ := t.both+t.onlyA+t.onlyB
def Table.cross (t : Table) : ℕ := t.onlyA*t.onlyB
def Table.size (t : Table) : ℕ := t.listed+t.neither

/-- A provenance certificate contributes fixed disjoint known-yes and
known-no portions among the double-unregistered records. -/
def compatible (m yes no u : ℕ) : Prop := yes≤u ∧ u+no≤m

def recordCompletion (m yes no : ℕ) (s : Finset ℕ) : Prop :=
  range yes ⊆ s ∧ s ⊆ range (m-no)

theorem canonical_finite_completion (m y n u : ℕ) (H : compatible m y n u) :
    ∃ s : Finset ℕ, recordCompletion m y n s ∧ s.card=u := by
  exact ⟨range u,⟨range_subset_range.mpr H.1,range_subset_range.mpr (by unfold compatible at H; omega)⟩,card_range _⟩

theorem any_finite_completion_counts (m y n : ℕ) (hn : n≤m)
    (s : Finset ℕ) (H : recordCompletion m y n s) :
    compatible m y n s.card := by
  have e := card_le_card H.1
  have f := card_le_card H.2
  rw [card_range] at e f
  exact ⟨e,by omega⟩

/-- The two rational association bounds are given as numerator/denominator
pairs and deliberately expressed without division by the singleton cells. -/
def boundedCross (t : Table) (loN loD hiN hiD u : ℕ) : Prop :=
  loN*t.cross≤(loD*t.both)*u ∧ (hiD*t.both)*u≤hiN*t.cross

def ceiling (n d : ℕ) : ℕ := (n+(d-1))/d

theorem ceiling_iff (n d u : ℕ) (hd : 0<d) : ceiling n d≤u ↔ n≤d*u := by
  have e : ceiling n d≤u ↔ (n+(d-1))/d < u+1 := by unfold ceiling; omega
  rw [e,Nat.div_lt_iff_lt_mul hd,Nat.add_mul,Nat.mul_comm u d]
  omega

theorem interval_closed_box (t : Table) (a b l m h n u : ℕ)
    (hc : 0<t.both) (hm : 0<m) (hn : 0<n) :
    (compatible t.neither a b u ∧ boundedCross t l m h n u) ↔
      max a (ceiling (l*t.cross) (m*t.both)) ≤ u ∧
      u ≤ min (t.neither-b) ((h*t.cross)/(n*t.both)) ∧ b≤t.neither := by
  have mp : 0<m*t.both := Nat.mul_pos hm hc
  have np : 0<n*t.both := Nat.mul_pos hn hc
  rw [max_le_iff,le_min_iff,ceiling_iff _ _ _ mp,Nat.le_div_iff_mul_le np,
      mul_comm u (n*t.both)]
  unfold compatible boundedCross
  omega

theorem association_zero_overlap (t : Table) (l m h n u : ℕ) (hv : t.both=0) :
    boundedCross t l m h n u ↔ l*t.cross=0 := by
  simp [boundedCross,hv]

theorem association_no_exclusive_but_overlap (t : Table) (l m h n u : ℕ)
    (hc : 0<t.both) (hn : 0<n) (hv : t.cross=0) :
    boundedCross t l m h n u ↔ u=0 := by
  unfold boundedCross
  simp [hv, Nat.ne_of_gt hc, Nat.ne_of_gt hn]

theorem without_upper_bound_no_exclusives_uninformative (t : Table) (l m u : ℕ)
    (hv : t.cross=0) : l*t.cross≤(m*t.both)*u := by simp [hv]

theorem sharp_integer_attainment (t : Table) (a b l m h n : ℕ)
    (hc : 0<t.both) (hm : 0<m) (hn : 0<n) (hb : b≤t.neither)
    (e : max a (ceiling (l*t.cross) (m*t.both)) ≤
       min (t.neither-b) ((h*t.cross)/(n*t.both))) :
    ∃ s t' : Finset ℕ,
      recordCompletion t.neither a b s ∧ boundedCross t l m h n s.card ∧
        s.card=max a (ceiling (l*t.cross) (m*t.both)) ∧
      recordCompletion t.neither a b t' ∧ boundedCross t l m h n t'.card ∧
        t'.card=min (t.neither-b) ((h*t.cross)/(n*t.both)) := by
  let L := max a (ceiling (l*t.cross) (m*t.both))
  let U := min (t.neither-b) ((h*t.cross)/(n*t.both))
  have hu : compatible t.neither a b U ∧ boundedCross t l m h n U :=
    (interval_closed_box t a b l m h n U hc hm hn).mpr ⟨e,le_rfl,hb⟩
  have hl : compatible t.neither a b L ∧ boundedCross t l m h n L :=
    (interval_closed_box t a b l m h n L hc hm hn).mpr ⟨le_rfl,e,hb⟩
  obtain ⟨s,hs,es⟩ := canonical_finite_completion _ _ _ _ hl.1
  obtain ⟨f,hf,ef⟩ := canonical_finite_completion _ _ _ _ hu.1
  exact ⟨s,f,hs,es ▸ hl.2,es,hf,ef ▸ hu.2,ef⟩

#print axioms canonical_finite_completion
#print axioms any_finite_completion_counts
#print axioms ceiling_iff
#print axioms interval_closed_box
#print axioms association_zero_overlap
#print axioms association_no_exclusive_but_overlap
#print axioms without_upper_bound_no_exclusives_uninformative
#print axioms sharp_integer_attainment
end Q15BlindLedger

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Q4Cut
section Group
variable {V G R : Type*} [AddCommGroup G]

def diff (x : V → G) (e : V×V) := x e.2-x e.1
def shifted (s : V→Bool) (a : G) : V→G := fun x => if s x then a else 0

theorem diff_agree_iff_level (x y : V→G) (u v : V) :
    diff y (u,v)=diff x (u,v) ↔ y u-x u=y v-x v := by
  unfold diff
  dsimp only
  constructor <;> intro h
  · calc y u-x u = (y v-x v)-((y v-y u)-(x v-x u)) := by abel
         _ = _ := by rw [h,sub_self,sub_zero]
  · calc y v-y u = (x v-x u)+((y v-x v)-(y u-x u)) := by abel
         _ = _ := by rw [h,sub_self,add_zero]

/-- Cut-supported counterworlds do not alter any measured edge on one side. -/
theorem witness_inside (s : V→Bool) (a : G) (u v : V) (h : s u=s v) :
    diff (shifted s a) (u,v)=0 := by
  simp [diff,shifted,h]

theorem witness_cross (s : V→Bool) (a : G) (u v : V) (ha : a≠0) (h : s u≠s v) :
    diff (shifted s a) (u,v)≠0 := by
  cases hu : s u <;> cases hv : s v <;> simp_all [diff,shifted]

/-- A whole-file transcript can be pulled from one of two coherent worlds
record by record, rather than selecting different records for different tones. -/
theorem mix_transcript {Ω : Type*} (x y : R→Ω) (a b : R→Prop)
    [DecidablePred a] (h : ∀ r, ¬a r → ¬b r → x r=y r) :
    ∃ old : R→Ω, (∀ r, ¬a r → old r=x r) ∧ (∀ r, ¬b r → old r=y r) := by
  refine ⟨fun r => if a r then y r else x r,?_,?_⟩
  · intro r hr
    simp [hr]
  · intro r hb
    by_cases ha : a r
    · simp [ha]
    · simp [ha,h r ha hb]

/-- For a target pair at one tone, sufficiency of the grouped cut criterion.
A record's footprint can have several edges. Using this result per tone
does not assume those records fail independently. -/
theorem target_cut_certificate [DecidableEq V] [DecidableEq R] [DecidableEq G]
    (old : Finset R) (foot : R→Finset (V×V)) (current : Finset (V×V))
    (rx : R→V×V→G) (badX badY : Finset R) (f : ℕ)
    (x y : V→G) (a b : V) (hx : badX.card≤f) (hy : badY.card≤f)
    (hT : ∀ e∈current, diff x e=diff y e)
    (hX : ∀ r∈old, r∉badX → ∀ e∈foot r, diff x e=rx r e)
    (hY : ∀ r∈old, r∉badY → ∀ e∈foot r, diff y e=rx r e)
    (hcut : ∀ s : V→Bool, s a≠s b →
      (∀ e∈current, s e.1=s e.2) →
      2*f < (old.filter (fun r => ∃ e∈foot r, s e.1≠s e.2)).card) :
    diff x (a,b)=diff y (a,b) := by
  classical
  by_contra hn
  let s : V→Bool := fun v => decide (y v-x v=y a-x a)
  have hsep : s a≠s b := by
    have hd : y a-x a≠y b-x b := by
      intro he
      exact hn ((diff_agree_iff_level x y a b).mpr he).symm
    simp [s,Ne.symm hd]
  have lifted (e : V×V) (he : diff x e=diff y e) : s e.1=s e.2 := by
    have hh := (diff_agree_iff_level x y e.1 e.2).mp he.symm
    simp [s,hh]
  have cnt := hcut s hsep (fun e he => lifted e (hT e he))
  have hsub : (old.filter fun r => ∃ e∈foot r, s e.1≠s e.2) ⊆ badX∪badY := by
    intro r hr
    obtain ⟨hol,e,heFoot,hs⟩ := Finset.mem_filter.mp hr
    by_contra hnR
    have nx : r∉badX := fun hh => hnR (Finset.mem_union.mpr (Or.inl hh))
    have ny : r∉badY := fun hh => hnR (Finset.mem_union.mpr (Or.inr hh))
    exact hs (lifted e ((hX r hol nx e heFoot).trans (hY r hol ny e heFoot).symm))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le badX badY
  omega
end Group

/-- Number of components, and the global lower bound on trusted purchase count. -/
theorem component_purchase_lower (n f k m : ℕ) (hc : k=1 ∨ k*(f+1)≤n)
    (hpart : n≤k+m) :
    n-max 1 (n/(f+1))≤m := by
  have H : k≤max 1 (n/(f+1)) := by
    rcases hc with eq|le
    · exact eq ▸ le_max_left _ _
    · have hf : 0<f+1 := by omega
      have hold := (Nat.le_div_iff_mul_le hf).mpr (by simpa [Nat.mul_comm] using le)
      exact hold.trans (le_max_right _ _)
  omega

/-- When a proper trusted component has only s vertices, it cannot force
more than 2s ring records to cross; robust separation needs f+1 vertices. -/
theorem ring_component_size (s f edges : ℕ) (hb : edges≤2*s) (hr : 2*f<edges) :
    f+1≤s := by omega

/-- A nonconstant round has at least two transitions; f+1 such rounds
make the cut strong enough, even for shared whole-record mismatches. -/
theorem repeated_cut_strength (f d : ℕ) (hd : 2≤d) : 2*f<(f+1)*d := by
  have hh := Nat.mul_le_mul_left (f+1) hd
  omega

/-- Post-observation uncertainty is really ambiguous at touching closed
intervals: a midpoint lies in both error ranges. -/
theorem closed_boxes_overlap (y₁ y₂ e : ℚ) (h : y₁≤y₂) (hE : y₂-y₁≤2*e) :
    ∃ q : ℚ, y₁-e≤q ∧ q≤y₁+e ∧ y₂-e≤q ∧ q≤y₂+e := by
  refine ⟨(y₁+y₂)/2,?_,?_,?_,?_⟩ <;> linarith

end Q4Cut
#print axioms Q4Cut.diff_agree_iff_level
#print axioms Q4Cut.witness_inside
#print axioms Q4Cut.witness_cross
#print axioms Q4Cut.mix_transcript
#print axioms Q4Cut.target_cut_certificate
#print axioms Q4Cut.component_purchase_lower
#print axioms Q4Cut.ring_component_size
#print axioms Q4Cut.repeated_cut_strength
#print axioms Q4Cut.closed_boxes_overlap

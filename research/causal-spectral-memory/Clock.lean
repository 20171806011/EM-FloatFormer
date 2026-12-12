import Pulse
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

noncomputable section
open Finset
namespace Spectral

variable {I M X A Y : Type} {k D : ℕ}

section
variable [Fintype I]

/-- Track where the marks occur. No finiteness assumption on the absolute clock. -/
theorem hit_marks (C : Counting I M k D) (p : I → ℕ) (hp : ∀ i, p i ≤ k) :
    ∃ S : Finset M, (∀ m ∈ S, floorVec C m = p ∧ ∃ t < k, ∃ x, C.atCut t m x) ∧
      k - Fintype.card I * D ≤ S.card := by
  obtain ⟨m, x, S, h, hl, hs, he⟩ := marks C p hp k le_rfl
  refine ⟨S,hs,?_⟩
  have hf : (∑ i, x i) ≤ ∑ i, (p i + D) := by
    apply sum_le_sum
    intro i _
    obtain ⟨y, hy, hiy⟩ := floor_attained C h i
    exact (C.finish h hy i).trans (Nat.add_le_add_right (hiy.le.trans (hl i)) D)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hf
  omega

/-- Start the same challenge after each of k different numbers of resets.
    At one absolute date each name can serve only one relative age. -/
theorem staggered_bound [Fintype M] (hk : 0 < k)
    (C : Fin k → Counting I (ℕ × M) k D)
    (date : ∀ {s t m x}, (C s).atCut t m x → m.1 = s.val + (k+t))
    (sep : ∀ {s r t u m x y}, (C s).atCut t m x → (C r).atCut u m y → t = u) :
    (k+1)^Fintype.card I * (k - Fintype.card I * D) ≤ 2 * Fintype.card M := by
  classical
  let P := Fin k × (I → Fin (k+1))
  let val := fun p : P => fun i => (p.2 i).val
  choose S hs hcard using fun p : P => hit_marks (C p.1) (val p)
    (fun i => Nat.le_of_lt_succ (p.2 i).isLt)
  have hd : (↑(univ : Finset P) : Set P).PairwiseDisjoint S := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro m hm hn
    obtain ⟨he,t,_,x,hx⟩ := hs p m hm
    obtain ⟨hf,u,_,y,hy⟩ := hs q m hn
    have hu := sep hx hy
    have h₁ := date hx
    have h₂ := date hy
    have h : p.1 = q.1 := Fin.ext (by omega)
    rw [h] at he
    exact hpq (Prod.ext h (funext fun i => Fin.ext (congrFun (he.symm.trans hf) i)))
  have incl : univ.biUnion S ⊆ Ico k (3*k) ×ˢ (univ : Finset M) := by
    intro m hm
    obtain ⟨p,_,h⟩ := mem_biUnion.mp hm
    obtain ⟨_,t,ht,x,hx⟩ := hs p m h
    have he := date hx
    exact mem_product.mpr ⟨mem_Ico.mpr (by omega),mem_univ _⟩
  have h0 := sum_le_sum (s := (univ : Finset P)) (fun p _ => hcard p)
  rw [← card_biUnion hd, sum_const, card_univ, nsmul_eq_mul] at h0
  have hh := h0.trans (card_le_card incl)
  have he : Fintype.card P = k * (k+1)^Fintype.card I := by simp [P]
  rw [he, Nat.cast_id, card_product, Nat.card_Ico, card_univ, show 3*k-k = k*2 by omega,
    Nat.mul_assoc, Nat.mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh hk

end


/-- Clock s means that s resets have already occurred. The old registers after
    those resets need not be equal at different dates. -/
structure Timed (I M A : Type) where
  initial : ℕ → M
  tick : ℕ → M → Bits I → M
  output : ℕ → M → A

def started (P : Timed I M A) (s : ℕ) : Machine (Bits I) (ℕ × M) A where
  start := (s,P.initial s)
  step u b := (u.1+1,P.tick u.1 u.2 b)
  plan u := P.output u.1 u.2

theorem started_date (P : Timed I M A) (s : ℕ) (v : List (Bits I)) :
    (state (started P s) v).1 = s + v.length := by
  induction v using List.reverseRecOn with
  | nil => simp only [state,advance_nil,started,List.length_nil,Nat.add_zero]
  | append_singleton v b ih =>
    unfold state at *
    rw [advance_append]
    change (advance (started P s).step (started P s).start v).1 + 1 = _
    rw [ih,List.length_append,List.length_singleton,Nat.add_assoc]

section
variable [PseudoMetricSpace Y]
variable (E : Experiment X Y A) (F : X → Bits I → X) (x₀ : X)
    (P : Timed I M A) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ s : Fin k, Succeeds F x₀ E.regret (started P s.val) (E.lo*r^2))
    (sep : ∀ v w, List.length v = 2*k → 2*k < List.length w → List.length w ≤ 3*k →
      2*r < dist (E.target (advance F x₀ v)) (E.target (advance F x₀ w)))
    (spanCap : ∀ v w, List.length v = 2*k → List.length w = 2*k →
      dist (E.target (advance F x₀ v)) (E.target (advance F x₀ w)) ≤ 2*r →
      ∀ i, counts v i ≤ counts w i + D)

include hr hs sep in
theorem clock_order {s q : Fin k} {t u m x y}
    (ht : Layer (started P s.val) k t m x)
    (hu : Layer (started P q.val) k u m y) : t ≤ u := by
  obtain ⟨ht,v,hv,hm,_⟩ := ht
  obtain ⟨hu,w,hw,hn,_⟩ := hu
  by_contra! hne
  let z := List.replicate (k-u) (pad (fun _ : I => 0))
  have hl : z.length = k-u := by simp [z]
  have h1 : (w++z).length = 2*k := by rw [List.length_append]; omega
  have h2 : 2*k < (v++z).length := by rw [List.length_append]; omega
  have h3 : (v++z).length ≤ 3*k := by rw [List.length_append]; omega
  have he : state (started P q.val) (w++z) = state (started P s.val) (v++z) := by
    unfold state at *
    rw [advance_append,advance_append,hm,hn]
    rfl
  have hloss := hs q (w++z)
  rw [he] at hloss
  have hc := common_plan E _ _ _ hr hloss (hs s (v++z))
  exact (not_lt.mpr hc) (sep _ _ h1 h2 h3)

include E F x₀ P hr hs sep spanCap in
theorem clock_lower [Fintype I] [Fintype M] (hk : 0 < k) :
    (k+1)^Fintype.card I * (k-Fintype.card I * D) ≤ 2 * Fintype.card M := by
  apply staggered_bound hk (fun s => countSystem E F x₀ (started P s.val) hr (hs s) sep spanCap)
  · intro s t m x h
    change Layer _ _ _ _ _ at h
    obtain ⟨_,v,hv,he,_⟩ := h
    rw [←he,started_date,hv]
  · intro s q t u m x y hx hy
    exact le_antisymm (clock_order E F x₀ P hr hs sep (s:=s) (q:=q) hx hy)
      (clock_order E F x₀ P hr hs sep (s:=q) (q:=s) hy hx)

end

end Spectral

#print axioms Spectral.hit_marks
#print axioms Spectral.staggered_bound
#print axioms Spectral.started_date
#print axioms Spectral.clock_order
#print axioms Spectral.clock_lower

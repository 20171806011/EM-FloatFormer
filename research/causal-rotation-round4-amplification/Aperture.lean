import Annuli
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
  Ordered rings of aliases and variable-length path fans.
  The graph argument from Annuli is used, not assumed as an axiom.
-/
namespace Aperture
open Finset RoundFour.Annuli

noncomputable section

/-- For a fixed total length, possible decompositions land on distinct
    ordered pairs of representatives in one thin annulus. -/
def RingFit (I : Finset (ℕ × ℕ)) (S : ℕ) : Prop :=
  ∃ (V : Finset ℕ) (σ b : ℝ) (X Y : ℕ → ℝ) (d : ℕ → ℕ → ℝ)
      (F : ℕ × ℕ → ℕ × ℕ),
    V.card ≤ 5*S ∧ 0 < σ ∧ σ ≤ 1/12 ∧ 0 ≤ b ∧ b ≤ 1 ∧
    (∀ i ∈ V, ∀ j ∈ V, (d i j)^2 = (X j-X i)^2 + (Y j-Y i)^2) ∧
    (∀ i ∈ V, ∀ j ∈ V, 0 ≤ d i j ∧ d i j ≤ 1) ∧
    (∀ i ∈ V, ∀ j ∈ V, i ≠ j → 2*σ < d i j) ∧
    (∀ x ∈ I, (F x).1 ∈ V ∧ (F x).2 ∈ V ∧ |d (F x).1 (F x).2 - b| ≤ 6*σ^3) ∧
    Set.InjOn F I

theorem ring_cap {I : Finset (ℕ × ℕ)} {S : ℕ} (fit : RingFit I S) :
    I.card^2 ≤ 15*(5*S)^3 := by
  classical
  obtain ⟨V,σ,b,X,Y,d,F,hv,hσ,hs,hb,hb1,met,rng,sep,whereF,inj⟩ := fit
  let W := (V ×ˢ V).filter (fun ij => |d ij.1 ij.2 - b| ≤ 6*σ^3)
  have mp : Set.MapsTo F I W := by
    intro x hx
    obtain ⟨l,r,h⟩ := whereF x hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨l,r⟩,h⟩
  have c := card_le_card_of_injOn F mp inj
  have eq : W.card = ∑ z ∈ V, (V.filter fun i => |d i z - b| ≤ 6*σ^3).card := by
    unfold W
    rw [card_filter,sum_product,sum_comm]
    simp only [card_filter]
  rw [eq] at c
  exact (Nat.pow_le_pow_left c 2).trans
    ((annulus_bound hσ hs hb hb1 V X Y d met rng sep).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 3)))

/-- Fixed-total pigeonhole, for all allowed spacer-length pairs. -/
theorem ring_obstruction {S T P : ℕ} (A C : Finset ℕ)
    (ht : 0 < T) (square : S^2 ≤ 4*T) (power : P^4 ≤ S)
    (la : 1024*T < A.card*P) (lc : 1024*T < C.card*P)
    (time : ∀ a ∈ A, ∀ c ∈ C, a+c < T)
    (fit : ∀ i < T, RingFit ((A ×ˢ C).filter (fun v => v.1 + v.2 = i)) S) :
    False := by
  let w := fun i => ((A ×ˢ C).filter fun v => v.1 + v.2 = i).card
  have length : Set.MapsTo (fun x => x.1+x.2 : ℕ × ℕ → ℕ) ↑(A ×ˢ C) (range T) := by
    intro x hx
    obtain ⟨a,c⟩ := mem_product.mp hx
    exact mem_range.mpr (time _ a _ c)
  have total : ∑ i ∈ range T, w i = A.card*C.card := by
    rw [← card_product]
    exact (card_eq_sum_card_fiberwise length).symm
  have cs := sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1 : ℕ)) w
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_range,total] at cs
  have cap := sum_le_card_nsmul (range T) (fun i => (w i)^2) (15*(5*S)^3)
    (fun i hi => ring_cap (fit i (mem_range.mp hi)))
  rw [smul_eq_mul,card_range] at cap
  have upper := cs.trans (Nat.mul_le_mul_left T cap)
  have zz : (1024*T)^2 < (A.card*C.card)*P^2 := by
    have a := Nat.mul_lt_mul_of_pos_left lc (show 0 < 1024*T by positivity)
    have b := Nat.mul_le_mul_right (C.card*P) la.le
    nlinarith
  have z := Nat.mul_lt_mul_of_pos_left zz (by positivity : 0 < (1024*T)^2)
  have z' := Nat.mul_le_mul_right (A.card*C.card*P^2) zz.le
  have hard : (1024*T)^4 < (A.card*C.card)^2 * P^4 := by
    linarith
  have bound := Nat.mul_le_mul upper power
  have sq := Nat.pow_le_pow_left square 2
  have uu := Nat.mul_le_mul_left (T^2) sq
  linarith [show 0 < T^4 by positivity]

/-- Cauchy with all off-diagonal ordered collisions made explicit. -/
theorem energy {ι : Type} [DecidableEq ι] (A : Finset ι) (r : ℕ)
    (F : ι → ℕ) (mp : ∀ x ∈ A, F x < r) :
    A.card^2 ≤ r * (A.card + ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ F p.1 = F p.2)).card) := by
  let n := fun j => (A.filter (fun x => F x = j)).card
  have tot : ∑ j ∈ range r, n j = A.card :=
    (card_eq_sum_card_fiberwise (f:=F) (s:=A) (t:=range r)
      (fun x hx => mem_range.mpr (mp x hx))).symm
  have eq : ∑ j ∈ range r, (n j)^2 =
      A.card + ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ F p.1 = F p.2)).card := by
    have t : ∑ j ∈ range r, (n j)^2 =
        ∑ x ∈ A, ∑ y ∈ A, if F x = F y then 1 else 0 := by
      simp only [n,card_filter,pow_two,sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro x hx
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro y _
      simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,ite_eq_left (mem_range.mpr (mp x hx))]
      by_cases he : F x = F y <;> simp [he,Ne.symm]
    rw [t,card_filter,sum_product]
    have d : A.card = ∑ x ∈ A, ∑ y ∈ A, if x = y then (1:ℕ) else 0 := by
      simp
    rw [d, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro x _
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro y _
    by_cases h : x = y <;> simp [h]
  have cs := sum_mul_sq_le_sq_mul_sq (range r) (fun _ => (1:ℕ)) n
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_range,tot,eq] using cs

/-- A family of actual packet IDs, not necessarily onto all r(d) classes. -/
def Fan (p P : ℕ) (D : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  ∃ F : ℕ → ℕ × ℕ → ℕ,
    (∀ d ∈ D, ∀ v ∈ range p ×ˢ range P, F d v < r d) ∧
    ∀ i ∈ range p ×ˢ range P, ∀ j ∈ range p ×ˢ range P, i ≠ j →
      ∀ d ∈ D, ∀ e ∈ D, F d i = F d j → F e i = F e j → d = e

theorem fan_growth {p P : ℕ} {D : Finset ℕ} {r : ℕ → ℕ}
    (hd : D.Nonempty) (cap : ∀ d ∈ D, 2*r d ≤ D.card)
    (fan : Fan p P D r) : ∃ d ∈ D, p*P ≤ 2*r d := by
  obtain ⟨F,mp,uniq⟩ := fan
  let A := range p ×ˢ range P
  let B (d : ℕ) := (A ×ˢ A).filter (fun v => v.1 ≠ v.2 ∧ F d v.1 = F d v.2)
  have dis : (↑D : Set ℕ).PairwiseDisjoint B := by
    intro d h1 e h2 hne
    apply disjoint_left.mpr
    intro v hv1 hv2
    obtain ⟨hv,h⟩ := mem_filter.mp hv1
    obtain ⟨hi,hj⟩ := mem_product.mp hv
    exact hne (uniq _ hi _ hj h.1 d h1 e h2 h.2 (mem_filter.mp hv2).2.2)
  have total : (∑ d ∈ D, (B d).card) ≤ A.card^2 := by
    rw [← card_biUnion dis,pow_two,← card_product]
    exact card_le_card fun _ h => by
      obtain ⟨d,_,h'⟩ := mem_biUnion.mp h
      exact (mem_filter.mp h').1
  have av : ∑ d ∈ D, D.card * (B d).card ≤ ∑ _d ∈ D, A.card^2 := by
    rw [← mul_sum,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_left _ total
  obtain ⟨d,hd',hc⟩ := exists_le_of_sum_le hd av
  have few := (Nat.mul_le_mul_right (B d).card (cap d hd')).trans hc
  have eo : A.card^2 ≤ r d * (A.card+(B d).card) := energy A (r d) (F d) (mp d hd')
  have e : A.card = p*P := by simp [A]
  refine ⟨d,hd',?_⟩
  rw [← e]
  by_cases h : 0 < A.card
  · apply Nat.le_of_mul_le_mul_right _ h
    linarith
  · omega

end
end Aperture
#print axioms Aperture.ring_cap
#print axioms Aperture.ring_obstruction
#print axioms Aperture.energy
#print axioms Aperture.fan_growth


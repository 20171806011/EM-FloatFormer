import CarryBlockSlots

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n m r s : ℕ} [NeZero n] {x d : ℝ} {p : Law (Fin n)} {h : Fin m → Fin n}

theorem mixed_slots {y f : ℝ} (e : n = r+m) (a : 0 < m) (b : 0 < s) (z : s ≤ r)
    (l : 0 ≤ x) (u : Hits (geometricRow n) p fare 0 h)
    (w : ∀ i, (1/3+x)*cdf (geometricRow n) i-(2/3+x)*cdf p i ≤ d)
    (first : d < frontPrice n x (r-s+1))
    (v : 0 ≤ y) (p' : ∀ i, (1/3+y)*cdf (geometricRow n) i-(2/3+y)*cdf p i ≤ f) :
    s < m ∧ omitPrice n y (r+s-1) ≤ f := by
  by_contra! bad
  have last : m ≤ s ∨ f < omitPrice n y (r+s-1) :=
    or_iff_not_imp_left.mpr (fun k => bad (by omega))
  choose f t using capital_witness e a b z l u w first v p' last
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (capital_disjoint (by omega) (min_le_left _ _) z (t i) (eq.symm ▸ t j))
  have q := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_fin] at q
  omega

theorem split_forced (e : n = r+m) (a : 0 < m) (b : 0 < r)
    (l : 0 ≤ x) (u : Hits (geometricRow n) p fare 0 h)
    (w : ∀ i, (1/3+x)*cdf (geometricRow n) i-(2/3+x)*cdf p i ≤ d) :
    ∃ s, s < min r m ∧ splitPrice n r s x ≤ d := by
  have enough : ∃ t : ℕ, r ≤ t ∨ frontPrice n x (r-t) ≤ d := ⟨r,Or.inl le_rfl⟩
  let s := Nat.find enough
  have g : s ≤ r := Nat.find_min' enough (Or.inl le_rfl)
  have t : r ≤ s ∨ frontPrice n x (r-s) ≤ d := Nat.find_spec enough
  rcases Nat.eq_zero_or_pos s with f|f
  · rw [f] at t
    have c := t.resolve_left (by omega)
    have i : r-1 < n := by omega
    have h := front_single l (⟨r-1,i⟩ : Fin n)
    change omitPrice n x (r-1) ≤ frontPrice n x (r-1+1) at h
    rw [show r-1+1 = r by omega] at h
    exact ⟨0,by omega,max_le c (h.trans c)⟩
  have first : d < frontPrice n x (r-s+1) := by
    have k := Nat.find_min enough (show s-1 < s by omega)
    rw [show r-(s-1) = r-s+1 by omega] at k
    exact lt_of_not_ge (fun v => k (Or.inr v))
  obtain ⟨j,k⟩ := mixed_slots e a f g l u w first l w
  have less : s < r := by
    by_contra! z
    have t₁ : frontPrice n x (r-s+1) ≤ omitPrice n x (r+s-1) := by
      rw [show r-s = 0 by omega]
      apply le_trans _ (omit_mono n l (Nat.zero_le (r+s-1)))
      norm_num [frontPrice,omitPrice]
    exact first.not_ge (t₁.trans k)
  exact ⟨s,lt_min less j,max_le (t.resolve_left less.not_ge) k⟩

theorem report_lower {menu : Pair Bool → Prop}
    (e : n = r+m) (a : 0 < m) (b : 0 < r)
    (l : 0 ≤ x) (v : x < 1/3) (incl : menu (shifted x l v))
    (h : ReportBudget (geometricRow n) fare 0 menu (fun _ => 1/3+d) (Fin m)) :
    ∃ s, s < min r m ∧ splitPrice n r s x ≤ d := by
  rw [report_equivalent geometric_pos fare_strict] at h
  obtain ⟨F,G,g,k⟩ := h
  let p := outputLaw (geometricRow n) F G
  obtain ⟨j,u⟩ := names_needed (q := geometricRow n) (p := p) fare_mono g (fun _ => le_rfl)
  apply split_forced e a b l u
  apply shift_forces l v
  rw [premium,shift_tv]
  exact sub_le_iff_le_add'.mpr (k _ incl (shift_shared l v))

end Carry

#print axioms Carry.mixed_slots
#print axioms Carry.split_forced
#print axioms Carry.report_lower

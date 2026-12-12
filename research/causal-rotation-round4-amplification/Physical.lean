import Ledger

/-!
  The packet-law obligations for rings and fans reduced to elementary
  geometric hypotheses on actual word contributions. Norms are squared;
  a chord bound is input explicitly, with a strict inequality.
-/
namespace Physical
open Finset Aperture
noncomputable section

abbrev V := ℝ × ℝ
def sq (a : V) : ℝ := a.1^2 + a.2^2
def turn (z a : V) : V :=
  (z.1*a.1-z.2*a.2, z.2*a.1+z.1*a.2)

theorem normdiff (a b : V) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : u^2 = sq a) (h2 : v^2 = sq b) : (u-v)^2 ≤ sq (a-b) := by
  have co : a.1*b.1+a.2*b.2 ≤ u*v := by
    have eid : (a.1*b.1+a.2*b.2)^2 + (a.1*b.2-a.2*b.1)^2 = u^2*v^2 := by
      rw [h1,h2]
      dsimp [sq]
      ring
    have h : (a.1*b.1+a.2*b.2)^2 ≤ (u*v)^2 := by
      rw [mul_pow]
      linarith [sq_nonneg (a.1*b.2-a.2*b.1)]
    by_contra! hc
    nlinarith [mul_nonneg hu hv]
  dsimp [sq] at h1 h2 ⊢
  linarith

theorem both (a b c d : V) (σ : ℝ)
    (h1 : sq (a-c) ≤ 8*σ^6) (h2 : sq (b-d) ≤ 8*σ^6) :
    sq ((a-b)-(c-d)) ≤ 32*σ^6 := by
  dsimp [sq] at *
  linarith [sq_nonneg (a.1-c.1+b.1-d.1),sq_nonneg (a.2-c.2+b.2-d.2)]

theorem chord {a z w : V} {σ : ℝ} (h1 : 4*σ^2 < sq a)
    (h2 : 8*σ^4 < sq (z-w)) :
    32*σ^6 < sq (turn z a-turn w a) := by
  have id : sq (turn z a-turn w a) = sq (z-w)*sq a := by
    dsimp [sq,turn]; ring
  rw [id]
  have p : 0 < sq a := by nlinarith [sq_nonneg σ]
  linarith [mul_lt_mul_of_pos_right h2 p,
    mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ 8*σ^4)]

/-- A genuine same-total family with segment endpoints L i and R i.
    Collisions in endpoint labels compare endpoints to one another,
    not only to a cell representative. -/
theorem from_segments {I : Finset (ℕ × ℕ)} {S : ℕ}
    (V0 : Finset ℕ) (σ b : ℝ) (C : ℕ → V) (d : ℕ → ℕ → ℝ)
    (F : ℕ × ℕ → ℕ × ℕ) (L R Z : ℕ × ℕ → V) (v : V)
    (hV : V0.card ≤ 5*S) (p : 0 < σ) (s : σ ≤ 1/12)
    (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (met : ∀ i ∈ V0, ∀ j ∈ V0, (d i j)^2 = sq (C j-C i))
    (rng : ∀ i ∈ V0, ∀ j ∈ V0, 0 ≤ d i j ∧ d i j ≤ 1)
    (sep : ∀ i ∈ V0, ∀ j ∈ V0, i ≠ j → 2*σ < d i j)
    (on : ∀ i ∈ I, (F i).1 ∈ V0 ∧ (F i).2 ∈ V0)
    (len : ∀ i ∈ I, b^2 = sq (R i - L i))
    (dist : 4*σ^2 < sq v) (rot : ∀ i ∈ I, R i-L i = turn (Z i) v)
    (arc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 8*σ^4 < sq (Z i-Z j))
    (centres : ∀ i ∈ I, sq (C (F i).1 - L i) ≤ 8*σ^6 ∧ sq (C (F i).2 - R i) ≤ 8*σ^6)
    (same : ∀ i ∈ I, ∀ j ∈ I, F i = F j →
      sq (L i-L j) ≤ 8*σ^6 ∧ sq (R i-R j) ≤ 8*σ^6) : RingFit I S := by
  refine ⟨V0,σ,b,fun i => (C i).1,fun i => (C i).2,d,F,hV,p,s,hb,hb1,
    met,rng,sep,?_,?_⟩
  · intro i hi
    obtain ⟨hu,hv⟩ := on i hi
    refine ⟨hu,hv,?_⟩
    have first := normdiff _ _ _ _ (rng _ hu _ hv).1 hb (met _ hu _ hv) (len i hi)
    have nd := both _ _ _ _ _ (centres i hi).2 (centres i hi).1
    have u := first.trans nd
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (σ^3), show 0 ≤ σ^3 by positivity]
  · intro i hi j hj eq
    by_contra ne
    obtain ⟨hl,hr⟩ := same i hi j hj eq
    have h := both _ _ _ _ _ hr hl
    rw [rot i hi,rot j hj] at h
    exact (chord dist (arc i hi j hj ne)).not_ge h

/-- Distinct prefix and suffix representatives, followed by actual
    word-label indices. The spacer translation cancels on each fixed row. -/
theorem from_sums {p P : ℕ} {D : Finset ℕ} {r : ℕ → ℕ}
    (σ : ℝ) (X Y Z : ℕ → V) (F : ℕ → ℕ × ℕ → ℕ)
    (hp : 0 < σ) (hσ : σ ≤ 1/12)
    (old : ∀ i ∈ range p, ∀ j ∈ range p, i ≠ j → 4*σ^2 < sq (X i-X j))
    (new : ∀ i ∈ range P, ∀ j ∈ range P, i ≠ j → 4*σ^2 < sq (Y i-Y j))
    (arc : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → 8*σ^4 < sq (Z d-Z e))
    (mp : ∀ d ∈ D, ∀ i ∈ range p ×ˢ range P, F d i < r d)
    (hit : ∀ d ∈ D, ∀ i ∈ range p ×ˢ range P, ∀ j ∈ range p ×ˢ range P,
      F d i = F d j →
      sq ((X i.1-X j.1)+turn (Z d) (Y i.2-Y j.2)) ≤ 8*σ^6) :
    Fan p P D r := by
  refine ⟨F,mp,?_⟩
  intro i hi j hj hne d hd e he h1 h2
  have a := hit d hd i hi j hj h1
  have b := hit e he i hi j hj h2
  obtain ⟨i1,i2⟩ := mem_product.mp hi
  obtain ⟨j1,j2⟩ := mem_product.mp hj
  by_cases eq : i.2 = j.2
  · have ne : i.1 ≠ j.1 := fun h => hne (Prod.ext h eq)
    have huge := old _ i1 _ j1 ne
    have small : 8*σ^6 ≤ 4*σ^2 := by
      have u := pow_le_pow_left₀ hp.le hσ 4
      nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg σ),sq_nonneg σ]
    simp [eq,turn,sq] at a
    dsimp [sq] at huge
    linarith
  · by_contra de
    have hc := chord (new _ i2 _ j2 eq) (arc d hd e he de)
    let t := X i.1-X j.1
    let v := turn (Z d) (Y i.2-Y j.2)
    let w := turn (Z e) (Y i.2-Y j.2)
    change sq (t+v) ≤ 8*σ^6 at a
    change sq (t+w) ≤ 8*σ^6 at b
    change 32*σ^6 < sq (v-w) at hc
    dsimp only [sq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at a b hc
    linarith [sq_nonneg (2*t.1+v.1+w.1),sq_nonneg (2*t.2+v.2+w.2)]

end
end Physical
#print axioms Physical.normdiff
#print axioms Physical.both
#print axioms Physical.chord
#print axioms Physical.from_segments
#print axioms Physical.from_sums


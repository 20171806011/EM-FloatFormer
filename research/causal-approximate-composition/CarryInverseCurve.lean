import CarryTwoCounts

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J M N : Type} [Fintype I] [LinearOrder I] [Fintype J] [Fintype M] [Fintype N]

theorem widen_reports {q : Law I} {c : I → ℝ} {s : ℝ}
    {menu : Pair J → Prop} {limit : Pair J → ℝ}
    (full : ∀ i, 0 < q.p i) (ord : StrictMono c)
    (card : Fintype.card M ≤ Fintype.card N) (a : ReportBudget q c s menu limit M) :
    ReportBudget q c s menu limit N := by
  rw [report_equivalent full ord] at a ⊢
  obtain ⟨F,G,y,k⟩ := a
  let p := outputLaw q F G
  obtain ⟨h,u⟩ := names_needed (q := q) (p := p) ord.monotone y (fun _ => le_rfl)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card
  let g := Function.extend f h (fun _ => topI q)
  have v : Hits q p c s g := by
    intro i w
    obtain ⟨m,t,r⟩ := u i w
    have d : g (f m) = h m := f.injective.extend_apply _ _ m
    exact ⟨f m,by rw [d];exact t,by rw [d];exact r⟩
  obtain ⟨b,K,t,r⟩ := names_suffice ord.monotone full v
  refine ⟨_,_,t,?_⟩
  rw [r]
  exact k

variable {n : ℕ} [NeZero n] {x d : ℝ} {menu : Pair Bool → Prop}

def shiftWidth (n : ℕ) (x d : ℝ) :=
  n - (blockEnd n x d + singleEnd n x d)/2

theorem width_limits (n : ℕ) [NeZero n] (l : 0 ≤ x) (d : ℝ) :
    1 ≤ shiftWidth n x d ∧ shiftWidth n x d ≤ n := by
  obtain ⟨a,b,_⟩ := ends n l d
  unfold shiftWidth
  omega

/-- The inverse price uses two monotone cutoffs, including widths
one, n, larger than n, and the empty message alphabet. -/
theorem inverse_curve (l : 0 ≤ x) (h : x < 1/3) (nd : 0 ≤ d)
    (incl : menu (shifted x l h)) (inside : ∀ C, menu C → InWindow x C) :
    ReportBudget (geometricRow n) fare 0 menu (fun _ => 1/3+d) M ↔
      shiftWidth n x d ≤ Fintype.card M := by
  have u := width_limits n l d
  have v (m : ℕ) (a : 0 < m) (b : m < n) :
      ReportBudget (geometricRow n) fare 0 menu (fun _ => 1/3+d) (Fin m) ↔
        shiftWidth n x d ≤ m := by
    have e : n = n-m+m := by omega
    rw [entire_curve e a (by omega) l h incl inside,split_iff e a (by omega) l]
    unfold shiftWidth
    omega
  rcases lt_or_ge (Fintype.card M) n with b|b
  · have w : Fintype.card M = Fintype.card (Fin (Fintype.card M)) :=
      (Fintype.card_fin _).symm
    constructor
    · intro k
      have a : 0 < Fintype.card M := by
        obtain ⟨F,_⟩ := k
        obtain ⟨m,_⟩ := positive_member (F (topI (uniform n)))
        exact Fintype.card_pos_iff.mpr ⟨m⟩
      exact (v _ a b).mp (widen_reports geometric_pos fare_strict w.le k)
    intro k
    exact widen_reports geometric_pos fare_strict w.ge ((v _ (by omega) b).mpr k)
  exact ⟨fun _ => u.2.trans b, fun _ =>
    widen_reports geometric_pos fare_strict ((Fintype.card_fin n).le.trans b)
      (exact_record n d nd x inside)⟩

theorem pure_inverse (l : 0 ≤ x) (h : x < 1/3) (nd : 0 ≤ d)
    (incl : menu (shifted x l h)) (inside : ∀ C, menu C → InWindow x C) :
    PureBudget (geometricRow n) fare 0 menu (fun _ => 1/3+d) M ↔
      shiftWidth n x d ≤ Fintype.card M :=
  (pure_reports _ _ _).trans (inverse_curve l h nd incl inside)

end Carry

#print axioms Carry.widen_reports
#print axioms Carry.width_limits
#print axioms Carry.inverse_curve
#print axioms Carry.pure_inverse

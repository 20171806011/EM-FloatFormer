import Clipped
import Mathlib.Algebra.BigOperators.Ring.Finset
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


def edge (l : Law H A O) (w : H → ℝ) (a : A) (o : O) (h : H) := w h*l.q h a o

def bill (w : H → ℝ) (h : H) (P : Tariff A O) (a : A) :=
  w h*(gain h (.ask r l n) free-bid r l n h P a)
def gap (b : ℝ) (w : H → ℝ) (h : H) (a : A) :=
  max 0 (stopCost b w h (.ask r l n)-bill r l n w h free a)

def test (s : H) : Tree H A O W → ℝ → (H → ℝ) → Prop
  | .endAt d, B, u => visible s B u (.endAt d : Tree H A O W)
  | .ask d q m, B, u =>
      visible s B u (.ask d q m) ∧
      (∀ h a, gap d q m B u h a=gap d q m B u s a) ∧
      (∀ a o, 0 < gap d q m B u s a →
        test s (m a o) (gap d q m B u s a) (edge q u a o))

omit [Fintype A] in
theorem edge_pos (z : ∀ h, 0 < w h) (a : A) (o : O) (h : H) :
    0 < edge l w a o h := mul_pos (z h) (l.pos _ _ _)

theorem bill_split (w : H → ℝ) (h : H) (P : Tariff A O) (a : A) :
    bill r l n w h P a=bill r l n w h free a+w h*price P a+
      ∑ o, edge l w a o h * shift h (n a o) (child P a o) := by
  have u : (∑ o, l.q h a o * (risk (desk (n a o)) h - gain h (n a o) (child P a o))) =
      (∑ o, l.q h a o * (risk (desk (n a o)) h - gain h (n a o) (child free a o))) +
      ∑ o, l.q h a o * shift h (n a o) (child P a o) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    have e : child (free : Tariff A O) a o=free := rfl
    rw [e,shift]
    ring
  have v : (∑ o, edge l w a o h * shift h (n a o) (child P a o))=
      w h * ∑ o, l.q h a o * shift h (n a o) (child P a o) := by
    simp only [edge,mul_assoc,Finset.mul_sum]
  rw [v,bill,bill,bid,bid,amount,amount,price_free,u]; ring

theorem seen_bill (b : ℝ) (p : 0 < w h) (P : Tariff A O) (a : A) :
    seen b w h (.ask r l n) P ≤ bill r l n w h P a := by
  apply le_trans (min_le_right _ _)
  apply mul_le_mul_of_nonneg_left _ p.le
  rw [shift,bellman r l n h P]
  exact sub_le_sub_left (offer _ _) _

theorem bill_nonneg (p : 0 < w h) (P : Tariff A O) (a : A) :
    0 ≤ bill r l n w h P a :=
  (seen_nonneg zero_lt_one p _ _).trans (seen_bill r l n _ p P a)

theorem bill_min (p : 0 < w h) (P : Tariff A O) (a : A) :
    bill r l n w h free a ≤ bill r l n w h P a := by
  rw [bill_split r l n w h P a]
  refine le_trans (le_add_of_nonneg_right (mul_nonneg p.le (show 0 ≤ price P a from le_max_left _ _))) ?_
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun o _ =>
    mul_nonneg (mul_pos p (l.pos _ _ _)).le (shift_pos _ _ _)))

theorem bill_strict (z : 0 < w h) {P : Tariff A O} {a : A}
    (x : bill r l n w h P a < stopCost b w h (.ask r l n)) :
    0 < bid r l n h P a ∧ 0 < gap r l n b w h a := by
  have e := x.trans_le (min_le_right _ _)
  rw [bill] at e
  exact ⟨by linarith [lt_of_mul_lt_mul_left e z.le],
    lt_of_lt_of_le (sub_pos.mpr ((bill_min r l n z P a).trans_lt x)) (le_max_right _ _)⟩

theorem base_recover {a : A} (p : 0 < gap r l n b w h a) :
    bill r l n w h free a=stopCost b w h (.ask r l n)-gap r l n b w h a := by
  rw [gap,max_eq_right (clip_pos p).le,sub_sub_cancel]

end Recovery

#print axioms Recovery.edge_pos
#print axioms Recovery.bill_split
#print axioms Recovery.seen_bill
#print axioms Recovery.bill_nonneg
#print axioms Recovery.bill_min
#print axioms Recovery.bill_strict
#print axioms Recovery.base_recover

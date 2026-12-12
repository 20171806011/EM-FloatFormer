import Mechanism
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Clipped
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {S : Set H} {s h k : H} {t : Tree H A O W}


def shift (h : H) (t : Tree H A O W) (P : Tariff A O) :=
  gain h t free-gain h t P

def stopCost (b : ℝ) (w : H → ℝ) (h : H) (t : Tree H A O W) :=
  min b (w h*gain h t free)
def seen (b : ℝ) (w : H → ℝ) (h : H) (t : Tree H A O W) (P : Tariff A O) :=
  min b (w h*shift h t P)

def contract (S : Set H) (s : H) (b : ℝ) (w : H → ℝ) (t : Tree H A O W) :=
  (∀ h ∈ S, ∀ P, seen b w h t P=seen b w s t P) ∧
  (∀ P, seen b w s t P < b → ∃ π, ∀ h ∈ S, 0 < w h → wins h t P π)

def visible (S : Set H) (s : H) (b : ℝ) (w : H → ℝ) (t : Tree H A O W) :=
  (∀ h ∈ S, stopCost b w h t=stopCost b w s t) ∧
  (0 < stopCost b w s t → ∀ h ∈ S, w h=w s) ∧
  (stopCost b w s t < b → ∃ d z, ∀ h ∈ S, 0 < w h → d=(desk t).p h ∧ (desk t).valid h z)

theorem stop_lt (h : H) (t : Tree H A O W) :
    gain h t free < 1 :=
  (sub_nonneg.mp (opt_nonneg h t free)).trans_lt (risk_small _ _)

theorem shift_pos (h : H) (t : Tree H A O W) (P : Tariff A O) :
    0 ≤ shift h t P := sub_nonneg.mpr (gain_max h t P)

theorem shift_le (h : H) (t : Tree H A O W) (P : Tariff A O) :
    shift h t P ≤ gain h t free := sub_le_self _ (gain_nonneg _ _ _)

theorem seen_stop (b : ℝ) (w : H → ℝ) (h : H) (t : Tree H A O W) :
    seen b w h t (top 1)=stopCost b w h t := by
  rw [seen,shift,shift_gain h t zero_le_one,max_eq_left (sub_nonpos.mpr (stop_lt h t).le),
    sub_zero]; rfl

theorem seen_le (b : ℝ) (p : 0 ≤ w h) (t : Tree H A O W) (P : Tariff A O) :
    seen b w h t P ≤ stopCost b w h t :=
  min_le_min_left _ (mul_le_mul_of_nonneg_left (shift_le _ _ _) p)

theorem seen_nonneg (p : 0 < b) (q : 0 ≤ w h) (t : Tree H A O W) (P : Tariff A O) :
    0 ≤ seen b w h t P := le_min p.le (mul_nonneg q (shift_pos _ _ _))

theorem stopped {x : ℝ} (p : 0 ≤ x) (r : x ≤ gain h t free)
    (u : w h*x ≤ b) : seen b w h t (top x)=w h*x := by
  rw [seen,shift,shift_gain h t p,max_eq_right (sub_nonneg.mpr r),sub_sub_cancel,min_eq_right u]


theorem path_positive (u : 0 < stopCost b w h t) : 0 < w h :=
  pos_of_mul_pos_left (u.trans_le (min_le_right _ _)) (gain_nonneg ..)

theorem weight_known (m : s ∈ S) (p : 0 < b) (a : contract S s b w t)
    (q : 0 < stopCost b w s t) (h : H) (u : h ∈ S) : w h=w s := by
  have y (i : H) (iS : i ∈ S) : 0 < stopCost b w i t := by
    rw [← seen_stop,a.1 i iS,seen_stop]; exact q
  have z (i : H) (iS : i ∈ S) := path_positive (y i iS)
  have pos (i : H) (iS : i ∈ S) : 0 < gain i t free :=
    pos_of_mul_pos_right ((y i iS).trans_le (min_le_right _ _)) (z i iS).le
  have x0 : 0 < min (min (gain h t free) (gain s t free)) (min (b/w h) (b/w s)) :=
    lt_min (lt_min (pos h u) (pos s m)) (lt_min (div_pos p (z h u)) (div_pos p (z s m)))
  obtain ⟨x,r,v⟩ := exists_between x0
  obtain ⟨e,f⟩ := lt_min_iff.mp v
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp e
  obtain ⟨f₁,f₂⟩ := lt_min_iff.mp f
  have c := a.1 h u (top x)
  rw [stopped r.le e₁.le ((le_div_iff₀' (z h u)).mp f₁.le),
      stopped r.le e₂.le ((le_div_iff₀' (z s m)).mp f₂.le)] at c
  exact mul_right_cancel₀ r.ne' c

theorem visible_from (m : s ∈ S) (p : 0 < b) (a : contract S s b w t) :
    visible S s b w t := by
  refine ⟨fun h i => ?_,weight_known m p a,?_⟩
  · rw [← seen_stop,← seen_stop,a.1 h i]
  intro e
  obtain ⟨π,u⟩ := a.2 (top 1) (by rwa [seen_stop])
  exact ⟨_,_,fun h i j => mandated t h π (u h i j)⟩

end Holes
end

-- Purchase
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {S : Set H} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


def edge (l : Law H A O) (w : H → ℝ) (a : A) (o : O) (h : H) := w h*l.q h a o

def bill (w : H → ℝ) (h : H) (P : Tariff A O) (a : A) :=
  w h*(gain h (.ask r l n) free-bid r l n h P a)
def gap (b : ℝ) (w : H → ℝ) (h : H) (a : A) :=
  max 0 (stopCost b w h (.ask r l n)-bill r l n w h free a)

def test (S : Set H) (s : H) : Tree H A O W → ℝ → (H → ℝ) → Prop
  | .endAt d, B, u => visible S s B u (.endAt d : Tree H A O W)
  | .ask d q m, B, u =>
      visible S s B u (.ask d q m) ∧
      (∀ h ∈ S, ∀ a, gap d q m B u h a=gap d q m B u s a) ∧
      (∀ a o, 0 < gap d q m B u s a →
        test S s (m a o) (gap d q m B u s a) (edge q u a o))

omit [Fintype A] in
theorem edge_nonneg (z : ∀ h, 0 ≤ w h) (a : A) (o : O) (h : H) :
    0 ≤ edge l w a o h := mul_nonneg (z h) (l.nonneg _ _ _)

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

theorem seen_bill (b : ℝ) (p : 0 ≤ w h) (P : Tariff A O) (a : A) :
    seen b w h (.ask r l n) P ≤ bill r l n w h P a := by
  apply le_trans (min_le_right _ _)
  apply mul_le_mul_of_nonneg_left _ p
  rw [shift,bellman r l n h P]
  exact sub_le_sub_left (offer _ _) _

theorem bill_nonneg (p : 0 ≤ w h) (P : Tariff A O) (a : A) :
    0 ≤ bill r l n w h P a :=
  (seen_nonneg zero_lt_one p _ _).trans (seen_bill r l n _ p P a)

theorem bill_min (p : 0 ≤ w h) (P : Tariff A O) (a : A) :
    bill r l n w h free a ≤ bill r l n w h P a := by
  rw [bill_split r l n w h P a]
  refine le_trans (le_add_of_nonneg_right (mul_nonneg p (show 0 ≤ price P a from le_max_left _ _))) ?_
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun o _ =>
    mul_nonneg (mul_nonneg p (l.nonneg _ _ _)) (shift_pos _ _ _)))

theorem bill_strict (z : 0 ≤ w h) {P : Tariff A O} {a : A}
    (x : bill r l n w h P a < stopCost b w h (.ask r l n)) :
    0 < bid r l n h P a ∧ 0 < gap r l n b w h a := by
  have e := x.trans_le (min_le_right _ _)
  rw [bill] at e
  exact ⟨by linarith [lt_of_mul_lt_mul_left e z],
    lt_of_lt_of_le (sub_pos.mpr ((bill_min r l n z P a).trans_lt x)) (le_max_right _ _)⟩

theorem base_recover {a : A} (p : 0 < gap r l n b w h a) :
    bill r l n w h free a=stopCost b w h (.ask r l n)-gap r l n b w h a := by
  rw [gap,max_eq_right (clip_pos p).le,sub_sub_cancel]

end Holes
end

-- Selection
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {S : Set H} {s h k : H} {t : Tree H A O W}


theorem actual_cost {P : Tariff A O} (e : seen b w h t P < b) :
    seen b w h t P=w h*shift h t P :=
  min_eq_right (((min_lt_iff.mp e).resolve_left (lt_irrefl _)).le)

theorem actual_stop (e : stopCost b w h t < b) :
    stopCost b w h t=w h*gain h t free :=
  min_eq_right (((min_lt_iff.mp e).resolve_left (lt_irrefl _)).le)

theorem tie_stop (p : 0 < w h) {P : Tariff A O} (e : seen b w h t P < b)
    (q : seen b w h t P=stopCost b w h t) :
    gain h t P=0 := by
  rw [actual_stop (q.symm.trans_lt e),actual_cost e] at q
  have u := mul_left_cancel₀ p.ne' q
  unfold shift at u
  linarith

variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

theorem purchase_if (z : 0 ≤ w h) {P : Tariff A O}
    (u : seen b w h (.ask r l n) P < stopCost b w h (.ask r l n)) :
    ∃ a, bill r l n w h P a=seen b w h (.ask r l n) P := by
  have e := actual_cost (u.trans_le (min_le_left _ _))
  rw [e] at u ⊢
  have y := lt_of_mul_lt_mul_left (u.trans_le (min_le_right _ _)) z
  rw [shift,bellman r l n h P] at y
  obtain ⟨a,p⟩ := maximizer (bid r l n h P)
  cases a with
  | none => rw [← p,pick,sub_zero] at y; exact False.elim (lt_irrefl _ y)
  | some a =>
    exact ⟨a,by rw [bill,shift,bellman r l n h P,← p,pick]⟩

theorem exposed_move (z : 0 < w h) {P : Tariff A O} {a : A}
    (u : bill r l n w h P a=seen b w h (.ask r l n) P)
    (e : seen b w h (.ask r l n) P < b) :
    bid r l n h P a=gain h (.ask r l n) P := by
  rw [bill,actual_cost e,shift] at u
  exact sub_right_inj.mp (mul_left_cancel₀ z.ne' u)

theorem isolation (z : 0 ≤ w h) (b : ℝ) (P : Tariff A O) (a : A) :
    seen b w h (.ask r l n) (isolate P a 0)=
    min (stopCost b w h (.ask r l n)) (bill r l n w h (isolate P a 0) a) := by
  refine le_antisymm (le_min (seen_le b z _ _) (seen_bill _ _ _ _ z _ _)) ?_
  rcases lt_or_eq_of_le (seen_le b z (.ask r l n) (isolate P a 0)) with e|e
  · obtain ⟨c,q⟩ := purchase_if _ _ _ z e
    have f := (bill_strict _ _ _ z (q.trans_lt e)).1
    have v : c=a := by
      by_contra t
      exact (isolated_other r l n h P t 0).not_ge f.le
    rw [v] at q
    exact (min_le_right _ _).trans_eq q
  exact (min_le_left _ _).trans_eq e.symm

theorem cheap_root (w : H → ℝ) (h : H) (a : A) :
    bill r l n w h (isolate free a 0) a=bill r l n w h free a := by
  rw [bill,bill,isolated_bid _ _ _ _ _ _ le_rfl,bid,price_free]

theorem gap_test (b : ℝ) (z : 0 ≤ w h) (a : A) :
    seen b w h (.ask r l n) (isolate free a 0)=stopCost b w h (.ask r l n)-
      gap r l n b w h a := by
  rw [isolation r l n z,cheap_root,gap]
  rcases le_total (stopCost b w h (.ask r l n)) (bill r l n w h free a) with q|q
  · rw [min_eq_left q,max_eq_left (sub_nonpos.mpr q),sub_zero]
  rw [min_eq_right q,max_eq_right (sub_nonneg.mpr q),sub_sub_cancel]

end Holes
end

-- Focus
noncomputable section
namespace Holes

variable {H A O W : Type}


open scoped Classical

def relay (o : O) (P : Tariff A O) : Tariff A O :=
  stitch (fun _ => 0) (fun _ y => if y=o then P else free)

def focus (a : A) (o : O) (P : Tariff A O) := isolate (relay o P) a 0

theorem focus_hit (a : A) (o : O) (P : Tariff A O) :
    child (focus a o P) a o=P := by
  change (if o=o then P else free)=P
  rw [ite_eq_left rfl]

theorem focus_miss (a : A) {o y : O} (e : y≠o) (P : Tariff A O) :
    child (focus a o P) a y=free := by
  change (if y=o then P else free)=free
  rw [ite_eq_right e]

variable [Fintype O] [Fintype A] {h : H} {w : H → ℝ} {b : ℝ}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

theorem focused_bill (w : H → ℝ) (h : H) (a : A) (o : O) (P : Tariff A O) :
    bill r l n w h (focus a o P) a=bill r l n w h free a+
      edge l w a o h * shift h (n a o) P := by
  rw [bill_split]
  have e : price (focus a o P) a=0 := isolate_price _ _ le_rfl
  rw [e,mul_zero,add_zero,Finset.sum_eq_single o]
  · rw [focus_hit]
  · intro y _ v
    rw [focus_miss _ v,shift,sub_self,mul_zero]
  exact fun f => False.elim (f (Finset.mem_univ _))

theorem focused_seen (z : 0 ≤ w h) {a : A}
    (u : 0 < gap r l n b w h a) (o : O) (P : Tariff A O) :
    seen b w h (.ask r l n) (focus a o P)=bill r l n w h free a+
      seen (gap r l n b w h a) (edge l w a o) h (n a o) P := by
  rw [show seen b w h (.ask r l n) (focus a o P)=_ from isolation r l n z b (relay o P) a]
  change min _ (bill r l n w h (focus a o P) a)=_
  rw [focused_bill,seen,← min_add_add_left]
  rw [base_recover r l n u,sub_add_cancel]

theorem focused_forces (z : 0 ≤ w h) {a : A}
    (u : 0 < gap r l n b w h a) {o : O} {P : Tariff A O}
    (v : seen (gap r l n b w h a) (edge l w a o) h (n a o) P < gap r l n b w h a)
    {π : Policy A O W} (p : wins h (.ask r l n) (focus a o P) π) :
    (π []).buy=some a := by
  have e : bill r l n w h (focus a o P) a < stopCost b w h (.ask r l n) := by
    rw [focused_bill,base_recover r l n u]
    rw [actual_cost v] at v
    linarith
  have d := (bill_strict r l n z e).1
  rw [focus,isolated_bid _ _ _ _ _ _ le_rfl,sub_zero] at d
  exact must_buy r l n h (relay o P) a le_rfl (d.trans_le (le_max_right _ _)) p

end Holes
end

#print axioms Holes.stop_lt
#print axioms Holes.shift_pos
#print axioms Holes.shift_le
#print axioms Holes.seen_stop
#print axioms Holes.seen_le
#print axioms Holes.seen_nonneg
#print axioms Holes.stopped
#print axioms Holes.path_positive
#print axioms Holes.weight_known
#print axioms Holes.visible_from
#print axioms Holes.edge_nonneg
#print axioms Holes.bill_split
#print axioms Holes.seen_bill
#print axioms Holes.bill_nonneg
#print axioms Holes.bill_min
#print axioms Holes.bill_strict
#print axioms Holes.base_recover
#print axioms Holes.actual_cost
#print axioms Holes.actual_stop
#print axioms Holes.tie_stop
#print axioms Holes.purchase_if
#print axioms Holes.exposed_move
#print axioms Holes.isolation
#print axioms Holes.cheap_root
#print axioms Holes.gap_test
#print axioms Holes.focus_hit
#print axioms Holes.focus_miss
#print axioms Holes.focused_bill
#print axioms Holes.focused_seen
#print axioms Holes.focused_forces

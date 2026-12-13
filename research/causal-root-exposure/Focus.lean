import Selection
noncomputable section
namespace Recovery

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

theorem focused_seen (z : 0 < w h) {a : A}
    (u : 0 < gap r l n b w h a) (o : O) (P : Tariff A O) :
    seen b w h (.ask r l n) (focus a o P)=bill r l n w h free a+
      seen (gap r l n b w h a) (edge l w a o) h (n a o) P := by
  rw [show seen b w h (.ask r l n) (focus a o P)=_ from isolation r l n z b (relay o P) a]
  change min _ (bill r l n w h (focus a o P) a)=_
  rw [focused_bill,seen,← min_add_add_left]
  rw [base_recover r l n u,sub_add_cancel]

theorem focused_forces (z : 0 < w h) {a : A}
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

end Recovery

#print axioms Recovery.focus_hit
#print axioms Recovery.focus_miss
#print axioms Recovery.focused_bill
#print axioms Recovery.focused_seen
#print axioms Recovery.focused_forces

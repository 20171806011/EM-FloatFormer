import Posterior
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


theorem no_offer (h : H) (e : gain h (.ask r l n) free=0) (a : A) :
    cap r l n h a=0 := by
  rw [free_cap] at e
  exact le_antisymm ((offer _ a).trans_eq e) (le_max_left _ _)

theorem dormant (f : calibrated t) (p : (desk t).p h=(desk t).p s)
    (u : gain h t free=0) (v : gain s t free=0) :
    label h t=label s t := by
  induction t with
  | endAt d => exact congrArg Label.endAt p
  | ask d q m ih =>
    change d.p h=d.p s at p
    have x := no_offer d q m h u
    have y := no_offer d q m s v
    have ca : cap d q m h=cap d q m s := funext fun a => (x a).trans (y a).symm
    have ga : gate d q m h=gate d q m s := by
      funext a o; simp [gate,x a,y a]
    have sub (a : A) (o : O) : label h (m a o)=label s (m a o) := by
      obtain ⟨j,bh⟩ := zero_cap d q m f h a o (x a)
      obtain ⟨i,bs⟩ := zero_cap d q m f s a o (y a)
      exact ih a o (f.2 a o) (j.trans (p.trans i.symm)) bh bs
    rw [label,label,p,ca,ga,show (fun a o => label h (m a o))=(fun a o => label s (m a o))
      from funext (fun a => funext (sub a))]

def enough (b : ℝ) (w : H → ℝ) (t : Tree H A O W) :=
  ∀ h, w h * gain h t free ≤ b

theorem exposed_stop (v : enough b w t) (h : H) :
    stopCost b w h t = w h*gain h t free :=
  min_eq_right (v h)

theorem whole_gap (v : enough b w (.ask r l n)) (e : 0 < w h) (a : A) :
    gap r l n b w h a = w h * cap r l n h a := by
  rw [gap,exposed_stop v,bill,bid,price_free,sub_zero,cap]
  have m : w h*gain h (.ask r l n) free -
      w h*(gain h (.ask r l n) free-amount r l n h free a) =
      w h*amount r l n h free a := by ring
  rw [m,mul_max_of_nonneg _ _ e.le,mul_zero]

theorem inherited (f : calibrated (.ask r l n)) (v : enough b w (.ask r l n))
    (z : ∀ h, 0 < w h) (e : ∀ h a, gap r l n b w h a=gap r l n b w s a)
    (a : A) (o : O) :
    enough (gap r l n b w s a) (edge l w a o) (n a o) := by
  intro h
  rw [← e h,whole_gap r l n v (z h),edge,mul_assoc]
  exact mul_le_mul_of_nonneg_left (branch_bound r l n f h a o) (z h).le

theorem forecast_visible (e : visible s b w t) (u : stopCost b w s t < b) (h : H) :
    (desk t).p h=(desk t).p s := by
  obtain ⟨d,j,g⟩ := e.2.2 u
  exact (g h).1.symm.trans (g s).1

theorem local_data (t : Tree H A O W) (e : test s t b w) : visible s b w t := by
  cases t
  · exact e
  exact e.1

end Recovery

#print axioms Recovery.no_offer
#print axioms Recovery.dormant
#print axioms Recovery.exposed_stop
#print axioms Recovery.whole_gap
#print axioms Recovery.inherited
#print axioms Recovery.forecast_visible
#print axioms Recovery.local_data

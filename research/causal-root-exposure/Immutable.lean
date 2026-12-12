import Transfer
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}


theorem recover_labels (f : calibrated t) (v : enough b w t) (z : ∀ h, 0 < w h)
    (e : test s t b w) (p : ∀ h, (desk t).p h=(desk t).p s) (h : H) :
    label h t=label s t := by
  induction t generalizing b w with
  | endAt d => exact congrArg Label.endAt (p h)
  | ask d q m ih =>
    have c := exposed_cap d q m v z e
    have sub (a : A) (o : O) : label h (m a o)=label s (m a o) := by
      by_cases u : 0 < gap d q m b w s a
      · exact ih a o (f.2 a o) (inherited d q m f v z e.2.1 a o) (edge_pos q z a o)
          (e.2.2 a o u) (inherited_forecast d q m f v z e p o u)
      have x : cap d q m s a=0 := by
        rw [whole_gap d q m v (z s)] at u
        exact le_antisymm (le_of_not_gt fun j => u (mul_pos (z s) j)) (le_max_left _ _)
      obtain ⟨j,i⟩ := zero_cap d q m f h a o ((c h a).trans x)
      obtain ⟨k,l⟩ := zero_cap d q m f s a o x
      exact dormant (f.2 a o) (j.trans ((p h).trans k.symm)) i l
    have g := fun a o => inherited_gate d q m v z e h a o (sub a o)
    have ph : d.p h=d.p s := p h
    rw [label,label,ph,funext (c h),funext fun a => funext (g a),
      show (fun a o => label h (m a o))=(fun a o => label s (m a o))
        from funext (fun a => funext (sub a))]

theorem fixed_uniform (s : H) (f : calibrated t) (x : rootOnly t) :
    uniform Set.univ t := by
  have p := (root_iff s t).mp x
  have v : enough 1 (fun _ => 1) t := by
    intro h; rw [one_mul]; exact (stop_lt h t).le
  have j : stopCost 1 (fun _ => 1) s t < 1 := by
    rw [exposed_stop v,one_mul]
    exact stop_lt s t
  have h := recover_labels f v (fun _ => zero_lt_one) p
    (forecast_visible (local_data _ p) j)
  exact fun i _ k _ => (h i).trans (h k).symm

theorem fixed_with_receipts (s : H) (f : calibrated t) (v : verifiable Set.univ t) :
    rootOnly t ↔ fullWin Set.univ t := by
  exact ⟨fun x => complete (fixed_uniform s f x) v,
    fun x => (ordinary _).mpr (whole_local x)⟩

end Recovery

#print axioms Recovery.recover_labels
#print axioms Recovery.fixed_uniform
#print axioms Recovery.fixed_with_receipts

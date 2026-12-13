import Duty
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}


theorem fixed_duality (f : calibrated t) (v : enough b w t) (z : ∀ h, 0 < w h)
    (j : coherent s w t) {D : Prop} (d : D ↔ stopCost b w s t < b) :
    test s t b w ↔ required s t D := by
  induction t generalizing b w D with
  | endAt r => rw [test,required,visible_iff z j,d]
  | ask r l n ih =>
    have g := scaled_caps r l n v z j
    have compat (a : A) (o : O) (p : 0 < cap r l n s a) :=
      ih a o (f.2 a o) (inherited r l n f v z g a o) (edge_pos l z a o)
        (inherited_coherence r l n j p o) (duty_below r l n v (z s) a o)
    have edge_iff (a : A) : 0 < gap r l n b w s a ↔ 0 < cap r l n s a := by
      rw [whole_gap r l n v (z s),mul_pos_iff_of_pos_left (z s)]
    rw [test,required,visible_iff z j,d]
    constructor
    · intro u
      exact ⟨u.1,fun a o p => (compat a o p).mp (u.2.2 a o ((edge_iff a).mpr p))⟩
    intro u
    exact ⟨u.1,g,fun a o p =>
      (compat a o ((edge_iff a).mp p)).mpr (u.2 a o ((edge_iff a).mp p))⟩

theorem fixed_root_iff (s : H) (f : calibrated t) :
    rootOnly t ↔ uniform Set.univ t ∧ required s t True := by
  have y (u : uniform Set.univ t) : start s t ↔ required s t True := by
    have v : enough 1 (fun _ => 1) t := by
      intro h; rw [one_mul]; exact (stop_lt h t).le
    have q : coherent s (fun _ => 1) t :=
      ⟨fun h => u h (Set.mem_univ _) s (Set.mem_univ _),fun _ _ => rfl⟩
    refine fixed_duality f v (fun _ => zero_lt_one) q (iff_of_true trivial ?_)
    rw [exposed_stop v,one_mul]
    exact stop_lt s t
  constructor
  · intro x
    have u := fixed_uniform s f x
    exact ⟨u,(y u).mp ((root_iff s t).mp x)⟩
  intro x
  exact (root_iff s t).mpr ((y x.1).mpr x.2)

end Recovery

#print axioms Recovery.fixed_duality
#print axioms Recovery.fixed_root_iff

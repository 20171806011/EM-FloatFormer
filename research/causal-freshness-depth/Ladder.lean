import Instrument
noncomputable section
namespace Revision

variable {n r : ℕ} (g : 0 < r ∧ r < n) {k j : ℕ} {a b : ℝ}

theorem off_axis (k : ℕ) (a b : ℝ) (i : Ix n) (p : i ≠ (stage g k).1) :
    line g k a i=line g k b i := by simp [line,atom,Ne.symm p]

theorem too_late (p : j < k) (q : k < depth n r)
    (u : Valid (line g j a)) (v : Valid (line g j b)) :
    payload g k (line g j a)=payload g k (line g j b) := by
  rcases ordered g p q with w|⟨w,t⟩
  · have y := ((stage_legal g k).1.trans w).ne
    simp only [payload,back,front,line_mass,off_axis g j a b _ w.ne,off_axis g j a b _ y]
  have m := (stage_legal g k).1
  have e : (stage g k).2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) t)
  have f : (stage g k).2 ≠ (stage g j).1 := by rw [← w]; exact m.ne
  have z (x : ℝ) : back g k (line g j x)=front g k (line g j x) := by
    rw [back,ite_eq_right e,line_other g j x _ e f t.ne']
    ring
  have y (x : ℝ) (s : Valid (line g j x)) : payload g k (line g j x)=1/16 := by
    have l := (calibrated g s k).1
    rw [payload,z]; field_simp; ring
  rw [y _ u,y _ v]

theorem on_target (u : Valid (line g k a)) (v : Valid (line g k b))
    (e : payload g k (line g k a) = payload g k (line g k b)) : a=b := by
  obtain ⟨x,y,_⟩ := calibrated g u k
  obtain ⟨f,h,_⟩ := calibrated g v k
  unfold payload at e
  have w := (div_eq_div_iff (by positivity : front g k (line g k a)+back g k (line g k a) ≠ 0)
    (by positivity : front g k (line g k b)+back g k (line g k b) ≠ 0)).mp
    ((div_left_inj₀ (by norm_num : (8:ℝ) ≠ 0)).mp e)
  by_cases p : (stage g k).2=0
  · simp only [back,front,p,ite_true,line_mass,line_coordinate] at w
    linarith
  simp only [back,front,ite_eq_right p,line_mass,line_coordinate,line_anchor g k a p,
    line_anchor g k b p] at w
  linarith

def evolve (g : 0 < r ∧ r < n) (x : Vec n) : List (Observation n r) → Vec n
  | [] => x
  | o::v => update g (evolve g x v) o

theorem valid_evolve {x : Vec n} (p : Valid x) (v : List (Observation n r)) :
    Valid (evolve g x v) := by
  induction v with
  | nil => exact p
  | cons o v ih => exact valid_step g ih o

theorem ladder (u : Valid (line g 0 a)) (v : Valid (line g 0 b))
    (w : List (Observation n r)) :
    evolve g (line g 0 a) w=evolve g (line g 0 b) w ∨
    ∃ k ≤ w.length, ∃ x y, evolve g (line g 0 a) w=line g k x ∧
      evolve g (line g 0 b) w=line g k y := by
  induction w with
  | nil => exact Or.inr ⟨0,le_rfl,_,_,rfl,rfl⟩
  | cons o w ih =>
    have p := valid_evolve g u w
    have q := valid_evolve g v w
    rw [evolve,evolve]
    rcases ih with e|⟨j,t,x,y,e,f⟩
    · rw [e]; exact Or.inl rfl
    rw [e] at p
    rw [f] at q
    rw [e,f]
    cases o with
    | none => exact Or.inl rfl
    | some k =>
      rcases lt_or_ge j k.val with h|h
      · rw [update,update,too_late g h k.isLt p q]
        exact Or.inl rfl
      exact Or.inr ⟨k.val+1,by simp; omega,_,_,rfl,rfl⟩

theorem no_signal (u : Valid (line g 0 a)) (v : Valid (line g 0 b))
    (w : List (Observation n r)) (p : w.length < depth n r) (i : Ix n) (t : i.val ≤ r) :
    evolve g (line g 0 a) w i=evolve g (line g 0 b) w i := by
  rcases ladder g u v w with e|⟨k,q,x,y,e,f⟩
  · rw [e]
  rw [e,f]
  apply off_axis
  have z := unasked g (q.trans_lt p)
  exact fun h => (t.trans_lt z).ne (congrArg Fin.val h)

end Revision

#print axioms Revision.off_axis
#print axioms Revision.too_late
#print axioms Revision.on_target
#print axioms Revision.valid_evolve
#print axioms Revision.ladder
#print axioms Revision.no_signal

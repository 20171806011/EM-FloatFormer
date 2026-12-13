import Ladder
noncomputable section
namespace Revision

variable {n r : ℕ} (g : 0 < r ∧ r < n) {k : ℕ} {a b : ℝ}

def route (n r : ℕ) : ℕ → List (Observation n r)
  | 0 => []
  | j+1 => (if h : j < depth n r then some ⟨j,h⟩ else none) :: route n r j

theorem route_length (n r k : ℕ) : (route n r k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [route,List.length_cons,ih]

theorem survives (u : Valid (line g 0 a)) (v : Valid (line g 0 b)) (t : k ≤ depth n r) :
    ∃ x y, evolve g (line g 0 a) (route n r k) = line g k x ∧
      evolve g (line g 0 b) (route n r k) = line g k y ∧ (x=y → a=b) := by
  induction k with
  | zero => exact ⟨a,b,rfl,rfl,fun h => h⟩
  | succ k ih =>
    obtain ⟨x,y,e,f,q⟩ := ih (by omega)
    have uv := valid_evolve g u (route n r k)
    have vv := valid_evolve g v (route n r k)
    rw [e] at uv
    rw [f] at vv
    rw [route,dite_eq_left (show k < depth n r from t),evolve,evolve,e,f]
    exact ⟨payload g k (line g k x),payload g k (line g k y),rfl,rfl,
      fun z => q (on_target g uv vv z)⟩

def outcome (g : 0 < r ∧ r < n) (t : ℝ) (v : List (Observation n r)) (i : Ix n) :=
  1/2+evolve g (line g 0 t) v i/4

theorem exact_time (u : Valid (line g 0 a)) (v : Valid (line g 0 b)) :
    (∀ w : List (Observation n r), w.length < depth n r → ∀ i : Ix n, i.val ≤ r →
      outcome g a w i=outcome g b w i) ∧
    (outcome g a (route n r (depth n r)) (stage g (depth n r)).1 =
      outcome g b (route n r (depth n r)) (stage g (depth n r)).1 ↔ a=b) := by
  constructor
  · intro w p i l
    unfold outcome
    rw [no_signal g u v w p i l]
  refine ⟨?_,fun h => by rw [h]⟩
  obtain ⟨x,y,e,f,q⟩ := survives g u v (le_refl (depth n r))
  rw [outcome,outcome,e,f,line_coordinate,line_coordinate]
  exact fun z => q (by linarith)

variable {X M : Type} {t : X → ℝ} {E : X → M}

def Covers (g : 0 < r ∧ r < n) (t : X → ℝ) (E : X → M) (h : ℕ) :=
  ∃ d : M → List (Observation n r) → Ix n → ℝ,
    ∀ x w, w.length ≤ h → ∀ i : Ix n, i.val ≤ r →
      brier (outcome g (t x) w i) (d (E x) w i) =
      brier (outcome g (t x) w i) (outcome g (t x) w i)

theorem early [Nonempty X] (p : ∀ x, Valid (line g 0 (t x))) (l : k < depth n r) :
    Covers g t E k := by
  obtain ⟨z⟩ := ‹Nonempty X›
  refine ⟨fun _ => outcome g (t z),?_⟩
  intro x w h i a
  exact (exact_score _ _).mpr ((exact_time g (p z) (p x)).1 w (h.trans_lt l) i a)

theorem late (p : ∀ x, Valid (line g 0 (t x))) (l : depth n r ≤ k) :
    Covers g t E k ↔ ∀ x y, E x=E y → t x=t y := by
  classical
  constructor
  · rintro ⟨d,z⟩ x y e
    let w := route n r (depth n r)
    let i := (stage g (depth n r)).1
    have q : w.length ≤ k := by unfold w; rwa [route_length]
    have b : i.val ≤ r := by unfold i; rw [stage_last]; exact g.1
    have u := (exact_score _ _).mp (z x w q i b)
    have v := (exact_score _ _).mp (z y w q i b)
    rw [e] at u
    exact (exact_time g (p x) (p y)).2.mp (u.symm.trans v)
  intro h
  let D (m : M) := if z : ∃ x, E x=m then t (Classical.choose z) else 0
  refine ⟨fun m => outcome g (D m),?_⟩
  intro x w _ i _
  rw [exact_score]
  have z : D (E x)=t x := by
    unfold D
    split
    next j => exact h _ _ (Classical.choose_spec j)
    next j => exact False.elim (j ⟨x,rfl⟩)
  change outcome g (D (E x)) w i = _
  rw [z]

theorem width [Fintype X] [Fintype M] (p : ∀ x, Valid (line g 0 (t x)))
    (u : Function.Injective t) (l : depth n r ≤ k) (h : Covers g t E k) :
    Fintype.card X ≤ Fintype.card M :=
  Fintype.card_le_of_injective E (fun x y e => u ((late g p l).mp h x y e))

end Revision

#print axioms Revision.route_length
#print axioms Revision.survives
#print axioms Revision.exact_time
#print axioms Revision.early
#print axioms Revision.late
#print axioms Revision.width

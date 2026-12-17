import Std

namespace Cofailure

def plus {A : Type} (u v : A → Bool) : A → Bool := fun a => u a ^^ v a
def scale {A : Type} (b : Bool) (v : A → Bool) : A → Bool :=
  fun a => if b then v a else false
def zero {A : Type} : A → Bool := fun _ => false

@[simp] theorem scale_false {A : Type} (v : A → Bool) : scale false v = zero := rfl
@[simp] theorem scale_true {A : Type} (v : A → Bool) : scale true v = v := rfl

def syndrome {A : Type} (u v : A → Bool) (x y : Bool) : A → Bool :=
  plus (scale x u) (scale y v)

theorem plus_left_cancel {A : Type} {u v w : A → Bool}
    (h : plus u v = plus u w) : v = w := by
  funext i
  have a := congrFun h i
  cases hu : u i <;> cases hv : v i <;> cases hw : w i <;>
    simp [plus,hu,hv,hw] at a ⊢

theorem plus_eq_zero {A : Type} {u v : A → Bool}
    (h : plus u v = zero) : u = v := by
  funext i
  have a := congrFun h i
  cases hu : u i <;> cases hv : v i <;>
    simp [plus,zero,hu,hv] at a ⊢

theorem zero_plus {A : Type} (v : A → Bool) : plus zero v = v := by
  funext i
  cases hv : v i <;> simp [plus,zero,hv]

theorem plus_zero {A : Type} (v : A → Bool) : plus v zero = v := by
  funext i
  cases hv : v i <;> simp [plus,zero,hv]

theorem plus_left_eq {A : Type} {u v : A → Bool}
    (h : plus u v = u) : v = zero :=
  plus_left_cancel (h.trans (plus_zero u).symm)

theorem plus_right_eq {A : Type} {u v : A → Bool}
    (h : plus u v = v) : u = zero := by
  funext i
  have a := congrFun h i
  cases hu : u i <;> cases hv : v i <;>
    simp [plus,zero,hu,hv] at a ⊢

theorem two_erasure_syndrome {A : Type} (u v : A → Bool)
    (hu : u ≠ zero) (hv : v ≠ zero) (huv : u ≠ v)
    {x y x' y' : Bool} (h : syndrome u v x y = syndrome u v x' y') :
    x = x' ∧ y = y' := by
  cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [syndrome,zero_plus,plus_zero] at h ⊢
  all_goals first
    | exact (hu h).elim
    | exact (hu h.symm).elim
    | exact (hv h).elim
    | exact (hv h.symm).elim
    | exact (huv h).elim
    | exact (huv h.symm).elim
    | exact (huv (plus_eq_zero h)).elim
    | exact (huv (plus_eq_zero h.symm)).elim
    | exact (hu (plus_right_eq h)).elim
    | exact (hu (plus_right_eq h.symm)).elim
    | exact (hv (plus_left_eq h)).elim
    | exact (hv (plus_left_eq h.symm)).elim

/-- Equal codes cannot serve two distinct demanded bits when all
legitimate side values coincide, even if the observation path is adaptive:
this lemma is for the stronger decoder given the whole common side value. -/
theorem same_side_distinguishes {M X Side : Type}
    (e : X → M) (d : M → Side → Bool) (side : X → Side)
    (f : X → Bool) (hd : ∀ x, d (e x) (side x) = f x)
    {x y : X} (hs : side x = side y) (hf : f x ≠ f y) : e x ≠ e y := by
  intro he
  have z := hd x
  rw [he,hs,hd y] at z
  exact hf z.symm

/-- Two distinct unordered two-element supports leave some incident
endpoint for the target edge which is absent from the other edge. -/
theorem edge_endpoint_exists {A : Type} {u v w z : A}
    (huv : u ≠ v)
    (hneq : ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w))) :
    (u ≠ w ∧ u ≠ z) ∨ (v ≠ w ∧ v ≠ z) := by
  by_cases a : u = w
  · by_cases b : v = z
    · exact (hneq (Or.inl ⟨a,b⟩)).elim
    · right
      exact ⟨fun c => huv (a.trans c.symm), b⟩
  · by_cases b : u = z
    · by_cases c : v = w
      · exact (hneq (Or.inr ⟨b,c⟩)).elim
      · right
        exact ⟨c, fun d => huv (b.trans d.symm)⟩
    · exact Or.inl ⟨a,b⟩

#print axioms two_erasure_syndrome
#print axioms same_side_distinguishes
#print axioms edge_endpoint_exists

end Cofailure


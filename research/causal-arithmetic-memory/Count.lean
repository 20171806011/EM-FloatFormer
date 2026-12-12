import Writer
noncomputable section
namespace Reference

def Labels {X Y : Type} (f : X → Y) (N : ℕ) :=
  ∃ c : X → ℕ, (∀ x, c x < N) ∧ ∀ x y, c x = c y → f x=f y

def sign (x : ℝ) := decide (0 ≤ x)

variable {X Y T : Type} {N M n : ℕ}

theorem change_labels {f : X → T} {g : Y → X} {U : Type} {h : Y → U}
    (p : Labels f N) (q : ∀ x y, f (g x)=f (g y) → h x=h y) : Labels h N := by
  obtain ⟨c,s,t⟩ := p
  exact ⟨fun y => c (g y),fun _ => s _,fun x y z => q x y (t _ _ z)⟩

theorem one_label (f : X → T) (h : ∀ x y, f x=f y) : Labels f 1 :=
  ⟨fun _ => 0,fun _ => Nat.zero_lt_one,fun x y _ => h x y⟩

theorem extend {f : X → T} {g : Y → T} {a : X → Bool} {U : Type} {h : X → U}
    (old : Labels f N) (boundary : Labels g M)
    (edge : ∀ x y, a x=true → a y=false → f x=f y → ∃ z, g z=f x)
    (sep : ∀ x y, f x=f y → a x=a y → h x=h y) : Labels h (N+M) := by
  classical
  obtain ⟨u,q,d⟩ := old
  obtain ⟨v,p,e⟩ := boundary
  let extra (x : X) := a x=true ∧ ∃ y, a y=false ∧ f x=f y
  have ex (x : X) (r : extra x) : ∃ z, g z=f x := by
    obtain ⟨s,y,t,b⟩ := r
    exact edge x y s t b
  let rank (x : X) := if r : extra x then N+v (Classical.choose (ex x r)) else u x
  refine ⟨rank,?_,?_⟩
  · intro x
    unfold rank; split
    · exact Nat.add_lt_add_left (p _) N
    exact (q x).trans_le (Nat.le_add_right _ _)
  intro x y z
  unfold rank at z
  split at z <;> split at z
  next r s =>
    have v := e _ _ (Nat.add_left_cancel z)
    rw [Classical.choose_spec (ex x r),Classical.choose_spec (ex y s)] at v
    exact sep x y v (r.1.trans s.1.symm)
  next => have := q y; omega
  next => have := q x; omega
  next r s =>
    have l := d x y z
    apply sep x y l
    cases j : a x <;> cases k : a y
    · rfl
    · exact False.elim (s ⟨k,x,j,l.symm⟩)
    · exact False.elim (r ⟨j,y,k,l⟩)
    rfl

def mask (f : Fin n → X → ℝ) (x : X) := fun i => sign (f i x)

theorem cut_sign (u v a b : ℝ) (p : 0 ≤ u) (q : v < 0) (e : sign a = sign b) :
    sign ((u*b-v*a)/(u-v)) = sign a := by
  have pos : 0 < u-v := by linarith
  by_cases k : 0 ≤ a
  · have m : 0 ≤ b := of_decide_eq_true (e.symm.trans (decide_eq_true k))
    have t := div_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg q.le k).trans
      (mul_nonneg p m))) pos.le
    rw [sign,sign,decide_eq_true t,decide_eq_true k]
  have m : b < 0 := by
    by_contra! z
    exact k (of_decide_eq_true (e.trans (decide_eq_true z)))
  have t : (u*b-v*a)/(u-v) < 0 := div_neg_of_neg_of_pos
    (sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos p m.le).trans_lt
      (mul_pos_of_neg_of_neg q (lt_of_not_ge k)))) pos
  rw [sign,sign,decide_eq_false (not_le.mpr t),decide_eq_false k]

theorem refine_mask {f : Fin (n+1) → X → ℝ} {b : Y → X}
    (old : Labels (mask (fun i : Fin n => f i.succ)) N)
    (edge : Labels (mask (fun (i : Fin n) y => f i.succ (b y))) M)
    (cut : ∀ x y, 0 ≤ f 0 x → f 0 y < 0 → ∃ z, ∀ i : Fin n,
      f i.succ (b z) = (f 0 x*f i.succ y-f 0 y*f i.succ x)/(f 0 x-f 0 y)) :
    Labels (mask f) (N+M) := by
  apply extend (a:=fun x => sign (f 0 x)) old edge
  · intro x y e t g
    have p : 0 ≤ f 0 x := of_decide_eq_true e
    have q : f 0 y < 0 := lt_of_not_ge (of_decide_eq_false t)
    obtain ⟨z,u⟩ := cut x y p q
    refine ⟨z,?_⟩
    funext i
    simp only [mask,u]
    exact cut_sign _ _ _ _ p q (congrFun g i)
  intro x y v w
  funext i
  cases i using Fin.cases
  · exact w
  next i => exact congrFun v i

end Reference

#print axioms Reference.change_labels
#print axioms Reference.one_label
#print axioms Reference.extend
#print axioms Reference.cut_sign
#print axioms Reference.refine_mask

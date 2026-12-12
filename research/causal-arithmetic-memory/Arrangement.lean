import Count
noncomputable section
namespace Reference

variable {X T I : Type} {N M n : ℕ}

theorem enlarge {f : X → T} (h : Labels f N) (q : N ≤ M) : Labels f M := by
  obtain ⟨c,p,r⟩ := h
  exact ⟨c,fun x => (p x).trans_le q,r⟩

def AffOne (f : ℝ → ℝ) := ∃ a b, ∀ t, f t=a*t+b
def Aff (f : XY → ℝ) := ∃ a b c, ∀ z, f z=a*z.1+b*z.2+c

def cross (u v x y : ℝ) := (u*y-v*x)/(u-v)

theorem cross_id {u v : ℝ} (p : 0 ≤ u) (q : v < 0) (x y a b : ℝ) :
    a*cross u v x y+b=cross u v (a*x+b) (a*y+b) := by
  have h : 0 < u-v := by linarith
  unfold cross; field_simp; ring

theorem single_cut {f : ℝ → ℝ} (e : AffOne f) :
    ∃ t, ∀ x y, 0 ≤ f x → f y < 0 → cross (f x) (f y) x y = t := by
  obtain ⟨a,b,z⟩ := e
  refine ⟨-b/a,?_⟩
  intro x y p q
  have u : a ≠ 0 := by
    intro r
    simp [z,r] at p q
    linarith
  have v : cross (f x) (f y) (f x) (f y)=0 := by unfold cross; rw [mul_comm,sub_self,zero_div]
  have w := cross_id p q x y a b
  rw [← z x,← z y,v] at w
  rw [eq_div_iff u]; linarith

theorem row_bound {f : Fin n → ℝ → ℝ} (e : ∀ i, AffOne (f i)) : Labels (mask f) (n+1) := by
  induction n with
  | zero => exact one_label _ (fun _ _ => funext fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨t,a⟩ := single_cut (e 0)
    apply refine_mask (b:=fun _ : Unit => t)
      (ih (f:=fun i => f i.succ) (fun i => e i.succ))
      (one_label _ (fun _ _ => rfl))
    intro x y p q
    refine ⟨(),?_⟩
    intro i
    obtain ⟨c,d,l⟩ := e i.succ
    rw [← a x y p q,l,l,l]
    exact cross_id p q _ _ _ _

def arc (s t u v : ℝ) (x : ℝ) : XY := (s*x+t,u*x+v)
def intersection (a b : ℝ) (x y : XY) : XY :=
  (cross a b x.1 y.1,cross a b x.2 y.2)

theorem section_aff {f : XY → ℝ} (e : Aff f) (s t u v : ℝ) :
    AffOne (fun x => f (arc s t u v x)) := by
  obtain ⟨a,b,c,h⟩ := e
  exact ⟨a*s+b*u,a*t+b*v+c,fun x => by simp only [h,arc]; ring⟩

theorem lift_cross {f : XY → ℝ} (e : Aff f) {a b : ℝ} (p : 0 ≤ a) (q : b < 0) (x y : XY) :
    f (intersection a b x y) = cross a b (f x) (f y) := by
  obtain ⟨r,s,t,h⟩ := e
  have v : 0 < a-b := by linarith
  simp only [h,intersection,cross]
  field_simp
  ring

theorem section_cut {f : XY → ℝ} (e : Aff f) : ∃ s t u v, ∀ x y, 0 ≤ f x → f y < 0 →
    ∃ z, arc s t u v z = intersection (f x) (f y) x y := by
  have zero (x y : XY) (p : 0 ≤ f x) (q : f y < 0) :
      f (intersection (f x) (f y) x y) = 0 := by
    rw [lift_cross e p q,cross,mul_comm,sub_self,zero_div]
  obtain ⟨a,b,c,h⟩ := e
  by_cases k : b = 0
  · refine ⟨0,-c/a,1,0,?_⟩
    intro x y p q
    have r : a ≠ 0 := by
      intro z
      simp [h,k,z] at p q
      linarith
    let w := intersection (f x) (f y) x y
    have m : f w=0 := zero _ _ p q
    rw [h,k] at m
    refine ⟨w.2,Prod.ext ?_ ?_⟩
    · change 0*w.2+-c/a = w.1
      rw [zero_mul,zero_add,div_eq_iff r]; linarith
    change 1*w.2+0=w.2; ring
  refine ⟨1,0,-a/b,-c/b,?_⟩
  intro x y p q
  let w := intersection (f x) (f y) x y
  have m : f w=0 := zero _ _ p q
  rw [h] at m
  refine ⟨w.1,Prod.ext ?_ ?_⟩
  · change 1*w.1+0=w.1; ring
  change -a/b*w.1+-c/b=w.2
  field_simp; linarith

theorem plane_bound {f : Fin n → XY → ℝ} (e : ∀ i, Aff (f i)) :
    Labels (mask f) (n^2+1) := by
  induction n with
  | zero => exact one_label _ (fun _ _ => funext fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨s,t,u,v,a⟩ := section_cut (e 0)
    apply enlarge (N:=n^2+1+(n+1)) _ (by nlinarith)
    apply refine_mask (b:=arc s t u v)
      (ih (f:=fun i => f i.succ) (fun i => e i.succ))
      (row_bound (fun i => section_aff (e i.succ) _ _ _ _))
    intro x y p q
    obtain ⟨z,l⟩ := a x y p q
    exact ⟨z,fun i => by rw [l]; exact lift_cross (e i.succ) p q x y⟩

theorem arrange [Fintype I] {f : I → XY → ℝ} (e : ∀ i, Aff (f i)) :
    Labels (fun x i => sign (f i x)) ((Fintype.card I)^2+1) := by
  let t := (Fintype.equivFin I).symm
  have p := plane_bound (f:=fun i => f (t i)) (fun i => e _)
  apply change_labels (g:=id) p
  intro x y h
  funext i
  obtain ⟨j,rfl⟩ := t.surjective i
  exact congrFun h j

end Reference

#print axioms Reference.enlarge
#print axioms Reference.cross_id
#print axioms Reference.single_cut
#print axioms Reference.row_bound
#print axioms Reference.section_aff
#print axioms Reference.lift_cross
#print axioms Reference.section_cut
#print axioms Reference.plane_bound
#print axioms Reference.arrange

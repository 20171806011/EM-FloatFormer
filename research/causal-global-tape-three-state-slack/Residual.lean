import Bounds

namespace Slack
noncomputable section

def agrees (n : ℕ) (f g : Target) := ∀ w : Word, w.length=n → f w=g w

def occurs (T : ℕ) (F : Target) (n : ℕ) (f : Target) :=
  ∃ u : Word, u.length+n=T ∧ f=(fun w => F (u++w))

/-- No layer contains three distinct residual functions. -/
def small (T : ℕ) (F : Target) := ∀ n f g h,
  occurs T F n f → occurs T F n g → occurs T F n h →
  disagree n f g → agrees n h f ∨ agrees n h g

def varies (n : ℕ) (f : Target) :=
  ∃ x y : Word, x.length=n ∧ y.length=n ∧ f x≠f y

variable {D : Type} [Fintype D] {μ : Model D} {o : Out} {s : S}
  {n T : ℕ} {F f g : Target}

theorem agrees_of (h : ¬ disagree n f g) : agrees n f g := by
  intro w l
  exact Classical.byContradiction fun k => h ⟨w,l,k⟩

theorem congr_test (a : agrees n f g) (d : List Row) (h : d.length=n) :
    test s o f d ↔ test s o g d := by
  constructor <;> intro b w l
  · exact (b w l).trans (a w (l.trans h))
  · exact (b w l).trans (a w (l.trans h)).symm

theorem congr_err (a : agrees n f g) : err μ o n f s = err μ o n g s := by
  unfold err
  congr 1
  apply le_antisymm <;> apply monotone <;> intro ds l <;>
    rw [congr_test (s:=s) (o:=o) a (ds.map μ.view) (by simp [l])]

theorem congr_mask (d : Row) (o : Out) (a : agrees n f g) :
    exactSet d o n f = exactSet d o n g := by
  funext z
  exact propext (congr_test a _ (List.length_replicate ..))

theorem next_occurs (h : occurs T F (n+1) f) (b : Bool) : occurs T F n (child f b) := by
  obtain ⟨u,l,rfl⟩ := h
  refine ⟨u++[b],by simp; omega,?_⟩
  funext w
  simp [child]

theorem small_err (h : err μ o T F s ≤ 11) (a : occurs T F n f) :
    ∃ z, err μ o n f z ≤ 11 := by
  obtain ⟨u,l,rfl⟩ := a
  exact residual u (by rwa [l])

theorem diff_child (h : disagree (n+1) f g) :
    ∃ b, disagree n (child f b) (child g b) := by
  obtain ⟨w,l,k⟩ := h
  cases w with
  | nil => simp at l
  | cons b w => exact ⟨b,w,Nat.succ.inj l,k⟩

theorem still_varies (v : varies (n+1) f) (h : agrees n (child f false) (child f true)) :
    varies n (child f false) := by
  have first (x : Word) (l : x.length=n+1) :
      ∃ w : Word, w.length=n ∧ child f false w=f x := by
    cases x with
    | nil => simp at l
    | cons b w =>
      refine ⟨w,Nat.succ.inj l,?_⟩
      cases b
      · rfl
      · exact h w (Nat.succ.inj l)
  obtain ⟨x,y,l,r,hxy⟩ := v
  obtain ⟨u,lu,a⟩ := first x l
  obtain ⟨w,lw,b⟩ := first y r
  exact ⟨u,w,lu,lw,by rwa [a,b]⟩

theorem assign_rows {p q : Goals}
    (width : small T F) (pm : ∀ r, occurs T F (n+1) (p r)) (qm : ∀ r, occurs T F n (q r))
    (gp : disagree (n+1) (p false) (p true)) (gq : disagree n (q false) (q true)) :
    ∃ τ : Bool → Bool → Bool, τ false ≠ τ true ∧
      ∀ r b, agrees n (child (p r) b) (q (τ r b)) := by
  have ex (r b : Bool) : ∃ i, agrees n (child (p r) b) (q i) := by
    rcases width n _ _ _ (qm false) (qm true) (next_occurs (pm r) b) gq with a|a
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  choose τ link using ex
  refine ⟨τ,?_,link⟩
  intro eq
  obtain ⟨b,w,l,ne⟩ := diff_child gp
  exact ne (by rw [link false b w l,link true b w l,eq])

#print axioms agrees_of
#print axioms congr_test
#print axioms congr_err
#print axioms congr_mask
#print axioms next_occurs
#print axioms small_err
#print axioms diff_child
#print axioms still_varies
#print axioms assign_rows
end
end Slack

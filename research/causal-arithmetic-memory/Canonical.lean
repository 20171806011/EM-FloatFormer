import Intercept
noncomputable section
namespace Reference

variable {Y : Type} {w : ℝ} {N : ℕ}

def tagOf (f : Word → Y) (a : Word) : Set.range f := ⟨f a,a,rfl⟩
def rep (f : Word → Y) (i : Set.range f) := Classical.choose i.2

theorem rep_id (f : Word → Y) (i : Set.range f) : f (rep f i) = i.val :=
  Classical.choose_spec i.2

theorem bounded {f : Word → Y} (h : Labels f N) :
    ∃ _ : Fintype (Set.range f), Fintype.card (Set.range f) ≤ N := by
  obtain ⟨c,v,s⟩ := h
  let d := fun i : Set.range f => (⟨c (rep f i),v _⟩ : Fin N)
  have z : Function.Injective d := by
    intro i j p
    apply Subtype.ext
    rw [← rep_id f i,← rep_id f j]
    exact s _ _ (congrArg Fin.val p)
  let inst := Fintype.ofInjective d z
  exact ⟨inferInstance,by simpa using Fintype.card_le_of_injective _ z⟩

def compile (w : ℝ) (f : Word → Y) : Machine (Set.range f) (Fin 3) where
  root := tagOf f []
  next i o := tagOf f (o::rep f i)
  readout i := store w (state (rep f i))
  answer := decode

def current (w : ℝ) (f : Word → Y) (a : Word) := rep f (tag (compile w f) a)

theorem current_initial (w : ℝ) (f : Word → Y) : f (current w f []) = f [] :=
  rep_id f (tagOf f [])

theorem current_step (w : ℝ) (f : Word → Y) (a : Word) (o : Letter) :
    f (current w f (o::a)) = f (o::current w f a) := rep_id f (tagOf f _)

theorem table_compiled (w : ℝ) (f : Word → Y) (a : Word) :
    table (compile w f) (tag (compile w f) a) = answer w (state (current w f a)) :=
  funext fun _ => funext fun _ => bucket_id _ _

def mark (w : ℝ) (a : Word) := fun v => answer w (state (v++a))
def Canonical {M P : Type} (C : Machine M P) (w : ℝ) :=
  ∀ a, table C (tag C a) = answer w (state a)

theorem minimal {M P : Type} [Fintype M] {C : Machine M P} (ok : Canonical C w) :
    Labels (mark w) (Fintype.card M) := by
  let t := Fintype.equivFin M
  refine ⟨fun a => (t (tag C a)).val,fun _ => Fin.isLt _,?_⟩
  intro a b e
  have x : tag C a=tag C b := t.injective (Fin.ext e)
  funext v
  rw [mark,mark,← ok,← ok,continue_tag C x v]

theorem mark_update {a b : Word} (h : mark w a = mark w b) (o : Letter) :
    mark w (o::a)=mark w (o::b) := by
  funext v
  simpa only [mark,List.append_assoc,List.cons_append,List.nil_append] using congrFun h (v++[o])

theorem canonical_exact (w : ℝ) : Canonical (compile w (mark w)) w := by
  have e (a : Word) : mark w (current w (mark w) a) = mark w a := by
    induction a with
    | nil => exact current_initial w _
    | cons o a ih => exact (current_step w _ a o).trans (mark_update ih o)
  intro a
  rw [table_compiled]
  exact congrFun (e a) []

theorem works_exact (w : ℝ) : Works (compile w (mark w)) w 0 := by
  intro a
  rw [canonical_exact w a,regret,best,sub_self]

end Reference

#print axioms Reference.rep_id
#print axioms Reference.bounded
#print axioms Reference.current_initial
#print axioms Reference.current_step
#print axioms Reference.table_compiled
#print axioms Reference.minimal
#print axioms Reference.mark_update
#print axioms Reference.canonical_exact
#print axioms Reference.works_exact

import Residual

namespace Transition
set_option maxHeartbeats 2000000

/-- Arbitrarily many fixed-position reads; no restriction to read-once. -/
structure Rule (ι : Type) where
  pos : ι
  f : Bool → Bool → Bool

def run (rs : List (Rule ι)) (x : ι → Bool) (b : Bool) : Bool :=
  rs.foldl (fun s r => r.f (x r.pos) s) b

def stable (r : Rule ι) := ∀ a, r.f a false ≠ r.f a true

def affine (g : (ι → Bool) → Bool) : Prop :=
  ∃ (c : Bool) (l : List ι), ∀ x, g x = (c ^^ xorAll (l.map x))

theorem xor_assoc4 (a b c d : Bool) :
    (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem no_reset (r : Rule ι) (h : stable r) :
    ∃ c use : Bool, ∀ a b, r.f a b = (b ^^ c ^^ (a && use)) := by
  refine ⟨r.f false false,r.f false false ^^ r.f true false,?_⟩
  intro a b
  cases a <;> cases b
  all_goals
    have h0 := h false
    have h1 := h true
    generalize r.f false false = p at *
    generalize r.f false true = q at *
    generalize r.f true false = u at *
    generalize r.f true true = v at *
    cases p <;> cases q <;> cases u <;> cases v <;> first | contradiction | decide

theorem stable_tail (rs : List (Rule ι)) (h : ∀ r ∈ rs, stable r) :
    ∃ (c : Bool) (l : List ι), ∀ x b, run rs x b = (b ^^ c ^^ xorAll (l.map x)) := by
  induction rs with
  | nil => exact ⟨false,[],by intro x b; cases b <;> rfl⟩
  | cons r s ih =>
    obtain ⟨c,l,g⟩ := ih (by intro a ha; exact h a (List.mem_cons_of_mem _ ha))
    obtain ⟨d,u,hh⟩ := no_reset r (h _ (by simp))
    refine ⟨c ^^ d, if u then r.pos::l else l,?_⟩
    intro x b
    change run s x (r.f (x r.pos) b) = _
    rw [g,hh]
    cases u <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.map_cons,xorAll]
    all_goals
      generalize x r.pos = a
      generalize xorAll (List.map x l) = k
      cases a <;> cases k <;> cases b <;> cases c <;> cases d <;> decide

theorem state_break (r : Rule ι) (h : ¬ stable r) :
    ∃ a, ∀ b, r.f a b = r.f a false := by
  classical
  by_cases h0 : r.f false false = r.f false true
  · exact ⟨false,fun b => by cases b <;> simp_all⟩
  by_cases h1 : r.f true false = r.f true true
  · exact ⟨true,fun b => by cases b <;> simp_all⟩
  exact False.elim (h (fun a => by cases a <;> assumption))

theorem run_join (p q : List (Rule ι)) (x : ι → Bool) (b : Bool) :
    run (p++q) x b = run q x (run p x b) := List.foldl_append

theorem affine_slice_or_all (rs : List (Rule ι)) (init : Bool) :
    affine (fun x => run rs x init) ∨
    ∃ (i : ι) (a c : Bool) (l : List ι),
      ∀ x, x i=a → run rs x init=(c ^^ xorAll (l.map x)) := by
  classical
  have last : ∀ s : List (Rule ι),
      (∀ u ∈ s, stable u) ∨
      ∃ p q u, s=p++u::q ∧ ¬ stable u ∧ (∀ z ∈ q, stable z) := by
    intro s
    induction s with
    | nil => left; simp
    | cons u s ih =>
      rcases ih with hs | ⟨p,q,u',hc,hh,hq⟩
      · by_cases hu : stable u
        · left
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hu
          · exact hs v hv
        · exact Or.inr ⟨[],s,u,rfl,hu,hs⟩
      · exact Or.inr ⟨u::p,q,u',by simp [hc],hh,hq⟩
  rcases last rs with hs | ⟨p,q,u,he,hu,hq⟩
  · obtain ⟨c',l',g'⟩ := stable_tail rs hs
    exact Or.inl ⟨init ^^ c',l',fun x => g' x init⟩
  · obtain ⟨c',l',g'⟩ := stable_tail q hq
    obtain ⟨a',ha⟩ := state_break u hu
    refine Or.inr ⟨u.pos,a',u.f a' false ^^ c',l',?_⟩
    intro x hx
    rw [he,run_join]
    change run q x (u.f (x u.pos) (run p x init)) = _
    rw [hx,ha,g']

/-- An affine function vanishes on every additive parallelogram. -/
theorem quartet (c : Bool) (l : List ι) (x y z w : ι → Bool)
    (h : ∀ j, (x j ^^ y j) = (z j ^^ w j)) :
    ((c ^^ xorAll (l.map x)) ^^ (c ^^ xorAll (l.map y))) =
    ((c ^^ xorAll (l.map z)) ^^ (c ^^ xorAll (l.map w))) := by
  have h' : (l.map fun j => x j ^^ y j) = (l.map fun j => z j ^^ w j) := by
    apply List.map_congr_left; intro j _; exact h j
  have ht := congrArg xorAll h'
  rw [xorAll_map,xorAll_map] at ht
  generalize xorAll (l.map x) = a at *
  generalize xorAll (l.map y) = b at *
  generalize xorAll (l.map z) = e at *
  generalize xorAll (l.map w) = f at *
  cases c <;> cases a <;> cases b <;> cases e <;> cases f <;>
    first | contradiction | rfl

def essential (F : (ι → Bool) → Bool) : Prop :=
  ∀ i t, ∃ x y z w, x i=t ∧ y i=t ∧ z i=t ∧ w i=t ∧
    (∀ j, (x j ^^ y j) = (z j ^^ w j)) ∧
    (F x ^^ F y) ≠ (F z ^^ F w)

/-- Paired interactions with at least one untouched edge in each slice obey
    essential; an arbitrary fixed reread schedule cannot compute them in one bit. -/
theorem obstruction [Nonempty ι] (F : (ι → Bool) → Bool) (h : essential F)
    (rs : List (Rule ι)) (b : Bool) : ¬ ∀ x, run rs x b=F x := by
  intro ex
  rcases affine_slice_or_all rs b with ⟨c,l,hc⟩ | ⟨i,a,c,l,hc⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨x,y,z,w,_,_,_,_,he,hn⟩ := h i false
    apply hn
    simp only [← ex, hc]
    exact quartet c l x y z w he
  · obtain ⟨x,y,z,w,hx,hy,hz,hw,he,hn⟩ := h i a
    apply hn
    rw [← ex x, ← ex y, ← ex z, ← ex w,hc x hx,hc y hy,hc z hz,hc w hw]
    exact quartet c l x y z w he

/-- An explicit four-coordinate matching is not an affine decision list.
    This is the minimal two-edge witness; arbitrary matching restrictions
    reduce to the same quartet. -/
def matching2 (x : Fin 4 → Bool) :=
  (x 0 && x 2) ^^ (x 1 && x 3)

theorem matching2_essential : essential matching2 := by
  intro i t
  have hi := i.isLt
  obtain h|h|h|h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    simp only [Fin.ext_iff]
    change i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3
    omega
  all_goals
    subst i
    cases t
  all_goals
    first
    | refine ⟨fun j => decide (j=0) && true, fun j => decide (j=0 ∨ j=1 ∨ j=3),
        fun j => decide (j=0 ∨ j=1), fun j => decide (j=0 ∨ j=3), ?_,?_,?_,?_,?_,?_⟩ <;>
        decide +kernel
    | refine ⟨fun _ => false, fun j => decide (j=1 ∨ j=3), fun j => decide (j=1),
        fun j => decide (j=3), ?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
    | refine ⟨fun j => decide (j=1), fun j => decide (j=1 ∨ j=0 ∨ j=2),
        fun j => decide (j=1 ∨ j=0), fun j => decide (j=1 ∨ j=2), ?_,?_,?_,?_,?_,?_⟩ <;>
        decide +kernel
    | refine ⟨fun _ => false, fun j => decide (j=0 ∨ j=2), fun j => decide (j=0),
        fun j => decide (j=2), ?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
    | refine ⟨fun j => decide (j=2), fun j => decide (j=2 ∨ j=1 ∨ j=3),
        fun j => decide (j=2 ∨ j=1), fun j => decide (j=2 ∨ j=3), ?_,?_,?_,?_,?_,?_⟩ <;>
        decide +kernel
    | refine ⟨fun j => decide (j=3), fun j => decide (j=3 ∨ j=0 ∨ j=2),
        fun j => decide (j=3 ∨ j=0), fun j => decide (j=3 ∨ j=2), ?_,?_,?_,?_,?_,?_⟩ <;>
        decide +kernel

theorem matching2_obstruction (rs : List (Rule (Fin 4))) (b : Bool) :
    ¬ ∀ x, run rs x b=matching2 x := obstruction _ matching2_essential rs b

end Transition

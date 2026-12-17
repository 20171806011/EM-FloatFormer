import Std

/-! A finite threshold-one panel with m disjoint stars of n ages each. -/
namespace ParFamily

abbrev Age (m n : Nat) := Fin m × Fin n
abbrev Row (m n : Nat) := Fin m × Option (Fin n)
abbrev Reply (m n : Nat) := Age m n → Bool
abbrev Panel (m n : Nat) := Row m n → Reply m n

def center (i : Fin m) : Row m n := (i,none)
def leaf (a : Age m n) : Row m n := (a.1,some a.2)
def index (a : Age m n) : Nat := a.1.val * n + a.2.val

def proxy (r : Row m n) : Reply m n := fun a => decide (r = center a.1 ∨ r = leaf a)

/-- A pair of optional row indices covers every discrepancy in the entire panel.
    This includes changes of arbitrary bits on the two rows. -/
def Ball (x : Panel m n) : Prop :=
  ∃ u v : Option (Row m n), ∀ r, some r ≠ u → some r ≠ v → x r = proxy r

def EmptyCol (x : Panel m n) (a : Age m n) : Prop := ∀ r, x r a = false

/-- Ages are ordered lexicographically, at the usual flattened index i*n+j. -/
def Lifetime (x : Panel m n) : Option (Age m n) → Prop
  | none => ∀ a, ¬EmptyCol x a
  | some b => EmptyCol x b ∧ ∀ a, index a < index b → ¬EmptyCol x a

inductive Policy (m n : Nat) : Nat → Type where
  | stop {d} (o : Option (Age m n)) : Policy m n d
  | ask {d} (r : Row m n) (next : Reply m n → Policy m n d) : Policy m n (d+1)

def run (x : Panel m n) : Policy m n d → Option (Age m n)
  | .stop o => o
  | .ask r next => run x (next (x r))

def Correct (p : Policy m n d) : Prop := ∀ x, Ball x → Lifetime x (run x p)

/-- If c is true, erase the entire center row of i. Optionally erase a single
    leaf row of the same star. These worlds are used only for lower bounds. -/
def scene (i : Fin m) (c : Bool) (l : Option (Fin n)) : Panel m n := fun r =>
  if decide (r.1 = i) && (match r.2 with | none => c | some j => decide (l = some j))
  then fun _ => false else proxy r

theorem scene_ball (i : Fin m) (c : Bool) (l : Option (Fin n)) : Ball (scene i c l) := by
  refine ⟨some (center i), l.map (fun j => leaf (i,j)), ?_⟩
  rintro ⟨u,b⟩ h1 h2
  by_cases h : u = i
  · subst u
    cases b with
    | none => simp [center] at h1
    | some j =>
      cases l <;> simp_all [leaf,scene] <;> intro he <;> simp_all
  · simp [h, scene]

theorem proxy_ball (m n : Nat) : Ball (@proxy m n) := by
  exact ⟨none,none,fun _ _ _ => rfl⟩

theorem scene_off (i : Fin m) (c : Bool) (l : Option (Fin n)) (r : Row m n)
    (h : r.1 ≠ i) : scene i c l r = proxy r := by simp [scene,h]

theorem scene_leaf_edge (i : Fin m) (c : Bool) (j : Fin n) (r : Row m n)
    (h : r ≠ leaf (i,j)) : scene i c none r = scene i c (some j) r := by
  rcases r with ⟨u,b⟩
  by_cases hu : u = i
  · subst u
    cases b with
    | none => rfl
    | some t =>
      have hn : t ≠ j := by rintro rfl; exact h rfl
      simp [scene,Ne.symm hn]
  · simp [scene,hu]

theorem scene_center_edge (i : Fin m) (l : Option (Fin n)) (r : Row m n)
    (h : r ≠ center i) : scene i false l r = scene i true l r := by
  rcases r with ⟨u,b⟩
  by_cases hu : u = i
  · subst u
    cases b with
    | none => exact False.elim (h rfl)
    | some t => rfl
  · simp [scene,hu]

theorem no_three (x : Panel m n) (hx : Ball x) (i j k : Row m n)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (a : x i ≠ proxy i) (b : x j ≠ proxy j) (c : x k ≠ proxy k) : False := by
  obtain ⟨u,v,h⟩ := hx
  have covered (t : Row m n) (ht : x t ≠ proxy t) : some t = u ∨ some t = v := by
    by_cases hu : some t = u
    · exact Or.inl hu
    · by_cases hv : some t = v
      · exact Or.inr hv
      · exact False.elim (ht (h t hu hv))
  rcases covered i a with h1|h1 <;> rcases covered j b with h2|h2 <;>
    rcases covered k c with h3|h3 <;>
    first | exact ij (Option.some.inj (h1.trans h2.symm))
          | exact jk (Option.some.inj (h2.trans h3.symm))
          | exact ik (Option.some.inj (h1.trans h3.symm))

theorem center_bad (x : Panel m n) (a : Age m n) (h : x (center a.1) a = false) :
    x (center a.1) ≠ proxy (center a.1) := by
  intro eq
  simp [eq,proxy] at h

theorem leaf_bad (x : Panel m n) (a : Age m n) (h : x (leaf a) a = false) :
    x (leaf a) ≠ proxy (leaf a) := by
  intro eq
  simp [eq,proxy] at h

theorem failed_iff (x : Panel m n) (hx : Ball x) (a : Age m n) :
    EmptyCol x a ↔ x (center a.1) a = false ∧ x (leaf a) a = false := by
  constructor
  · intro h; exact ⟨h _, h _⟩
  · rintro ⟨hc,hl⟩ r
    by_cases h1 : r = center a.1
    · simpa [h1] using hc
    by_cases h2 : r = leaf a
    · simpa [h2] using hl
    have stable : x r = proxy r := by
      apply Classical.byContradiction
      intro hr
      exact no_three x hx (center a.1) (leaf a) r (by simp [center,leaf]) (Ne.symm h2)
        (Ne.symm h1) (center_bad _ _ hc) (leaf_bad _ _ hl) hr
    simp [stable, proxy,h1,h2]

theorem only_star (x : Panel m n) (hx : Ball x) (i : Fin m)
    (hf : x (center i) ≠ proxy (center i)) (a : Age m n) (ha : EmptyCol x a) :
    a.1 = i := by
  apply Classical.byContradiction
  intro h
  exact no_three x hx (center a.1) (leaf a) (center i)
    (by simp [center,leaf]) (by simp [center,leaf]) (by simpa [center] using h)
    (center_bad _ _ (ha _)) (leaf_bad _ _ (ha _)) hf

theorem unique_failure (x : Panel m n) (hx : Ball x) {a b : Age m n}
    (ha : EmptyCol x a) (hb : EmptyCol x b) : a = b := by
  apply Classical.byContradiction
  intro h
  have diff : leaf a ≠ leaf b := by
    intro eq
    exact h (Prod.ext (congrArg (fun r : Row m n => r.1) eq)
      (Option.some.inj (congrArg (fun r : Row m n => r.2) eq)))
  exact no_three x hx (center a.1) (leaf a) (leaf b)
    (by simp [center,leaf]) diff (by simp [center,leaf])
    (center_bad _ _ (ha _)) (leaf_bad _ _ (ha _)) (leaf_bad _ _ (hb _))

theorem scene_failed (i : Fin m) (c : Bool) (l : Option (Fin n)) (a : Age m n) :
    EmptyCol (scene i c l) a ↔ c = true ∧ a.1 = i ∧ l = some a.2 := by
  rw [failed_iff _ (scene_ball i c l)]
  rcases a with ⟨u,j⟩
  by_cases h : u = i <;> by_cases hj : l = some j <;> cases c <;>
    simp [scene,center,leaf,proxy,h,hj]

theorem scene_label (i : Fin m) (c : Bool) (l : Option (Fin n)) (o : Option (Age m n)) :
    Lifetime (scene i c l) o ↔ o = (if c then l.map (fun j => (i,j)) else none) := by
  cases c with
  | false => cases o <;> simp [Lifetime,scene_failed]
  | true =>
    cases l with
    | none => cases o <;> simp [Lifetime,scene_failed]
    | some j =>
      have hf : EmptyCol (scene i true (some j)) (i,j) := (scene_failed ..).mpr ⟨rfl,rfl,rfl⟩
      have uniq {b : Age m n} (hb : EmptyCol (scene i true (some j)) b) :=
        unique_failure _ (scene_ball i true (some j)) hf hb
      cases o with
      | none =>
        constructor
        · intro h; exact False.elim (h (i,j) hf)
        · simp
      | some a =>
        constructor
        · intro h
          have he := (uniq h.1).symm
          simp [he]
        · intro h
          have he : a = (i,j) := by simpa using h
          subst a
          refine ⟨hf,?_⟩
          intro b hb hfail
          exact Nat.lt_irrefl _ ((uniq hfail) ▸ hb)

/-- A preselected mask distinguishes all lifetime labels throughout the ball. -/
def Static (mask : Row m n → Bool) : Prop :=
  ∀ x z, Ball x → Ball z → (∀ r, mask r = true → x r = z r) →
    ∀ o, Lifetime x o ↔ Lifetime z o

theorem static_exact (hn : 0 < n) (mask : Row m n → Bool) :
    Static mask ↔ ∀ r, mask r = true := by
  constructor
  · intro good r
    apply Classical.byContradiction
    intro absent
    rcases r with ⟨i,b⟩
    cases b with
    | none =>
      let j : Fin n := ⟨0,hn⟩
      have eq := good (scene i false (some j)) (scene i true (some j))
        (scene_ball ..) (scene_ball ..) (fun r h => scene_center_edge _ _ _ (by
          intro he
          subst r; exact absent h)) none
      simp [scene_label] at eq
    | some j =>
      have eq := good (scene i true none) (scene i true (some j))
        (scene_ball ..) (scene_ball ..) (fun r h => scene_leaf_edge _ _ _ _ (by
          intro he
          subst r; exact absent h)) none
      simp [scene_label] at eq
  · intro allRows x z _ _ h o
    have he : x = z := funext (fun r => h r (allRows r))
    rw [he]

#print axioms scene_ball
#print axioms proxy_ball
#print axioms scene_off
#print axioms scene_leaf_edge
#print axioms scene_center_edge
#print axioms no_three
#print axioms center_bad
#print axioms leaf_bad
#print axioms failed_iff
#print axioms only_star
#print axioms unique_failure
#print axioms scene_failed
#print axioms scene_label
#print axioms static_exact

end ParFamily

import Std

/-! Equality ports for four available colors and the universal-vertex
conversion from three to four colors. Graphs are given by an edge relation;
the cone construction needs neither symmetry nor a decidability instance.
-/
namespace M5.FourColors

abbrev Color := Fin 4

def aux₁ (x : Color) : Color := ⟨(x.val+1)%4,by omega⟩
def aux₂ (x : Color) : Color := ⟨(x.val+2)%4,by omega⟩
def aux₃ (x : Color) : Color := ⟨(x.val+3)%4,by omega⟩

theorem extend (x : Color) : x ≠ aux₁ x ∧ x ≠ aux₂ x ∧ x ≠ aux₃ x ∧
    aux₁ x ≠ aux₂ x ∧ aux₁ x ≠ aux₃ x ∧ aux₂ x ≠ aux₃ x := by
  have all : ∀ x : Color, x ≠ aux₁ x ∧ x ≠ aux₂ x ∧ x ≠ aux₃ x ∧
      aux₁ x ≠ aux₂ x ∧ aux₁ x ≠ aux₃ x ∧ aux₂ x ≠ aux₃ x := by decide
  exact all x

theorem force {x y a b c : Color} (xa : x≠a) (xb : x≠b) (xc : x≠c)
    (ya : y≠a) (yb : y≠b) (yc : y≠c) (ab : a≠b) (ac : a≠c) (bc : b≠c) : x=y := by
  have all : ∀ x y a b c : Color, x≠a → x≠b → x≠c → y≠a → y≠b → y≠c →
      a≠b → a≠c → b≠c → x=y := by decide
  exact all x y a b c xa xb xc ya yb yc ab ac bc

/-- The two ports occur first. Each port with the three helpers spans K₄;
the union of these two cliques shares the whole helper triangle. -/
def Diamond (p q a b c : Color) : Prop :=
  a≠b ∧ a≠c ∧ b≠c ∧ p≠a ∧ p≠b ∧ p≠c ∧ q≠a ∧ q≠b ∧ q≠c

theorem ports_equal {p q a b c : Color} (ok : Diamond p q a b c) : p=q := by
  obtain ⟨ab,ac,bc,pa,pb,pc,qa,qb,qc⟩ := ok
  exact force pa pb pc qa qb qc ab ac bc

theorem fill (p : Color) : Diamond p p (aux₁ p) (aux₂ p) (aux₃ p) := by
  obtain ⟨pa,pb,pc,ab,ac,bc⟩ := extend p
  exact ⟨ab,ac,bc,pa,pb,pc,pa,pb,pc⟩

theorem exists_diamond_iff (p q : Color) : (∃ a b c, Diamond p q a b c) ↔ p=q := by
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ports_equal h
  · rintro rfl
    exact ⟨_,_,_,fill _⟩

def Chain {d : Nat} (p a b c : Fin d → Color) : Prop :=
  ∀ i j, i.val + 1 = j.val → Diamond (p i) (p j) (a i) (b i) (c i)

theorem chain_ports_equal {d : Nat} {p a b c : Fin d → Color} (ok : Chain p a b c)
    (i j : Fin d) : p i = p j := by
  have zero : 0 < d := Nat.zero_lt_of_lt i.isLt
  have fixed (k : Nat) (hk : k < d) : p ⟨k,hk⟩ = p ⟨0,zero⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have prev : k < d := Nat.lt_trans (Nat.lt_succ_self _) hk
      have same := ports_equal (ok ⟨k,prev⟩ ⟨k+1,hk⟩ rfl)
      exact same.symm.trans (ih prev)
  exact (fixed _ i.isLt).trans (fixed _ j.isLt).symm

theorem chain_iff_constant {d : Nat} (p : Fin d → Color) :
    (∃ a b c, Chain p a b c) ↔ ∀ i j, p i = p j := by
  constructor
  · rintro ⟨a,b,c,ok⟩
    exact chain_ports_equal ok
  · intro same
    refine ⟨fun i => aux₁ (p i), fun i => aux₂ (p i), fun i => aux₃ (p i), ?_⟩
    intro i j _
    rw [←same i j]
    exact fill _

/-- Map the remaining three colors into 0,1,2 by removing the apex's
color. The value on the apex color itself is arbitrary and unused. -/
def omitColor (apex x : Color) : Fin 3 :=
  ⟨(if x.val < apex.val then x.val else x.val-1)%3,by omega⟩

theorem omit_injective (a u v : Color) (ua : u≠a) (va : v≠a)
    (same : omitColor a u = omitColor a v) : u=v := by
  have all : ∀ a u v : Color, u≠a → v≠a → omitColor a u = omitColor a v → u=v := by decide
  exact all a u v ua va same

def Colorable {V : Type} (adj : V → V → Prop) (k : Nat) : Prop :=
  ∃ f : V → Fin k, ∀ x y, adj x y → f x ≠ f y

def cone {V : Type} (adj : V → V → Prop) : Option V → Option V → Prop
  | none,none => False
  | some x,some y => adj x y
  | _,_ => True

/-- Adding one new vertex joined to every old vertex converts three-coloring
to four-coloring in both directions. It introduces no new loops. -/
theorem cone_iff {V : Type} (adj : V → V → Prop) :
    Colorable (cone adj) 4 ↔ Colorable adj 3 := by
  constructor
  · rintro ⟨f,ok⟩
    refine ⟨fun x => omitColor (f none) (f (some x)), ?_⟩
    intro x y edge same
    have xa := ok (some x) none trivial
    have ya := ok (some y) none trivial
    exact ok (some x) (some y) edge (omit_injective _ _ _ xa ya same)
  · rintro ⟨g,ok⟩
    let f : Option V → Fin 4 := fun
      | none => Fin.last 3
      | some x => (g x).castSucc
    refine ⟨f, ?_⟩
    intro u v edge same
    cases u with
    | none =>
      cases v with
      | none => exact edge
      | some y =>
        have e := congrArg Fin.val same
        change 3 = (g y).val at e
        have := (g y).isLt
        omega
    | some x =>
      cases v with
      | none =>
        have e := congrArg Fin.val same
        change (g x).val = 3 at e
        have := (g x).isLt
        omega
      | some y =>
        exact ok x y edge (Fin.ext (congrArg (fun i : Fin 4 => i.val) same))

/-- Explicit edge-list cone in the indexing conventions of the row reduction.
The first d entries are old edges and the last n connect one vertex to the apex. -/
def coneLeft {n d : Nat} (l : Fin d → Fin n) : Fin (d+n) → Fin (n+1) :=
  Fin.addCases (fun e => (l e).castSucc) Fin.castSucc

def coneRight {n d : Nat} (r : Fin d → Fin n) : Fin (d+n) → Fin (n+1) :=
  Fin.addCases (fun e => (r e).castSucc) (fun _ => Fin.last n)

theorem cone_loopless {n d : Nat} (l r : Fin d → Fin n) (loopless : ∀ e, l e ≠ r e) :
    ∀ j, coneLeft l j ≠ coneRight r j := by
  apply Fin.addCases
  · intro e eq
    simp only [coneLeft,coneRight,Fin.addCases_left] at eq
    exact loopless e (Fin.ext (congrArg (fun i : Fin (n+1) => i.val) eq))
  · intro x
    simp only [coneLeft,coneRight,Fin.addCases_right]
    exact Fin.ne_of_lt (Fin.castSucc_lt_last x)

theorem edge_cone_iff {n d : Nat} (l r : Fin d → Fin n) :
    (∃ f : Fin (n+1) → Fin 4, ∀ j, f (coneLeft l j) ≠ f (coneRight r j)) ↔
      (∃ g : Fin n → Fin 3, ∀ e, g (l e) ≠ g (r e)) := by
  constructor
  · rintro ⟨f,ok⟩
    let apex := f (Fin.last n)
    have no (x : Fin n) : f x.castSucc ≠ apex := by
      simpa [coneLeft,coneRight,apex] using ok (Fin.natAdd d x)
    refine ⟨fun x => omitColor apex (f x.castSucc), ?_⟩
    intro e same
    have edge : f (l e).castSucc ≠ f (r e).castSucc := by
      simpa [coneLeft,coneRight] using ok (e.castAdd n)
    exact edge (omit_injective apex _ _ (no _) (no _) same)
  · rintro ⟨g,ok⟩
    let f : Fin (n+1) → Fin 4 := Fin.lastCases (Fin.last 3) fun x => (g x).castSucc
    refine ⟨f,Fin.addCases ?_ ?_⟩
    · intro e eq
      simp only [coneLeft,coneRight,Fin.addCases_left,f,Fin.lastCases_castSucc] at eq
      exact ok e (Fin.ext (congrArg (fun i : Fin 4 => i.val) eq))
    · intro x
      simp only [coneLeft,coneRight,Fin.addCases_right,f,Fin.lastCases_castSucc,Fin.lastCases_last]
      exact Fin.ne_of_lt (Fin.castSucc_lt_last (g x))

#print axioms extend
#print axioms force
#print axioms ports_equal
#print axioms fill
#print axioms exists_diamond_iff
#print axioms chain_ports_equal
#print axioms chain_iff_constant
#print axioms omit_injective
#print axioms cone_iff
#print axioms cone_loopless
#print axioms edge_cone_iff
end M5.FourColors

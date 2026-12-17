import Std

/-!
For each query and candidate action the input lists the pairs that cannot
share a message when using that action. There are two actions. A hyperedge
contains the endpoints of one forbidden pair for each action **of the same
query**. The encoder must color histories before knowing the query. The
decoder can choose a different common action for each (color,query).
-/
namespace M5.Obstructions

variable {H Q M : Type}

abbrev Bad (H Q : Type) := Q → Bool → H → H → Bool

/-- A fixed action is valid for every pair in the indicated cell. -/
def GoodOn (bad : Bad H Q) (q : Q) (a : Bool) (cell : H → Prop) : Prop :=
  ∀ x y, cell x → cell y → bad q a x y = false

def CellWorks (bad : Bad H Q) (cell : H → Prop) : Prop :=
  ∀ q, ∃ a, GoodOn bad q a cell

/-- The hyperedge is represented by four endpoints; the pairs may overlap. -/
def Edge (bad : Bad H Q) (q : Q) (x y u v : H) : Prop :=
  bad q false x y = true ∧ bad q true u v = true

def Support (x y u v z : H) : Prop := z = x ∨ z = y ∨ z = u ∨ z = v

theorem cell_fails_iff (bad : Bad H Q) (cell : H → Prop) :
    ¬CellWorks bad cell ↔ ∃ q x y u v, Edge bad q x y u v ∧
      cell x ∧ cell y ∧ cell u ∧ cell v := by
  classical
  constructor
  · intro fail
    unfold CellWorks at fail
    obtain ⟨q, hn⟩ := Classical.not_forall.mp fail
    have pair (a : Bool) : ∃ x y, cell x ∧ cell y ∧ bad q a x y = true := by
      have no : ¬GoodOn bad q a cell := fun h => hn ⟨a,h⟩
      unfold GoodOn at no
      simp only [Classical.not_forall, Bool.not_eq_false] at no
      obtain ⟨x,y,hx,hy,e⟩ := no
      exact ⟨x,y,hx,hy,e⟩
    obtain ⟨x,y,hx,hy,xy⟩ := pair false
    obtain ⟨u,v,hu,hv,uv⟩ := pair true
    exact ⟨q,x,y,u,v,⟨xy,uv⟩,hx,hy,hu,hv⟩
  · rintro ⟨q,x,y,u,v,⟨xy,uv⟩,hx,hy,hu,hv⟩ works
    obtain ⟨a,h⟩ := works q
    cases a with
    | false => exact Bool.noConfusion ((h x y hx hy).symm.trans xy)
    | true => exact Bool.noConfusion ((h u v hu hv).symm.trans uv)

/-- Every inclusion-minimal failing cell is exactly the union of two pairs.
In particular, for irreflexive bad pairs, its size is between two and four. -/
theorem minimal_cell_support (bad : Bad H Q) (cell : H → Prop)
    (fails : ¬CellWorks bad cell)
    (minimal : ∀ sub : H → Prop, (∀ z, sub z → cell z) → ¬CellWorks bad sub →
      ∀ z, cell z → sub z) :
    ∃ q x y u v, Edge bad q x y u v ∧ ∀ z, cell z ↔ Support x y u v z := by
  obtain ⟨q,x,y,u,v,edge,hx,hy,hu,hv⟩ := (cell_fails_iff bad cell).mp fails
  have sub : ∀ z, Support x y u v z → cell z := by
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have failSmall : ¬CellWorks bad (Support x y u v) := by
    apply (cell_fails_iff bad _).mpr
    exact ⟨q,x,y,u,v,edge,by simp [Support],by simp [Support],
      by simp [Support],by simp [Support]⟩
  exact ⟨q,x,y,u,v,edge,fun z => ⟨minimal _ sub failSmall z, sub z⟩⟩

/-- A selector must use the same action for every history of a color. -/
def Safe (bad : Bad H Q) (color : H → M) (act : M → Q → Bool) : Prop :=
  ∀ q x y, color x = color y → bad q (act (color x) q) x y = false

/-- Weak hypergraph coloring: a constant color on four endpoints is forbidden
when their first pair rules out false and their second pair rules out true. -/
def Proper (bad : Bad H Q) (color : H → M) : Prop :=
  ∀ q x y u v, bad q false x y = true → bad q true u v = true →
    color x = color y → color x = color u → color x = color v → False

theorem safe_implies_proper {bad : Bad H Q} {c : H → M} {act : M → Q → Bool}
    (safe : Safe bad c act) : Proper bad c := by
  intro q x y u v xy uv eqxy eqxu eqxv
  have left := safe q x y eqxy
  have right := safe q u v (eqxu.symm.trans eqxv)
  rw [←eqxu] at right
  cases h : act (c x) q with
  | false => rw [h,xy] at left; contradiction
  | true => rw [h,uv] at right; contradiction

/-- Finitely check whether the first action has a bad pair inside a color. -/
def firstFails [DecidableEq M] (rows : List H) (bad : Bad H Q) (c : H → M)
    (m : M) (q : Q) : Bool :=
  rows.any fun x => rows.any fun y =>
    decide (c x = m) && decide (c y = m) && bad q false x y

/-- False means use the first action; true means use the second action. -/
def selectAction [DecidableEq M] (rows : List H) (bad : Bad H Q) (c : H → M) :
    M → Q → Bool := firstFails rows bad c

theorem firstFails_iff [DecidableEq M] (rows : List H) (complete : ∀ x, x ∈ rows)
    (bad : Bad H Q) (c : H → M) (m : M) (q : Q) :
    firstFails rows bad c m q = true ↔ ∃ x y, c x = m ∧ c y = m ∧ bad q false x y = true := by
  simp only [firstFails, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x,_,y,_,⟨hx,hy⟩,h⟩
    exact ⟨x,y,hx,hy,h⟩
  · rintro ⟨x,y,hx,hy,h⟩
    exact ⟨x,complete x,y,complete y,⟨hx,hy⟩,h⟩

theorem selected_safe [DecidableEq M] (rows : List H) (complete : ∀ x, x ∈ rows)
    {bad : Bad H Q} {c : H → M} (proper : Proper bad c) :
    Safe bad c (selectAction rows bad c) := by
  intro q x y same
  change bad q (firstFails rows bad c (c x) q) x y = false
  have iff' := firstFails_iff rows complete bad c (c x) q
  cases problem : firstFails rows bad c (c x) q with
  | false =>
    cases xy : bad q false x y with
    | false => rfl
    | true =>
      have e := iff'.mpr ⟨x,y,rfl,same.symm,xy⟩
      rw [problem] at e
      contradiction
  | true =>
    obtain ⟨u,v,cu,cv,uv⟩ := iff'.mp problem
    cases xy : bad q true x y with
    | false => rfl
    | true => exact False.elim (proper q u v x y uv xy (cu.trans cv.symm) cu (cu.trans same))

/-- For every given encoder, feasibility is exactly proper coloring. The
right-to-left direction returns the executable selector defined above. -/
theorem menu_iff_proper [DecidableEq M] (rows : List H) (complete : ∀ x, x ∈ rows)
    (bad : Bad H Q) (c : H → M) :
    (∃ act : M → Q → Bool, Safe bad c act) ↔ Proper bad c :=
  ⟨fun ⟨_,h⟩ => safe_implies_proper h,
    fun h => ⟨_, selected_safe rows complete h⟩⟩

def Feasible (bad : Bad H Q) (K : Nat) : Prop :=
  ∃ (c : H → Fin K) (act : Fin K → Q → Bool), Safe bad c act

def Colorable (bad : Bad H Q) (K : Nat) : Prop := ∃ c : H → Fin K, Proper bad c

theorem budget_iff_colorable (rows : List H) (complete : ∀ x, x ∈ rows)
    (bad : Bad H Q) (K : Nat) : Feasible bad K ↔ Colorable bad K := by
  constructor
  · rintro ⟨c,act,works⟩
    exact ⟨c,safe_implies_proper works⟩
  · rintro ⟨c,ok⟩
    exact ⟨c,_,selected_safe rows complete ok⟩

def Least (P : Nat → Prop) (K : Nat) : Prop := P K ∧ ∀ n < K, ¬P n

/-- No message penalty is hidden by the reduction: the two optimization
problems have precisely the same minimizers in the alphabet cardinality. -/
theorem minimum_iff_chromatic (rows : List H) (complete : ∀ x, x ∈ rows)
    (bad : Bad H Q) (K : Nat) : Least (Feasible bad) K ↔ Least (Colorable bad) K := by
  simp only [Least, budget_iff_colorable rows complete]

def gapBad [DecidableEq H] (j : Q → Bool → H → Nat) (g : Nat) : Bad H Q :=
  fun q a x y => decide (x ≠ y ∧ j q a x < j q a y + g ∧ j q a y < j q a x + g)

/-- g = 1 gives exact separation; g = 2 excludes both equal and adjacent
integer starts. The selected action is computed from the common message. -/
theorem safe_iff_gaps [DecidableEq H] (j : Q → Bool → H → Nat) (g : Nat)
    (c : H → M) (act : M → Q → Bool) :
    Safe (gapBad j g) c act ↔ ∀ q x y, x ≠ y → c x = c y →
      j q (act (c x) q) x + g ≤ j q (act (c y) q) y ∨
      j q (act (c y) q) y + g ≤ j q (act (c x) q) x := by
  constructor
  · intro safe q x y ne same
    have ok := safe q x y same
    rw [←same]
    simp only [gapBad, decide_eq_false_iff_not] at ok
    by_cases h : j q (act (c x) q) x + g ≤ j q (act (c x) q) y
    · exact Or.inl h
    · apply Or.inr
      apply Classical.byContradiction
      intro h'
      exact ok ⟨ne,by omega,by omega⟩
  · intro gaps q x y same
    simp only [gapBad, decide_eq_false_iff_not]
    rintro ⟨ne,lt,gt⟩
    obtain h | h := gaps q x y ne same <;> rw [←same] at h <;> omega

#print axioms cell_fails_iff
#print axioms minimal_cell_support
#print axioms safe_implies_proper
#print axioms firstFails_iff
#print axioms selected_safe
#print axioms menu_iff_proper
#print axioms budget_iff_colorable
#print axioms minimum_iff_chromatic
#print axioms safe_iff_gaps
end M5.Obstructions

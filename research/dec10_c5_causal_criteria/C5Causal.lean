import Std

namespace C5Causal

def truth (origin role : Bool) := xor origin role
def followPhase (o _l h : Bool) := truth o h
def viaRole (o l h : Bool) := xor (xor (truth o l) l) h

theorem same_grid (origin l h : Bool) :
    followPhase origin l h = viaRole origin l h := by
  cases origin <;> cases l <;> cases h <;> decide

/-- Fair local phase origin makes the binary H-only accuracy exactly one half. -/
theorem role_only_one_hit (reader : Bool → Bool) (h : Bool) :
    (if reader h = truth false h then 1 else 0) +
    (if reader h = truth true h then 1 else 0) = 1 := by
  cases h <;> cases reader false <;> cases reader true <;> decide

/-- Held recipient choice (origin, role), changed donor origin and role:
the donor truth is the same, but a local role reader flips it. -/
theorem same_truth_opposite_role (o r : Bool) :
    truth (!o) (!r) = truth o r ∧
    viaRole o r (!r) ≠ truth (!o) (!r) := by
  cases o <;> cases r <;> decide

/-- Four distinct signed quarter-turns; two slots are the antipodes of the recipient. -/
def antipode (v : Fin 4) : Fin 4 := ⟨(v.val+2)%4, Nat.mod_lt _ (by decide)⟩
def literal (_recv : Fin 4) (donor : Fin 4) (_match : Bool) := donor
def toggle (recv _donor : Fin 4) (sameTag : Bool) :=
  if sameTag then recv else antipode recv

theorem same_tag_factual (p : Fin 4) : toggle p p true = literal p p true := rfl
theorem opposite_twin_perfect (p : Fin 4) :
    toggle p (antipode p) false = literal p (antipode p) false := rfl

theorem third_phase_separates (p q : Fin 4) (h1 : q ≠ p) (h2 : q ≠ antipode p)
    (sameTag : Bool) : toggle p q sameTag ≠ literal p q sameTag := by
  cases sameTag
  · exact Ne.symm h2
  · exact Ne.symm h1

theorem no_h_change_no_intervention_change {L H P : Type}
    (f : L → H → P) (l0 l1 : L) (h0 h1 : H) (same : h0 = h1) :
    f l0 h0 = f l0 h1 ∧ f l1 h1 = f l1 h0 := by
  cases same
  exact ⟨rfl,rfl⟩

structure Grid where
  A : Int
  B : Int
  C : Int
  D : Int

def Hnum (g : Grid) := g.A-g.C+g.D-g.B
def Lnum (g : Grid) := g.A-g.D+g.C-g.B
def interactionNum (g : Grid) := (g.A-g.C)-(g.D-g.B)

theorem attribution_balance (g : Grid) :
    Hnum g + Lnum g = 2*(g.A-g.B) := by unfold Hnum Lnum; omega

theorem two_directional_contrasts (g : Grid) :
    Hnum g + interactionNum g = 2*(g.A-g.C) ∧
    Hnum g - interactionNum g = 2*(g.D-g.B) := by
  unfold Hnum interactionNum; omega

/-- Difference of one available prediction can be faked by tag-driven
confidence if correct ordering signs stay fixed on both recipient contexts. -/
theorem confidence_not_phase :
    let g := Grid.mk 100 (-100) 1 (-1)
    g.A - g.C = 99 ∧ g.D - g.B = 99 ∧ 0 < g.C ∧ g.D < 0 := by decide

def bitGrid (read : Bool → Bool → Bool) :
    Bool × Bool × Bool × Bool := (read false false, read true true,
                                  read false true, read true false)

/-- Controlled rectangle: if truth-follow holds at both nuisance levels
for both truth levels, this collapse to the truth axis is pointwise on the grid. -/
theorem independent_two_by_two_identifies
    (read : Bool → Bool → Bool)
    (m : bitGrid read = (false,true,false,true))
    (q tag : Bool) : read q tag = q := by
  simp only [bitGrid, Prod.mk.injEq] at m
  rcases m with ⟨a,b,c,d⟩
  cases q <;> cases tag <;> assumption

theorem same_truth_test_alone_is_not_sufficient :
    let f : Bool → Bool → Bool := fun _ _ => false
    f false false = f false true ∧ f true false = f true true ∧ f true false ≠ true := by decide


/-- Without a tested donor at (q₀,n₀), an arbitrary frozen reader can agree
everywhere observed and violate truth-following at exactly that point. -/
def missingCell (q0 tag0 q tag : Bool) : Bool :=
  if q=q0 ∧ tag=tag0 then !q else q

theorem missing_cell_cannot_certify (q0 tag0 : Bool) :
    (∀ q tag, (q ≠ q0 ∨ tag ≠ tag0) → missingCell q0 tag0 q tag = q) ∧
    missingCell q0 tag0 q0 tag0 ≠ q0 := by
  constructor
  · intro q tag h
    rcases h with h | h <;> simp [missingCell,h]
  · cases q0 <;> simp [missingCell]

/-- Correct h-only readout can coexist with a full reader that ignores the
explicit phase coordinate of h and transports its role instead. -/
def fullIgnoringPhase (o l : Bool) (h : Bool × Bool) := viaRole o l h.2
def onlyReadPhase (h : Bool × Bool) := h.1

theorem perfect_h_only_does_not_identify_full_use (o l r : Bool) :
    onlyReadPhase (truth o r,r) = truth o r ∧
    fullIgnoringPhase o l (truth o r,r) = truth o r ∧
    fullIgnoringPhase o l (!(truth o r),r) = fullIgnoringPhase o l (truth o r,r) := by
  exact ⟨rfl,(same_grid o l r).symm,rfl⟩

end C5Causal

#print axioms C5Causal.same_grid
#print axioms C5Causal.role_only_one_hit
#print axioms C5Causal.same_truth_opposite_role
#print axioms C5Causal.same_tag_factual
#print axioms C5Causal.opposite_twin_perfect
#print axioms C5Causal.third_phase_separates
#print axioms C5Causal.no_h_change_no_intervention_change
#print axioms C5Causal.attribution_balance
#print axioms C5Causal.two_directional_contrasts
#print axioms C5Causal.confidence_not_phase
#print axioms C5Causal.independent_two_by_two_identifies
#print axioms C5Causal.same_truth_test_alone_is_not_sufficient
#print axioms C5Causal.missing_cell_cannot_certify
#print axioms C5Causal.perfect_h_only_does_not_identify_full_use

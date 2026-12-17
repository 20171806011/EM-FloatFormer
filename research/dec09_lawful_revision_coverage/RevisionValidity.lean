import Std

namespace RevisionValidity

inductive Walk (edge : V → V → Prop) : V → V → Prop
  | nil (x : V) : Walk edge x x
  | cons (h : edge x y) (w : Walk edge y z) : Walk edge x z

theorem append_walk (p : Walk e x y) (q : Walk e y z) : Walk e x z := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact Walk.cons h (ih q)

theorem reverse_walk (symm : ∀ ⦃a b⦄, e a b → e b a) (p : Walk e x y) :
    Walk e y x := by
  induction p with
  | nil => exact Walk.nil _
  | cons h _ ih => exact append_walk ih (Walk.cons (symm h) (Walk.nil _))

theorem residual_walk (r : V → Bool) (edge : V → V → Prop)
    (ok : ∀ a b, edge a b → r a = r b) (w : Walk edge x y) : r x = r y := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (ok _ _ h).trans ih

theorem xor_same_iff (a b c : Bool) : ((a ^^ c) = (b ^^ c)) ↔ (a = b) := by
  cases a <;> cases b <;> cases c <;> decide

theorem compare_delta_iff_residual
    (pred0 pred1 truth0 truth1 : Bool) :
    ((pred0 ^^ pred1) = (truth0 ^^ truth1)) ↔
    ((pred0 ^^ truth0) = (pred1 ^^ truth1)) := by
  cases pred0 <;> cases pred1 <;> cases truth0 <;> cases truth1 <;> decide

theorem residual_class_iff_walk (edge : V → V → Prop)
    (hs : ∀ ⦃a b⦄, edge a b → edge b a) (root x y : V) :
    (∀ r : V → Bool, r root = false →
       (∀ a b, edge a b → r a = r b) → r x = r y) ↔ Walk edge x y := by
  classical
  constructor
  · intro h
    by_cases absent : Walk edge x y
    · exact absent
    exfalso
    let indicator : V → Bool := fun v => decide (Walk edge x v)
    let r : V → Bool := fun v => indicator v ^^ indicator root
    have anchored : r root = false := by simp [r]
    have adjacent : ∀ a b, edge a b → r a = r b := by
      intro a b ep
      have iffR : Walk edge x a ↔ Walk edge x b :=
        ⟨fun p => append_walk p (Walk.cons ep (Walk.nil _)),
         fun p => append_walk p (Walk.cons (hs ep) (Walk.nil _))⟩
      have eqi : indicator a = indicator b := by
        unfold indicator
        simp [iffR]
      exact (xor_same_iff _ _ _).2 eqi
    have eqi := (xor_same_iff _ _ _).1 (h r anchored adjacent)
    have hi : indicator x = true := by simp [indicator, Walk.nil x]
    have hj : indicator y = false := by simp [indicator, absent]
    rw [hi,hj] at eqi
    cases eqi
  · intro w r _ ok
    exact residual_walk r edge ok w

structure Panel where
  ref : Bool
  u : Bool
  v : Bool
deriving DecidableEq

def wnd1 (p : Panel) := (p.ref,p.u)
def wnd2 (p : Panel) := (p.ref,p.v)

def legalSingle (p q : Panel) : Prop :=
  wnd1 p = wnd1 q ∨ wnd2 p = wnd2 q

def factA (p : Panel) : Bool := p.ref ^^ p.u ^^ p.v
def factB (p : Panel) : Bool := p.v
def badB (p : Panel) : Bool := p.v ^^ p.ref
def refPatch (p : Panel) : Panel := {p with ref := !p.ref}

theorem legal_single_keeps_ref (p q : Panel) (h : legalSingle p q) :
    p.ref = q.ref := by
  rcases h with h | h
  · exact congrArg Prod.fst h
  · exact congrArg Prod.fst h

theorem bad_baseline_correct (p : Panel) (h : p.ref = false) : badB p = factB p := by
  simp [badB, factB, h]

theorem bad_passes_every_legal_single_delta (p q : Panel) (h : legalSingle p q) :
    ((badB p) ^^ (badB q)) = ((factB p) ^^ (factB q)) := by
  apply (compare_delta_iff_residual _ _ _ _).2
  have e := legal_single_keeps_ref p q h
  cases p with
  | mk r u v =>
    cases q with
    | mk s u' v' =>
      simp only at e
      subst s
      cases r <;> cases u <;> cases u' <;> cases v <;> cases v' <;> decide

theorem two_genuine_evidence_coordinates (p : Panel) :
    factA {p with u := !p.u} = !factA p ∧ factA {p with v := !p.v} = !factA p := by
  cases p with
  | mk r u v => cases r <;> cases u <;> cases v <;> decide

theorem coupled_reference_changes_only_A (p : Panel) :
    factA (refPatch p) = !factA p ∧ factB (refPatch p) = factB p := by
  cases p with
  | mk r u v => cases r <;> cases u <;> cases v <;> decide

theorem coupled_reference_exposes_bad_B (p : Panel) :
    badB (refPatch p) = !badB p := by
  cases p with
  | mk r u v => cases r <;> cases u <;> cases v <;> decide

def onlineB (p : Panel) (touchedRef : Bool) := p.v ^^ touchedRef

theorem every_reset_baseline_can_be_correct (p : Panel) :
    onlineB p false = factB p := by
  simp [onlineB, factB]

theorem history_patch_differs_from_reset_at_same_panel (p : Panel) :
    onlineB (refPatch p) true ≠ onlineB (refPatch p) false := by
  cases p with
  | mk r u v => cases r <;> cases u <;> cases v <;> decide

theorem higher_degree_coeff_isolated (lo target : Bool) (hl : lo = false)
    (value : (lo ^^ target) = false) : target = false := by
  simpa [hl] using value

end RevisionValidity

#print axioms RevisionValidity.append_walk
#print axioms RevisionValidity.reverse_walk
#print axioms RevisionValidity.residual_walk
#print axioms RevisionValidity.xor_same_iff
#print axioms RevisionValidity.compare_delta_iff_residual
#print axioms RevisionValidity.residual_class_iff_walk
#print axioms RevisionValidity.legal_single_keeps_ref
#print axioms RevisionValidity.bad_baseline_correct
#print axioms RevisionValidity.bad_passes_every_legal_single_delta
#print axioms RevisionValidity.two_genuine_evidence_coordinates
#print axioms RevisionValidity.coupled_reference_changes_only_A
#print axioms RevisionValidity.coupled_reference_exposes_bad_B
#print axioms RevisionValidity.every_reset_baseline_can_be_correct
#print axioms RevisionValidity.history_patch_differs_from_reset_at_same_panel
#print axioms RevisionValidity.higher_degree_coeff_isolated

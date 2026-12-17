import Std

namespace OperatorBridge

structure IQ where
  re : Int
  im : Int
deriving DecidableEq, Repr

def edgeIm (x y : IQ) := x.im*y.re - x.re*y.im
def edgeRe (x y : IQ) := x.re*y.re + x.im*y.im
def signFlip (q : Bool) (x : Int) := if q then -x else x
def flip (b : Bool) (x : IQ) : IQ := ⟨signFlip b x.re, signFlip b x.im⟩
def sq (x : Int) := x*x

theorem both_signs_edge (b c : Bool) (x y : IQ) :
    edgeIm (flip b x) (flip c y) = signFlip (xor b c) (edgeIm x y) := by
  cases b <;> cases c <;> simp [edgeIm, flip, signFlip, Int.neg_mul, Int.mul_neg] <;> omega

theorem both_signs_real_edge (b c : Bool) (x y : IQ) :
    edgeRe (flip b x) (flip c y) = signFlip (xor b c) (edgeRe x y) := by
  cases b <;> cases c <;> simp [edgeRe, flip, signFlip, Int.neg_mul, Int.mul_neg] <;> omega

theorem same_sign_squared_residual (b : Bool) (x y : Int) :
    sq (signFlip b x - signFlip b y) = sq (x-y) := by
  cases b
  · rfl
  · have hh : -x - -y = -(x-y) := by omega
    simp [signFlip, sq, hh, Int.neg_mul, Int.mul_neg]

/-- When the sign of a patch is transported to its aligned mate, an edge can change
sign in each view but their squared disagreement is unchanged, even if nonzero. -/
theorem xwin_squared_edge_sign_invariance (b c : Bool) (x y u v : IQ) :
    sq (edgeIm (flip b x) (flip c y) - edgeIm (flip b u) (flip c v)) =
    sq (edgeIm x y - edgeIm u v) := by
  simp only [both_signs_edge, same_sign_squared_residual]

theorem nonzero_opposite_edges_both_consistent :
    edgeIm ⟨0,1⟩ ⟨1,0⟩ = 1 ∧ edgeIm ⟨0,-1⟩ ⟨1,0⟩ = -1 ∧
      sq (edgeIm ⟨0,1⟩ ⟨1,0⟩ - edgeIm ⟨0,1⟩ ⟨1,0⟩) =
      sq (edgeIm ⟨0,-1⟩ ⟨1,0⟩ - edgeIm ⟨0,-1⟩ ⟨1,0⟩) := by decide

theorem real_collinear_imaginary_alias :
    edgeIm ⟨1,0⟩ ⟨1,0⟩ = edgeIm ⟨-1,0⟩ ⟨1,0⟩ ∧
      edgeRe ⟨1,0⟩ ⟨1,0⟩ ≠ edgeRe ⟨-1,0⟩ ⟨1,0⟩ := by decide

theorem nonzero_equal_imaginary_alias :
    edgeIm ⟨3,4⟩ ⟨5,0⟩ = edgeIm ⟨-3,4⟩ ⟨5,0⟩ ∧
      edgeIm ⟨3,4⟩ ⟨5,0⟩ ≠ 0 ∧
      edgeRe ⟨3,4⟩ ⟨5,0⟩ ≠ edgeRe ⟨-3,4⟩ ⟨5,0⟩ ∧
      3*3+4*4 = (-3 : Int)*(-3)+4*4 := by decide

structure Record where
  amplitude : Bool
  c5 : Bool
  other : Bool
deriving DecidableEq

abbrev H := Bool × Bool
def keep (x : Record) : H := (x.amplitude,x.c5)
def forget (x : Record) : H := (x.amplitude,x.other)

theorem no_h_constraint_from_backbone_term {B : Type} (hw : B → B → Int)
    (z : B) (z' : B) (h1 h2 : H) :
    (fun (_u : H) (_ : H) => hw z z') h1 h2 = hw z z' := rfl

/-- Two same-capacity summaries of one shared backbone have identical objective
on overlapping views when both stabilize their own retained sign. Loss without h
includes HW/gain/CFO and the backbone-only cross-window terms, however nonzero. -/
theorem equal_recon_and_operator_loss {Prediction : Type}
    (backboneOnly : Int)
    (recon : Prediction → Int) (head : Bool → Prediction)
    (x y : Record)
    (amplitude : x.amplitude = y.amplitude)
    (stableTarget : x.c5 = y.c5)
    (stableOther : x.other = y.other) :
    recon (head (keep x).1) + backboneOnly +
        (if keep x = keep y then 0 else 1) =
    recon (head (forget x).1) + backboneOnly +
        (if forget x = forget y then 0 else 1) := by
  simp [keep, forget, amplitude, stableTarget, stableOther]

theorem target_decodes (x : Record) : (keep x).2 = x.c5 := rfl

theorem no_reader_gets_both_twins (d : H → Bool) (a u : Bool) :
    ¬ (d (forget ⟨a,false,u⟩) = false ∧ d (forget ⟨a,true,u⟩) = true) := by
  change ¬ (d (a,u) = false ∧ d (a,u) = true)
  cases d (a,u) <;> decide


/-- Against balanced ±a targets any one real-valued scalar prediction p pays
the variance a² in average squared error. Here the loss is doubled on Int. -/
theorem signed_target_floor (p a : Int) :
    sq (p - a) + sq (p + a) = 2 * sq a + 2 * sq p := by
  unfold sq
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_comm]
  omega

theorem phase_blind_pair_floor (p a : Int) :
    2 * sq a ≤ sq (p - a) + sq (p + a) := by
  rw [signed_target_floor]
  have h : 0 ≤ p*p := by
    rcases Int.le_total 0 p with h | h
    · exact Int.mul_nonneg h h
    · have ha : 0 ≤ -p := by omega
      have hb := Int.mul_nonneg ha ha
      simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hb
  unfold sq
  omega

end OperatorBridge

#print axioms OperatorBridge.both_signs_edge
#print axioms OperatorBridge.both_signs_real_edge
#print axioms OperatorBridge.same_sign_squared_residual
#print axioms OperatorBridge.xwin_squared_edge_sign_invariance
#print axioms OperatorBridge.nonzero_opposite_edges_both_consistent
#print axioms OperatorBridge.real_collinear_imaginary_alias
#print axioms OperatorBridge.nonzero_equal_imaginary_alias
#print axioms OperatorBridge.no_h_constraint_from_backbone_term
#print axioms OperatorBridge.equal_recon_and_operator_loss
#print axioms OperatorBridge.target_decodes
#print axioms OperatorBridge.no_reader_gets_both_twins
#print axioms OperatorBridge.signed_target_floor
#print axioms OperatorBridge.phase_blind_pair_floor

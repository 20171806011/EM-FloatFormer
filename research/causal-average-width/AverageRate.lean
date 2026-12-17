import ScoredWindow
namespace Window
open Rolling Bridge Beacon

variable {k b m : Nat} {E : Encoder b} {h : Word} {loss : Rat → Bool → Rat} {C : Rat}

theorem price_convert (p : 0<k) (cap : 10*b≤31*k) (a : Legal 8 h)
    (ad : Admissible 8 E) (out : Report b) (u : price C loss) :
    (↑(4*k*96^(4*k)) : Rat)<640*C*weightedLoss k E out loss h := by
  have r (i : Nat) (_ : i<8^(4*k)) :
      (↑(actual k h (4*k) i * bad (mask k E (verdict out) h i)) : Rat) ≤
       C*((actual k h (4*k) i : Rat) * pathLoss k E out loss h i) := by
    rw [Rat.natCast_mul,←Rat.mul_assoc C,Rat.mul_comm C,Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left (path_pay E out u h i) Rat.natCast_nonneg
  have t := pay_sum _ _ _ r
  have z := Rat.natCast_lt_natCast.mpr (bit_risk p cap a ad (verdict out))
  rw [Rat.natCast_mul 160] at z
  rw [Nat.mul_assoc 4 k,Rat.natCast_mul 4]
  unfold weightedLoss
  grind

theorem average_lower (p : 0<k) (cap : 10*b≤31*k) (a : Legal 8 h)
    (ad : Admissible 8 E) (out : Report b) :
    (↑(4*k*96^(4*k)) : Rat)<20480*weightedLoss k E out ae h ∧
    (↑(4*k*96^(4*k)) : Rat)<655360*weightedLoss k E out se h := by
  have u := price_convert p cap a ad out ae_unit
  have v := price_convert p cap a ad out se_unit
  rw [show (640:Rat)*32=20480 by decide +kernel] at u
  rw [show (640:Rat)*1024=655360 by decide +kernel] at v
  exact ⟨u,v⟩

def Exact (k letter b : Nat) :=
  ∃ (enc : Encoder b) (out : Report b), Admissible 8 enc ∧
     ∀ w, Legal 8 w → (channel k w letter : Rat)=96*out w.length (run enc w)

theorem both_exact (p : 0<k) : Exact k 0 (7*k) ∧ Exact k 1 (3*k) := by
  have u : 0<3*k := by omega
  obtain ⟨f,F,a,l⟩ := frame u (three_spaced p).bound
    (cover_pad (rows_cover p) (Nat.le_refl _))
  obtain ⟨g,G,c,t⟩ := frame u (seven_bound u) (cover_pad (seven_cover u) (Nat.le_refl _))
  constructor
  · refine ⟨f,(fun i z => prob ((F i z).testBit 0)),a,?_⟩
    intro w q
    simp only [l w q]
    exact (forecast_channels k w).1
  · refine ⟨g,(fun i z => prob ((G i z).testBit 0)),c,?_⟩
    intro w q
    simp only [t w q]
    exact (forecast_channels k w).2

theorem comparison (r : k=5*m+4) :
    Exact k 1 (3*k) ∧ Exact k 0 (7*k) ∧
    (∀ b, 10*b≤31*k → ∀ enc : Encoder b, Admissible 8 enc →
     ∀ (out : Report b) (hist : Word), Legal 8 hist →
        (↑(4*k*96^(4*k)) : Rat)<20480*weightedLoss k enc out ae hist ∧
        (↑(4*k*96^(4*k)) : Rat)<655360*weightedLoss k enc out se hist) := by
  have p : 0<k := by omega
  exact ⟨(both_exact p).2,(both_exact p).1,
    fun _ cap _ a out _ l => average_lower p cap l a out⟩

end Window

#print axioms Window.price_convert
#print axioms Window.average_lower
#print axioms Window.both_exact
#print axioms Window.comparison

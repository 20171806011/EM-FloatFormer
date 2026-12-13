import CarryMinimum

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {c : ℝ}

/-- Construct supported binary diagnostic pairs by the two endpoint deficits. -/
def DiagnosticXY (c x y : ℝ) (A : Pair Bool) :=
  Shared A ∧ deficit A c = x ∧ deficit (flipPair A) c = y

theorem shape_binary {x y p q : ℝ} (k : c < 1) (l : 0 < q)
    (m : q < 1) (n : q ≤ p) (v : p ≤ 1)
    (e : pp (c*(1-q)-(1-p)) = x) (f : pp (c*p-q) = y) :
    ∃ A : Pair Bool, DiagnosticXY c x y A := by
  refine ⟨⟨toss p (l.le.trans n) v,toss q l.le m.le⟩,?_,?_,?_⟩
  · intro i _
    cases i <;> simp [toss,l,m]
  · have a : c*q-p ≤ 0 := by linarith only [mul_lt_mul_of_pos_right k l,n]
    simpa [deficit,tail,flipPair,Fintype.sum_bool,toss,pp_zero _ a] using e
  have a : c*(1-p)-(1-q) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right k.le (sub_nonneg.mpr v),n]
  simpa [deficit,tail,flipPair,Fintype.sum_bool,toss,pp_zero _ a] using f

theorem spectrum (h : 0 < c) (k : c < 1) :
    ∃ (b z : ℝ) (L M R : Pair Bool), 0 < b ∧ 0 < z ∧ z = (1-c)*b ∧
      DiagnosticXY c z 0 L ∧ DiagnosticXY c b b M ∧ DiagnosticXY c 0 z R := by
  let b := c/(2+c)
  let s := (1-c)/(2+c)
  let z := (1-c)*b
  have g : 0 < 2+c := by linarith
  have t : 0 < b := div_pos h g
  have u : 0 < s := div_pos (by linarith) g
  have v : s < 1-c := (div_lt_iff₀ g).mpr (by nlinarith)
  have p : 0 < z := mul_pos (by linarith) t
  have e : c*(1-b) = 2*b := by
    have y : b*(2+c) = c := div_mul_cancel₀ _ g.ne'
    linarith
  have f : c*s = z := by unfold s z b; ring
  have o : b < 1/3 := (div_lt_iff₀ g).mpr (by linarith)
  obtain ⟨L,H⟩ := shape_binary (p := 1) (q := 1-s) (x := z) (y := 0)
    k (by linarith) (by linarith) (by linarith) le_rfl
    (by rw [pp_id _ (by linarith)];linarith) (pp_zero _ (by linarith))
  obtain ⟨M,I⟩ := shape_binary (p := 1-b) (q := b) (x := b) (y := b)
    k t (by linarith) (by linarith) (by linarith)
    (by rw [pp_id _ (by linarith)];linarith) (by rw [pp_id _ (by linarith)];linarith)
  obtain ⟨R,J⟩ := shape_binary (p := 1-2*b) (q := b) (x := 0) (y := z)
    k t (by linarith) (by linarith) (by linarith)
    (pp_zero _ (by linarith)) (by
      have a : c*(1-2*b)-b = z := by unfold z;linarith only [e]
      rw [a,pp_id _ p.le])
  exact ⟨b,z,L,M,R,t,p,rfl,H,I,J⟩

end Carry

#print axioms Carry.shape_binary
#print axioms Carry.spectrum

import Precision

namespace FinitePrecision
open Polynomial

noncomputable def clenshaw : List ℝ→ℝ→ℝ×ℝ
  | [],_ => (0,0)
  | c::cs,x => let p:=clenshaw cs x; (c+2*x*p.1-p.2,p.1)

noncomputable def shiftedSeries : ℤ→List ℝ→ℝ→ℝ
  | _,[],_ => 0
  | j,c::cs,x => c*(Chebyshev.T ℝ j).eval x+shiftedSeries (j+1) cs x

/-- Exact Clenshaw identity, with no floating arithmetic or interval restriction. -/
theorem clenshaw_identity (cs : List ℝ) (j : ℤ) (x : ℝ) :
    shiftedSeries j cs x=(Chebyshev.T ℝ j).eval x*(clenshaw cs x).1-
      (Chebyshev.T ℝ (j-1)).eval x*(clenshaw cs x).2 := by
  induction cs generalizing j with
  | nil => simp [shiftedSeries,clenshaw]
  | cons c cs ih =>
    simp only [shiftedSeries,clenshaw]
    rw [ih]
    have hr := congrArg (fun p : ℝ[X] => p.eval x) (Chebyshev.T_add_one ℝ j)
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] at hr
    rw [show j+1-1=j by omega]
    rw [hr]
    ring

theorem clenshaw_output (cs : List ℝ) (x : ℝ) :
    shiftedSeries 0 cs x=(clenshaw cs x).1-x*(clenshaw cs x).2 := by
  simpa using clenshaw_identity cs 0 x

theorem integer_cheb_interior (j : ℤ) {x : ℝ} (hx : |x|≤1) :
    |(Chebyshev.T ℝ j).eval x|≤1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have he := Chebyshev.T_real_cos (θ:=Real.arccos x) j
  rw [Real.cos_arccos hl hr] at he
  rw [he]
  exact Real.abs_cos_le_one _

/-- Actual series perturbation for matching coefficient lists, including endpoints. -/
theorem list_perturbation {a b : List ℝ} {eta x : ℝ}
    (h : List.Forall₂ (fun u v => |u-v|≤eta) a b) (hx : |x|≤1)
    (he : 0≤eta) (j : ℤ) :
    |shiftedSeries j a x-shiftedSeries j b x|≤a.length*eta := by
  induction h generalizing j with
  | nil => simp [shiftedSeries]
  | @cons u v a b huv hab ih =>
    have ht := ih (j+1)
    have hp : |(u-v)*(Chebyshev.T ℝ j).eval x|≤eta := by
      rw [abs_mul]
      simpa using mul_le_mul huv (integer_cheb_interior j hx) (abs_nonneg _) he
    simp only [shiftedSeries,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ = |(u-v)*(Chebyshev.T ℝ j).eval x+
          (shiftedSeries (j+1) a x-shiftedSeries (j+1) b x)| := by congr 1; ring
      _ ≤ |(u-v)*(Chebyshev.T ℝ j).eval x|+
          |shiftedSeries (j+1) a x-shiftedSeries (j+1) b x| := abs_add_le _ _
      _ ≤ _ := by nlinarith

/-- Roundoff represented as coefficient perturbations is stable at every central input. -/
theorem clenshaw_perturbation {a b : List ℝ} {eta x : ℝ}
    (h : List.Forall₂ (fun u v => |u-v|≤eta) a b)
    (hx : |x|≤1) (he : 0≤eta) :
    |((clenshaw a x).1-x*(clenshaw a x).2)-
      ((clenshaw b x).1-x*(clenshaw b x).2)|≤a.length*eta := by
  rw [← clenshaw_output,← clenshaw_output]
  exact list_perturbation h hx he 0

end FinitePrecision
#print axioms FinitePrecision.clenshaw_identity
#print axioms FinitePrecision.clenshaw_output
#print axioms FinitePrecision.integer_cheb_interior
#print axioms FinitePrecision.list_perturbation
#print axioms FinitePrecision.clenshaw_perturbation

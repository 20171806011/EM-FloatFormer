import Peak
/-! A stopping-time certificate. The list consists of the disjoint
    first-crossing events grouped by clock tick, state and open word. -/
namespace LateMask
set_option maxHeartbeats 3000000

structure Crossing (w M : Nat) where
  phase : Word w → Bool
  f : Fin M → Word w → Rat
  unit : ∀ m, Bounded (f m) 1
  mass : Fin M → Word w → Rat
  nn : ∀ m x, 0 ≤ mass m x

def rare {w M : Nat} (μ : Rat) (C : Crossing w M) :=
  ∀ m x, C.mass m x ≤ μ

def cellMass {w M : Nat} (C : Crossing w M) (m : Fin M) :=
  total (words w) (C.mass m)

def cellSigned {w M : Nat} (C : Crossing w M) (m : Fin M) :=
  total (words w) (fun x => C.mass m x * corr C.phase x (C.f m))

def paid {w M : Nat} (C : Crossing w M) := total (List.finRange M) (cellMass C)
def signed {w M : Nat} (C : Crossing w M) := total (List.finRange M) (cellSigned C)

theorem weight_cauchy (t v r μ : Rat) (hr : 0 ≤ r) (h : r ≤ μ) :
    2*t*(r*v) ≤ sq t*r + μ*sq v := by
  have hk := Rat.mul_nonneg hr (sq_nonneg (t-v))
  have hh := Rat.mul_le_mul_of_nonneg_right h (sq_nonneg v)
  unfold sq at *
  grind

theorem cell_charge {w M : Nat} (t μ : Rat) (hμ : 0 ≤ μ)
    (C : Crossing w M) (hr : rare μ C) (m : Fin M) :
    2*t*cellSigned C m ≤ sq t*cellMass C m + μ := by
  let v := fun x => corr C.phase x (C.f m)
  have h := total_mono (words w) _ _ (fun x =>
    weight_cauchy t (v x) (C.mass m x) μ (C.nn m x) (hr m x))
  rw [total_scale,total_lin] at h
  have hv : total (words w) (fun x => sq (v x)) ≤ 1 := by
    unfold v
    rw [parseval]
    exact E_upper _ _ (fun x => sq_unit _ (C.unit m x))
  have hu := Rat.mul_le_mul_of_nonneg_left hv hμ
  unfold cellSigned cellMass
  unfold v at h hu
  grind

theorem crossing_charge {w M : Nat} (t μ : Rat) (hμ : 0 ≤ μ)
    (C : Crossing w M) (hr : rare μ C) :
    2*t*signed C ≤ sq t*paid C + μ*M := by
  have h := total_mono (List.finRange M) (fun m => 2*t*cellSigned C m) (fun m => sq t*cellMass C m + μ*1)
    (fun m => by rw [Rat.mul_one]; exact cell_charge t μ hμ C hr m)
  rw [total_scale, total_lin, total_const, List.length_finRange, Rat.mul_one] at h
  exact h

theorem stopping_charge {w M : Nat} (t μ : Rat) (hμ : 0 ≤ μ)
    (cs : List (Crossing w M)) (hr : ∀ C ∈ cs, rare μ C) :
    2*t*total cs signed ≤ sq t*total cs paid + (μ*M)*cs.length := by
  induction cs with
  | nil => simp only [total,List.length_nil]; grind
  | cons C cs ih =>
    have h := crossing_charge t μ hμ C (hr C (by simp))
    have h' := ih (fun D hd => hr D (by simp [hd]))
    rw [total,total,List.length_cons,Rat.natCast_add]
    grind

theorem stopping_bound {w M : Nat} (G s μ : Rat) (hμ : 0 ≤ μ)
    (cs : List (Crossing w M)) (hr : ∀ C ∈ cs, rare μ C)
    (hm : total cs paid ≤ 1) (hG : G ≤ s + total cs signed) (hs : s ≤ G) :
    sq (G-s) ≤ (μ*M)*cs.length := by
  have hh := stopping_charge (G-s) μ hμ cs hr
  have ht := Rat.mul_le_mul_of_nonneg_left hm (sq_nonneg (G-s))
  have ha := Rat.mul_le_mul_of_nonneg_left (by grind : G-s ≤ total cs signed)
    (by grind : 0 ≤ 2*(G-s))
  unfold sq at *
  grind

end LateMask

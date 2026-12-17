import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SideInfo

theorem extract_color {B C : Type} (conflict : B → B → Prop)
    (uses : B → C → Prop) (total : ∀ b, ∃ c, uses b c)
    (sep : ∀ {b b' c}, uses b c → uses b' c → ¬ conflict b b') :
    ∃ color : B → C, ∀ {b b'}, conflict b b' → color b ≠ color b' := by
  classical
  refine ⟨fun b => Classical.choose (total b), ?_⟩
  intro b b' hConflict hSame
  have u : uses b (Classical.choose (total b)) := Classical.choose_spec (total b)
  have v : uses b' (Classical.choose (total b')) := Classical.choose_spec (total b')
  change Classical.choose (total b) = Classical.choose (total b') at hSame
  rw [← hSame] at v
  exact (sep u v) hConflict

theorem covered_color_no_collision {B C : Type} (conflict : B → B → Prop)
    (color : B → C) (h : ∀ {b b'}, conflict b b' → color b ≠ color b') :
    ∀ {b b' c}, color b = c → color b' = c → ¬ conflict b b' := by
  intro b b' c hx hy hc
  exact (h hc) (hx.trans hy.symm)

def bitPair : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def parityObs (j : Nat) (p : Bool × Bool) : Bool :=
  if j=0 then p.1 else if j=1 then p.2 else xor p.1 p.2
def nextTarget (j : Nat) (p : Bool × Bool) : Bool :=
  parityObs ((j+1)%3) p

theorem all_parity_queries_separate :
    bitPair.all (fun b => bitPair.all (fun b' =>
      b == b' || (List.range 3).any (fun j =>
        parityObs j b == parityObs j b' && nextTarget j b != nextTarget j b'))) = true := by
  decide

theorem omitted_query_is_a_one_bit_color :
    (List.range 3).all (fun missed => (List.range 3).all (fun j =>
      bitPair.all (fun b => bitPair.all (fun b' =>
        (missed == j || (parityObs missed b != parityObs missed b') ||
          parityObs j b != parityObs j b' || nextTarget j b == nextTarget j b'))))) = true := by
  decide

theorem finite_slope_covers {K : Type} [Field K] (x x' y y' : K) (hx : x ≠ x') :
    ∃ a : K, y+a*x = y'+a*x' := by
  refine ⟨(y'-y)/(x-x'), ?_⟩
  have h : x-x' ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  ring

theorem two_slopes_injective {K : Type} [Field K] (a b x x' y y' : K) (hab : a ≠ b)
    (h1 : y+a*x = y'+a*x') (h2 : y+b*x = y'+b*x') : x=x' ∧ y=y' := by
  have h : (a-b)*(x-x')=0 := by
    calc
      _ = (y+a*x-(y'+a*x'))-(y+b*x-(y'+b*x')) := by ring
      _ = 0 := by rw [h1,h2]; ring
  have t : x=x' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab))
  refine ⟨t,?_⟩
  rw [t] at h1
  exact add_right_cancel h1

theorem two_atom_gap (u v a b d : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hd : 0 ≤ d) (hab : d ≤ a+b) :
    2*u*v*d^2/(u+v) ≤ 2*(u*a^2+v*b^2) := by
  have ht : 0 < u+v := add_pos hu hv
  apply (div_le_iff₀ ht).2
  have hsq : d^2 ≤ (a+b)^2 := by nlinarith
  have hs := mul_le_mul_of_nonneg_left hsq
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu.le) hv.le)
  nlinarith only [hs, sq_nonneg (u*a-v*b)]

end SideInfo
#print axioms SideInfo.extract_color
#print axioms SideInfo.covered_color_no_collision
#print axioms SideInfo.all_parity_queries_separate
#print axioms SideInfo.omitted_query_is_a_one_bit_color
#print axioms SideInfo.finite_slope_covers
#print axioms SideInfo.two_slopes_injective
#print axioms SideInfo.two_atom_gap

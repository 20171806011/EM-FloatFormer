import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace LateEnergyTypes

/-- Numbers of up and down crossings of a level have the net occupancy change. -/
theorem reserve_crossings (up down : ℕ) (isNetDown : Bool)
    (bal : down=up+(if isNetDown then 1 else 0)) :
    up+down = 2*up+(if isNetDown then 1 else 0) := by omega

/-- Every actual prefix tail histogram provides at least as many edges at or
above any level t as the down-h/up-h valley. -/
theorem valley_tails (k h q t actualTail : ℕ) (hq : q≤k)
    (low : t≤q → 2*h≤actualTail) (high : q<t → 2*(k-t)≤actualTail) :
    2*(k-max t (k-h)) ≤ actualTail := by
  rcases le_or_gt t q with qt|qt
  · have r : k-max t (k-h) ≤ h := by omega
    omega
  · have r := high qt
    have a : k-max t (k-h) ≤ k-t := by omega
    omega

theorem move_count_pair (k h add rem : ℕ)
    (source_or_target : h+1≤add) (clr : k+h≤rem) :
    k+2*h+1≤add+rem := by omega

theorem move_count_vector (k h add rem : ℕ)
    (src_or_target : k+h≤add) (clr : k+h≤rem) : 2*k+2*h≤add+rem := by omega

theorem occupancy_cap (k h : ℕ) (_hk : 0<k) (hh : h≤k) :
    k-h+h+1≤k+1 := by omega

theorem distance_separates_messages {X Q A : Type} {α : Type}
    (encode : X→A) (read : A→Q→α) (truth : X→Q→α)
    (exactRead : ∀ x q, read (encode x) q=truth x q)
    (distinguish : ∀ x y, x ≠ y → ∃ q, truth x q ≠ truth y q) :
    Function.Injective encode := by
  intro x y eq
  by_contra ne
  obtain ⟨q,h⟩ := distinguish x y ne
  exact h ((exactRead x q).symm.trans (eq ▸ exactRead y q))

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem approx_disjoint (x y d p : R) (hp : 0<p)
    (ub : d≤p*x) (lb : y/p≤d) : y≤p^2*x := by
  have t : y ≤ d*p := (div_le_iff₀ hp).mp lb
  calc
    y ≤ d*p := t
    _ ≤ (p*x)*p := mul_le_mul_of_nonneg_right ub (le_of_lt hp)
    _ = p^2*x := by ring

theorem root_ratio (X Y x y : R)
    (hX : x^2=X) (hY : y^2=Y) (p : 0<x) (ny : 0≤y)
    (s : (3/4)*X≤Y) : (5/6)*x ≤ y := by
  by_contra! cc
  have hh : 0 < (5/6)*x+y := by linarith
  have diff : 0 < (5/6)*x-y := by linarith
  have sq := mul_pos hh diff
  have zz := sq_nonneg x
  rw [← hX,← hY] at s
  nlinarith

theorem fixed_relative (k l x y E X : R)
    (eq : k=4*l) (hk : 4≤k) (hx : 0≤x) (hy : (5/6)*x≤y)
    (b : E≤2*(k+1)*x) (extra : 4*l*y≤X) :
    (4/3)*E ≤ E+X := by
  have nn : 0≤k := by linarith
  have t := mul_le_mul_of_nonneg_left hy nn
  have s := mul_nonneg (sub_nonneg.mpr hk) hx
  nlinarith

theorem precision_23_20 : ((23/20:R)^2) < 4/3 := by norm_num

theorem short_clock_separation (k : R) (hk : 1≤k) :
    (8/3)*((k+1)^2+(k+1)) ≤ 4*(k+1)^2 := by
  have a := mul_nonneg (sub_nonneg.mpr hk) (show 0≤k+1 by linarith)
  nlinarith

theorem old_retention_nonincreasing (T L oldB smallB : R)
    (hL : 0<L) (hs : smallB*T≤oldB) :
    (L/(L+2))*oldB + smallB*(2*T/(L+2)) ≤ oldB := by
  have h : 0<L+2 := by linarith
  have hh : ((L/(L+2))*oldB + smallB*(2*T/(L+2)))*(L+2) =
      L*oldB+2*smallB*T := by field_simp
  have hh' : L*oldB+2*smallB*T ≤ oldB*(L+2) := by nlinarith
  exact (le_of_mul_le_mul_right (hh.trans_le hh') h)

theorem new_kinetic (L T a A : R) (hL : 0<L) (hT : 0<T)
    (old : a*L^2/T≤A) :
    ((L+2)/L)*A + 2*a*(L+2)/T ≤ ((L+2)/L)^2*A := by
  have u : 0<L+2 := by linarith
  have s : 0≤2*(L+2)/L^2 := div_nonneg (mul_nonneg (by norm_num) (le_of_lt u)) (sq_nonneg L)
  have hd : (2*(L+2)/L^2)*(a*L^2/T)=2*a*(L+2)/T := by field_simp
  have rhs : (2*(L+2)/L^2)*A = ((L+2)/L)^2*A-((L+2)/L)*A := by field_simp; ring
  have t := mul_le_mul_of_nonneg_left old s
  rw [hd,rhs] at t
  linarith

theorem vector_tight_margin (base E0 Eh : R)
    (_hb : 0≤base) (h0 : E0≤(9/8)*base) (hh : (25/16)*base≤Eh) :
    (25/18)*E0≤Eh := by linarith

omit [Field R] [IsStrictOrderedRing R] in
theorem common_value_at_max_floor {S : Type} (lo hi : S→R) (j : S)
    (highest_floor : ∀ s, lo s≤lo j) (pair : ∀ s t, lo s≤hi t) :
    ∀ s, lo s≤lo j ∧ lo j≤hi s := by
  intro s
  exact ⟨highest_floor s,pair j s⟩

#print axioms common_value_at_max_floor
#print axioms vector_tight_margin
#print axioms reserve_crossings
#print axioms valley_tails
#print axioms move_count_pair
#print axioms move_count_vector
#print axioms occupancy_cap
#print axioms distance_separates_messages
#print axioms approx_disjoint
#print axioms root_ratio
#print axioms fixed_relative
#print axioms precision_23_20
#print axioms short_clock_separation
#print axioms old_retention_nonincreasing
#print axioms new_kinetic
end LateEnergyTypes

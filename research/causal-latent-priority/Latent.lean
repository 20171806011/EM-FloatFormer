import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Latent
open Finset
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

inductive Mark where
  | neither | lead | other | both
  deriving DecidableEq
open Mark

-- A cell has fixed raw receipts and fixed T.  Conditional on these, two
-- independent 3-bit actions make an 8 by 8 table (or a subtable).
def Valid (k : Mark) (n : ℕ) : Prop :=
  match k with
  | both => n ≤ 1
  | lead | other => n ≤ 8
  | neither => True

-- One representative per action pair.  Requiring the projected coordinate
-- forces the other projection to be injective on this finite name fibre.
abbrev Pair := Fin 8 × Fin 8
def cert (S : Finset Pair) (f : Pair → Fin 8) :=
  ∀ x ∈ S, ∀ y ∈ S, f x = f y
theorem pair_bounds (S : Finset Pair) (m : Mark)
    (left : m=both ∨ m=lead → cert S Prod.fst)
    (right : m=both ∨ m=other → cert S Prod.snd) :
    Valid m S.card := by
  cases m with
  | both =>
    exact card_le_one.mpr fun x hx y hy =>
      Prod.ext (left (.inl rfl) x hx y hy) (right (.inl rfl) x hx y hy)
  | lead =>
    have h : S.card ≤ (univ : Finset (Fin 8)).card := by
      apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
      exact fun x hx y hy e => Prod.ext (left (.inr rfl) x hx y hy) e
    simpa [Valid] using h
  | other =>
    have h : S.card ≤ (univ : Finset (Fin 8)).card := by
      apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      exact fun x hx y hy e => Prod.ext e (right (.inr rfl) x hx y hy)
    simpa [Valid] using h
  | neither => trivial

def bonus : Mark → ℤ
  | both => 1
  | neither => -1
  | _ => 0

def reward (H L : R) : Mark → R
  | both => H+L
  | lead => H
  | other => L
  | neither => 0

def missed : Mark → R
  | both | lead => 0
  | _ => 1

-- Same-history success, augmented to penalize losses on the more likely side.
omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem accounting (η : R) (m : Mark) :
    reward (1-η) η m + (1-2*η)*missed m = 1-η+η*(bonus m : R) := by
  cases m <;> simp [reward,missed,bonus] <;> ring

theorem one_cell {m : Mark} {n : ℕ} (ok : Valid m n) :
    7*(n:ℤ)*bonus m ≤ 8-(n:ℤ) := by
  cases m <;> simp [Valid,bonus] at * <;> omega

theorem one_table {I : Type} (S : Finset I) (m : I → Mark) (n : I → ℕ)
    (ok : ∀ i ∈ S, Valid (m i) (n i))
    (cells : ∑ i ∈ S, (n i : ℤ) = 512) :
    7 * (∑ i ∈ S, (n i : ℤ)*bonus (m i)) ≤ 8*((S.card:ℤ)-64) := by
  have h := sum_le_sum (fun i hi => one_cell (ok i hi))
  simp only [mul_assoc,← mul_sum,sum_sub_distrib,cells,sum_const,nsmul_eq_mul] at h
  linarith

-- Collapsed tables have 64 cells and K names; u is their signed score.
theorem one_plane {u K : ℤ} (a : u ≤ K) (b : u ≤ 64) :
    7*(8*(u-64)) ≤ 8*(K-64) := by omega

theorem one_bank {I : Type} (S : Finset I) (G K : I → ℤ) (E : ℤ)
    (facets : ∀ i ∈ S, 7*G i ≤ 8*(K i-64))
    (cap : (∑ i ∈ S, (K i-64)) ≤ E) :
    (∑ i ∈ S, G i) ≤ (8*E)/7 := by
  have h := sum_le_sum facets
  rw [← mul_sum,← mul_sum] at h
  omega

theorem integer_frontier (E : ℕ) :
    8*E/7 = 8*(E/7)+E%7 ∧ E = 7*(E/7)+E%7 := by omega

theorem exact_sizes :
    (8*(2^25-64*2^19)/7:ℕ) = 0 ∧
    (8*(2^26-64*2^19)/7:ℕ) = 38347922 ∧
    (8*(2^27-64*2^19)/7:ℕ) = 115043766 ∧
    (2^27:ℕ) < 484*2^19 ∧ (484*2^19:ℕ) ≤ 2^28 ∧
    (2^24:ℕ) < 60*2^19 := by decide

-- The two-rate affine majorant works for all labels, not just one- or
-- eight-item bins used in the attaining construction.
theorem fee_cell {H L b : R} (le : L ≤ b) (lo : 0 ≤ b) (hi : b ≤ H)
    {m : Mark} {n : ℕ} (ok : Valid m n) :
    7*((n:R)*reward H L m) ≤ 7*(n:R)*H + (8-(n:R))*b := by
  have z : (0:R) ≤ n := Nat.cast_nonneg n
  have zz := mul_le_mul_of_nonneg_left hi z
  have hh := mul_nonneg z lo
  have l := le_trans le hi
  cases m with
  | both =>
    have t : (n:R) ≤ 1 := by exact_mod_cast (show n ≤ 1 from ok)
    have u := mul_le_mul_of_nonneg_left le z
    have w := mul_le_mul_of_nonneg_right t lo
    simp only [reward]
    linarith
  | lead =>
    have t : (n:R) ≤ 8 := by exact_mod_cast (show n ≤ 8 from ok)
    have w := mul_le_mul_of_nonneg_right t lo
    simp only [reward]
    linarith
  | other =>
    have t : (n:R) ≤ 8 := by exact_mod_cast (show n ≤ 8 from ok)
    have w := mul_le_mul_of_nonneg_right t lo
    have u := mul_le_mul_of_nonneg_left l z
    simp only [reward]
    linarith
  | neither =>
    simp only [reward]
    linarith

theorem fee_table {I : Type} (S : Finset I) (m : I → Mark) (n : I → ℕ)
    {H L b : R} (le : L ≤ b) (lo : 0 ≤ b) (hi : b ≤ H)
    (ok : ∀ i ∈ S, Valid (m i) (n i)) :
    7 * (∑ i ∈ S, (n i:R)*reward H L (m i)) ≤
     7*(∑ i ∈ S, (n i:R))*H + (8*(S.card:R)-(∑ i ∈ S, (n i:R)))*b := by
  have h := sum_le_sum (fun i hi' => fee_cell le lo hi (ok i hi'))
  simp only [← mul_sum,sum_add_distrib,←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  linarith

theorem ordinary {H g w K : R} (a : 7*(512*w) ≤ 7*512*H+(8*K-512)*g) :
    w ≤ H + (K-64)*g/448 := by linarith

theorem discounted {H g w K : R} (a : 7*(64*w) ≤ 7*64*H+(8*K-64)*(g/8)) :
    w ≤ H + (K-8)*g/448 := by linarith

theorem full_plane {H L g w K : R} (lo : 0 ≤ g) (s : g ≤ 8*L)
    (p : w ≤ H+L) (a : 7*(64*w) ≤ 7*64*H+(8*K-64)*L) :
    w ≤ H+L+(K-64)*g/448 := by
  rcases le_total K 64 with h|h
  · have t := mul_le_mul_of_nonneg_left s (sub_nonneg.mpr h)
    linarith
  · have t := mul_nonneg (sub_nonneg.mpr h) lo
    linarith

theorem strong_plane {H L g w K : R} (lo : 0 ≤ g) (s : g ≤ H)
    (p : w ≤ H+L) (a : 64*w ≤ 64*L+K*H) :
    w ≤ H+L+(K-64)*g/448 := by
  rcases le_total K 64 with h|h
  · have t := mul_le_mul_of_nonneg_left s (sub_nonneg.mpr h)
    have t' := mul_nonneg (sub_nonneg.mpr h) lo
    linarith
  · have t := mul_nonneg (sub_nonneg.mpr h) lo
    linarith

theorem swap_bank {I : Type} (S : Finset I) (W B K K0 : I → R) {g : R}
    (lo : 0 ≤ g) (cap : ∑ i ∈ S, (K i - K0 i) ≤ 0)
    (facets : ∀ i ∈ S, W i ≤ B i + (K i-K0 i)*g/448) :
    (∑ i ∈ S, W i) ≤ (∑ i ∈ S, B i) := by
  have h := sum_le_sum facets
  have t := mul_nonpos_of_nonpos_of_nonneg cap lo
  rw [sum_add_distrib,←sum_div,←sum_mul] at h
  linarith

theorem rebate (η : R) :
    (((η^2*(1-η))/448)*56-η^3)/32 = η^2*(1-9*η)/256 := by ring
theorem switch_point {η : R} (h : 0 < η) :
    8*η^3 < η^2*(1-η) ↔ 9*η < 1 := by
  constructor
  · intro a; apply (mul_lt_mul_iff_right₀ (mul_pos h h)).mp; linarith
  · intro a; have t := mul_lt_mul_of_pos_left a (mul_pos h h); linarith

theorem open_interval {η : R} (hi : 3*η < 1) :
    η/4 < 1/12 ∧ 1/12 < 1/4-η/2 := by constructor <;> linarith

theorem discounted_counts :
    ((2^19/32)*56 : ℕ) = 2048*448 ∧ (256*8:ℕ) = 2048 ∧
    ((2^21+256*448)*4:ℕ) < 2^24 := by decide

-- A posterior can be reported to tolerance without knowing whether
-- the selector coefficient attenuated it.  The sign remains forced.
theorem posterior_lobe {ρ η e : R} (lo : 0 ≤ ρ) (hi : ρ ≤ η)
    (wide : η/4 ≤ e) (sep : e < 1/4-η/2) :
    -e ≤ (1/4+η/4) - (1/4+ρ/2) ∧ (1/4+η/4) - (1/4+ρ/2) ≤ e ∧
    1/4+ρ/2+e < 1/2 ∧ 1/2 < 3/4-ρ/2-e := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem bsc_mass {η : R} (l : 0 < η) (u : 3*η < 1) :
    0 < η^3 ∧ η^3 ≤ η^2*(1-η) ∧ η^2*(1-η) ≤ η*(1-η)^2 ∧
    η^2*(1-η) ≤ (1-η)^3 := by
  have a : 0 < 1-η := by linarith
  have d : 0 < 1-2*η := by linarith
  have b := mul_pos (mul_pos l l) d
  have c := mul_pos (mul_pos l a) d
  have f := mul_pos a d
  exact ⟨pow_pos l _,by linarith,by linarith,by linarith⟩

theorem front_monotone {x y : R} (lo : x < y) (hi : 3*y < 1) :
    15/16*x*(3-2*x) < 15/16*y*(3-2*y) := by
  have p : 0 < 3-2*(y+x) := by linarith
  have b := mul_pos (sub_pos.mpr lo) p
  linarith

theorem example_order :
    (39*671088640:ℕ) < 68307237*400 ∧
    (68307237*512:ℕ) < 75*536870912 := by decide

-- The same 99%-priority coordinate is set by the original latent bit, not
-- by the receipt. A bad guessed branch costs (at least) its full probability.
theorem latent_charge {η : R} (lo : 0 ≤ η) (h : η < 1-η) (m : Mark) :
    1 - reward (1-η) η m ≤ η ↔ m=both ∨ m=lead := by
  cases m <;> simp [reward] <;> linarith

-- Collision preservation of the offset/backup controller.  Prefix and
-- schedule are common in the two compared states.  The actual binary
-- instance uses finite elementary abelian groups.
section Transition
open scoped Classical
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
def same (H : AddSubgroup X) (q alt : X) (u v : X →+ Y) :=
  (∀ x ∈ H, u x = v x) ∧ u q = v q ∧ (q ∈ H → u alt = v alt)

theorem spare {H : AddSubgroup X} {q alt : X} {u v : X →+ Y}
    (base : ∀ x ∈ H, u x = v x)
    (extra : u (if q ∈ H then alt else q) =
             v (if q ∈ H then alt else q)) :
    same H q alt u v := by
  by_cases hx : q ∈ H
  · exact ⟨base,base _ hx,fun _ => by simpa [hx] using extra⟩
  · exact ⟨base,by simpa [hx] using extra,fun t => False.elim (hx t)⟩

theorem handoff {A B : AddSubgroup X} {x q alt : X} {u v : X →+ Y}
    (restrict : B ≤ A) (xold : x ∈ A) (eq : same A q alt u v) :
    same B (q+x) alt u v := by
  refine ⟨fun y hy => eq.1 y (restrict hy),?_,?_⟩
  · rw [map_add,map_add,eq.1 x xold,eq.2.1]
  intro H
  exact eq.2.2 (by simpa using A.sub_mem (restrict H) xold)

theorem backup {A : AddSubgroup X} {q alt : X} {u v : X →+ Y}
    (eq : same A q alt u v) (plane : q ∈ A ∨ q-alt ∈ A) :
    u alt = v alt := by
  rcases plane with m|m
  · exact eq.2.2 m
  have e := eq.1 _ m
  rw [map_sub,map_sub,eq.2.1] at e
  exact sub_right_inj.mp e
end Transition

-- Geometry at the 11th and 12th anchor.
def cols := [24,5,10,11,13,9,14,15,6,7,17,33,49,16,32,48]
def flat : List ℕ := [0,15,48,63]
def ext (x : ℕ) := flat ++ flat.map (fun y => y ^^^ x)
set_option maxHeartbeats 750000 in
theorem no_five :
    cols.all (fun x => decide ((cols.filter (fun y => decide (y ∈ ext x))).length ≤ 4))
      = true := by decide

theorem one_fibre {k bad : ℕ} (hk : 1 ≤ k) (sep : bad + k ≥ 9 ∨ 8 ≤ k ∧ bad = 0) :
    8*(8:ℤ) - 8*k ≤ 7*(bad:ℤ) := by omega

theorem prefix_mass {p : R} 
    (q : 59899904 - (33554432:R) ≤ 7*32768*4096*p/8) :
    201/896 ≤ p := by linarith

theorem mixed_count :
    ((14942208+104857600)/2:ℕ) = 59899904 ∧ (2^25:ℕ) < 52428800 := by decide

-- i=1..16, counting selector inside the total address.
def HA (i : ℕ) := if i<5 then 6 else if i<7 then 5 else if i<11 then 4
  else if i<13 then 3 else if i<15 then 2 else 1
def HB (i : ℕ) := if i<5 then 6 else if i<8 then 5 else if i<10 then 4
  else if i<13 then 3 else if i<15 then 2 else 1
def HC (i : ℕ) := if i<5 then 6 else if i<8 then 5 else if i<12 then 4
  else if i<14 then 3 else 2
def cost (i h : ℕ) := if h=6 then i+18 else i+3*h+3

theorem schedules : (List.range 17).all (fun i => decide (
     cost i (HA i) ≤ 25 ∧ cost i (HB i) ≤ 25 ∧ cost i (HC i) ≤ 26 ∧
     (8≤i → cost i (HB i) ≤ 24))) = true := by decide

end Latent
end

#print axioms Latent.pair_bounds
#print axioms Latent.accounting
#print axioms Latent.one_cell
#print axioms Latent.one_table
#print axioms Latent.one_plane
#print axioms Latent.one_bank
#print axioms Latent.integer_frontier
#print axioms Latent.exact_sizes
#print axioms Latent.fee_cell
#print axioms Latent.fee_table
#print axioms Latent.ordinary
#print axioms Latent.discounted
#print axioms Latent.full_plane
#print axioms Latent.strong_plane
#print axioms Latent.swap_bank
#print axioms Latent.rebate
#print axioms Latent.switch_point
#print axioms Latent.open_interval
#print axioms Latent.discounted_counts
#print axioms Latent.posterior_lobe
#print axioms Latent.bsc_mass
#print axioms Latent.front_monotone
#print axioms Latent.example_order
#print axioms Latent.latent_charge
#print axioms Latent.spare
#print axioms Latent.handoff
#print axioms Latent.backup
#print axioms Latent.no_five
#print axioms Latent.one_fibre
#print axioms Latent.prefix_mass
#print axioms Latent.mixed_count
#print axioms Latent.schedules

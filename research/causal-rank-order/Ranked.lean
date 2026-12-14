import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity


noncomputable section
namespace Ranked
open Finset

-- One cut. Names are paid; dimensions are the entire jointly ordered
-- profile, including charges. I = old names, N = replacement names,
-- J = anchor tests, U = public seeds and D = scalar test coordinates.
section Bank
variable {I N J U D : Type}

theorem deterministic_lift (old : I → D → ℚ) (new : N → D → ℚ)
    (rep : J → I) (put : J → N) (near : I → J)
    (a b : ℚ)
    (ok : ∀ j d, new (put j) d ≤ old (rep j) d + a)
    (hit : ∀ i d, old (rep (near i)) d ≤ old i d + b) :
    ∃ reroute : I → N, ∀ i d, new (reroute i) d ≤ old i d + (a+b) := by
  refine ⟨put ∘ near,fun i d => ?_⟩
  simp only [Function.comp_apply]
  linarith [ok (near i) d,hit i d]

-- Finite public choices. A lottery over complete banks is common to
-- every entrance. Local remapping coins independent of that lottery
-- can equivalently be pre-drawn for each old name.
theorem mean_le [Fintype I] (w x y : I → ℚ) (b : ℚ)
    (nw : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1) (h : ∀ i, x i ≤ y i + b) :
    (∑ i, w i * x i) ≤ (∑ i, w i * y i) + b := by
  have s := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (nw i)
  simpa only [mul_add,sum_add_distrib,←sum_mul,unit,one_mul] using s

theorem public_lift [Fintype J] [Fintype U] (old : I → D → ℚ) (new : U → N → D → ℚ)
    (rep : J → I) (put : U → J → N) (near : I → J → ℚ)
    (weight : U → ℚ) (a b : ℚ)
    (pn : ∀ i j, 0 ≤ near i j) (pm : ∀ i, ∑ j, near i j = 1)
    (ok : ∀ j d, (∑ u, weight u * new u (put u j) d) ≤ old (rep j) d + a)
    (hit : ∀ i d, (∑ j, near i j * old (rep j) d) ≤ old i d + b) :
    ∀ i d, (∑ u, weight u * ∑ j, near i j * new u (put u j) d) ≤ old i d + (a+b) := by
  intro i d
  have q := mean_le (near i) (fun j => ∑ u, weight u * new u (put u j) d)
     (fun j => old (rep j) d) a (pn i) (pm i) (fun j => ok j d)
  have eq : (∑ u, weight u * ∑ j, near i j * new u (put u j) d) =
      ∑ j, near i j * (∑ u, weight u * new u (put u j) d) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => by ring
  rw [eq]
  linarith [hit i d]

theorem proxy_lift [Fintype I] (w x v : I → ℚ) (y u η b : ℚ)
    (nw : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (vx : ∀ i, x i ≤ v i + η) (uy : u ≤ y + η)
    (hit : (∑ i, w i * v i) ≤ u + b) :
    (∑ i, w i * x i) ≤ y + (b + 2*η) := by
  linarith [mean_le w x v η nw unit vx]

-- Average over extra, randomly selected rows outside the common core.
theorem padding [Fintype U] (selected : U → Bool) (price : U → ℚ) (v a b : ℚ)
    (cost : ∀ u, price u ≤ v + a + if selected u then 0 else b) :
    (∑ u, price u) ≤ (Fintype.card U : ℚ)*(v+a) +
      (∑ u, if selected u then (0:ℚ) else 1)*b := by
  have q := sum_le_sum (s:=univ) (fun u _ => cost u)
  have sq : (∑ u, if selected u then (0:ℚ) else b) =
      (∑ u, if selected u then (0:ℚ) else 1)*b := by
    rw [sum_mul]
    exact sum_congr rfl fun u _ => by cases selected u <;> simp
  rw [sum_add_distrib,sq] at q
  simpa using q

-- Exact price recovery via one common, cheaper installation and
-- a public coin of probability e/(margin+e). No entry-specific charge.
theorem restore (e m c q f r t h : ℚ)
    (ne : 0 ≤ e) (pm : 0 < m) (expensive : q ≤ c+e) (reserve : f ≤ c-m)
    (loss : t ≤ r+e) (fb : h ≤ 1) (nn : 0 ≤ r) :
    m*q+e*f ≤ (m+e)*c ∧ m*t+e*h ≤ (m+e)*(r+e)+e := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left expensive pm.le,mul_le_mul_of_nonneg_left reserve ne]
  nlinarith [mul_le_mul_of_nonneg_left loss pm.le,mul_le_mul_of_nonneg_left fb ne]

theorem propagate [Fintype I] (p x y : I → ℚ) (a b : ℚ)
    (np : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (approx : ∀ i, x i ≤ y i + a) :
    b + (∑ i, p i * x i) ≤ b + (∑ i, p i * y i) + a := by
  linarith [mean_le p x y a np mass approx]
end Bank

-- Scalar checks used in the projection and interpolation estimates.
-- The finite-dimensional geometry and its implementation are written.
theorem sphere_projection (R t u d ρ : ℚ)
    (pos : 0 < R) (far : R ≤ t)
    (nearest : 2*t*u + d*d ≤ 2*ρ*d) :
    2*R*u ≤ ρ*ρ := by
  by_cases z : 0 ≤ u
  · nlinarith [sq_nonneg (ρ-d),mul_le_mul_of_nonneg_right far z]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_not_ge z)]

theorem chart_error (d x : ℚ) (nn : 0 ≤ x) (k : ℚ) (p : 0 < k)
    (m : 0 < d) (sq : k^2 * x^2 ≤ d^2) : k*x ≤ d := by
  have j := mul_nonneg p.le nn
  have l : (k*x)^2 ≤ d^2 := by nlinarith
  nlinarith

theorem plane_chord (p q a b : ℚ) (h : a ≤ b) :
    4*p*q*(b-a) ≤ (p+q)^2*(b-a) := by
  nlinarith [mul_nonneg (sq_nonneg (p-q)) (sub_nonneg.mpr h)]

theorem lift_error (slope length turn : ℚ) (nt : 0 ≤ turn)
    (m : ℚ) (l : m*length ≤ 2) (t : m*turn ≤ 1) (pm : 0 ≤ m)
    (core : 4*slope ≤ length*turn) : 2*m*m*slope ≤ 1 := by
  have q := mul_le_mul l t (mul_nonneg pm nt) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left core (sq_nonneg m)]

-- Physical rewrite tables and chargeable slots. Nothing here gives the
-- second writer another entrance tag after the pilot has been forgotten.
section Slots
variable {I J O E Z : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype E]

-- A demand j,receipt o specifies a desired program ID. A shared table
-- exists whenever the number of requested IDs fits and entrances fit.
omit [Fintype E] in
theorem realize [Nonempty J] [Nonempty O] [DecidableEq E]
    (job : J → O → E) (entry : Fintype.card J ≤ Fintype.card I)
    (cap : (univ.image (fun v : J × O => job v.1 v.2)).card ≤ Fintype.card I) :
    ∃ (w : J → I) (read : I → J) (put : I → O → I) (run : I → E),
      (∀ j, read (w j) = j) ∧ ∀ j o, run (put (w j) o) = job j o := by
  classical
  let pool := univ.image (fun v : J × O => job v.1 v.2)
  let cell (j : J) (o : O) : pool :=
    ⟨job j o,mem_image.mpr ⟨(j,o),mem_univ _,rfl⟩⟩
  have : Nonempty (↥pool) := by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    obtain ⟨o⟩ := (inferInstance : Nonempty O)
    exact ⟨cell j o⟩
  have bound : Fintype.card (↥pool) ≤ Fintype.card I := by
    rw [Fintype.card_coe]
    exact cap
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le entry
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  have hw := Function.leftInverse_invFun w.injective
  have he := Function.leftInverse_invFun e.injective
  refine ⟨w,Function.invFun w,fun i o => e (cell (Function.invFun w i) o),
    fun i => (Function.invFun e i).val,hw,?_⟩
  intro j o
  change (Function.invFun e (e (cell (Function.invFun w (w j)) o))).val = _
  rw [hw j,he (cell j o)]

-- All private tags of the requested addresses plus all shared tags and
-- one fallback. The cardinality inequality is independent of the gate.
omit [Fintype E] in
theorem low_card {P C : Type} [Fintype P] [Fintype C] [DecidableEq E]
    (job : J → O → E) (special : J → P → E) (pool : C → E) (idle : E)
    (type : ∀ j o, job j o = idle ∨ (∃ b, job j o = special j b) ∨
        ∃ c, job j o = pool c) :
    (univ.image (fun v : J × O => job v.1 v.2)).card ≤
      Fintype.card J * Fintype.card P + Fintype.card C + 1 := by
  let priv := univ.image (fun v : J × P => special v.1 v.2)
  let common := univ.image pool
  have covers :
      univ.image (fun v : J × O => job v.1 v.2) ⊆ insert idle (priv ∪ common) := by
    intro x hx
    obtain ⟨⟨j,o⟩,_,rfl⟩ := mem_image.mp hx
    rw [mem_insert,mem_union]
    rcases type j o with h|⟨b,h⟩|⟨c,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (mem_image.mpr ⟨(j,b),mem_univ _,h.symm⟩))
    exact Or.inr (Or.inr (mem_image.mpr ⟨c,mem_univ _,h.symm⟩))
  have hp : priv.card ≤ Fintype.card J * Fintype.card P := by
    rw [←Fintype.card_prod,←card_univ]
    exact card_image_le
  have hc : common.card ≤ Fintype.card C := by
    rw [←card_univ]
    exact card_image_le
  have l := card_le_card covers
  have b := card_insert_le idle (priv ∪ common)
  have t := card_union_le priv common
  omega

-- Each slot can cover at most one required Boolean map. If at least one
-- slot is STOP, every uncovered distinct ID costs at least one missed call.
omit [Fintype J] [Fintype O] in
theorem shortage [DecidableEq E]
    (want : J × O → E) (all : Function.Surjective want)
    (slot : I → Option E) (sleep : ∃ i, slot i = none)
    (miss : Finset (J × O)) (fill : ∀ p, (∃ i, slot i = some (want p)) ∨ p ∈ miss) :
    Fintype.card E + 1 ≤ Fintype.card I + miss.card := by
  let live := univ.image slot
  let lost := miss.image (fun p => some (want p))
  have covers : (univ : Finset (Option E)) ⊆ live ∪ lost := by
    intro x _
    rw [mem_union]
    cases x with
    | none =>
      obtain ⟨i,h⟩ := sleep
      exact Or.inl (mem_image.mpr ⟨i,mem_univ _,h⟩)
    | some e =>
      obtain ⟨p,rfl⟩ := all e
      rcases fill p with ⟨i,h⟩|bad
      · exact Or.inl (mem_image.mpr ⟨i,mem_univ _,h⟩)
      exact Or.inr (mem_image.mpr ⟨p,bad,rfl⟩)
  have j := card_le_card covers
  rw [card_univ,Fintype.card_option] at j
  have h : live.card ≤ Fintype.card I := by
    rw [←card_univ]
    exact card_image_le
  have g : lost.card ≤ miss.card := card_image_le
  have t := card_union_le live lost
  omega

def diff (a b : Bool) : ℕ := if a = b then 0 else 1
def dist [Fintype Z] (x y : Z → Bool) : ℕ := ∑ z, diff (x z) (y z)

theorem unique_tag [Fintype Z] (x y f : Z → Bool)
    (sep : Fintype.card Z ≤ 2 * dist x y)
    (a : 4 * dist x f < Fintype.card Z)
    (b : 4 * dist y f < Fintype.card Z) : False := by
  have t : dist x y ≤ dist x f + dist y f := by
    unfold dist
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro z _
    cases x z <;> cases y z <;> cases f z <;> decide
  omega

end Slots

-- W-1 = k g + r. Each address needs g private orientations; the
-- leftover r programs form a shared pool. n=min(W,2k).
theorem split_width (W k : ℕ) (p : 1 ≤ k) (lt : k < W) :
    let g := (W-1) / k
    let r := (W-1) % k
    0 < g ∧ r < k ∧ k*g + r + 1 = W ∧
    k < min W (2*k) ∧ min W (2*k) ≤ 2*k := by
  have h := Nat.div_add_mod (W-1) k
  have t := Nat.mod_lt (W-1) p
  have pg : 0 < (W-1) / k := Nat.div_pos (by omega) p
  omega

theorem count_miss (W k n g r missing : ℕ)
    (dk : k*g+r+1 = W)
    (p : n*g+r+1 ≤ W+missing) : (n-k)*g ≤ missing := by
  rw [Nat.sub_mul]
  omega

theorem share (W k n g l missing : ℕ) (h : n = min W (2*k))
    (z : l ≤ 2*g) (gap : (n-k)*g ≤ missing) :
    n*l*(W-k) ≤ 4*W*missing := by
  by_cases lt : W ≤ 2*k
  · rw [min_eq_left lt] at h
    subst n
    calc
      _ ≤ W*(2*g)*(W-k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ z)
      _ = 2*W*((W-k)*g) := by ring
      _ ≤ 4*W*missing := Nat.mul_le_mul (by omega) gap
  rw [min_eq_right (by omega)] at h
  subst n
  have h' : 2*k-k = k := by omega
  rw [h'] at gap
  calc
    _ ≤ 2*k*(2*g)*W :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ z) (Nat.sub_le _ _)
    _ = 4*W*(k*g) := by ring
    _ ≤ 4*W*missing := Nat.mul_le_mul_left _ gap

theorem one_big {J : Type} [Fintype J] (m : J → ℕ)
    (W k n g r l : ℕ)
    (ncard : Fintype.card J = n) (pn : k < n) (pg : 0 < g)
    (size : n = min W (2*k)) (budget : k*g+r+1=W)
    (rows : l ≤ 2*g) (gap : (n-k)*g ≤ ∑ j, m j) :
    ∃ j, l ≤ 4*m j := by
  by_contra bad
  have small : ∀ j, 4*m j < l := fun j => Nat.lt_of_not_ge (fun h => bad ⟨j,h⟩)
  by_cases low : W ≤ 2*k
  · have one : g = 1 := by
      by_contra ne
      have b := Nat.mul_le_mul_left k (show 2 ≤ g by omega)
      omega
    have zero : ∀ j, m j = 0 := by intro j; have q := small j; omega
    simp [one,zero] at gap
    omega
  rw [min_eq_right (by omega)] at size
  have nn : 0 < Fintype.card J := by omega
  have : Nonempty J := Fintype.card_pos_iff.mp nn
  have h : (∑ j, 4*m j) < ∑ _j : J, l :=
    sum_lt_sum_of_nonempty univ_nonempty (fun j _ => small j)
  rw [←mul_sum] at h
  have eq : (∑ _j : J, l) = n*l := by simp [ncard]
  rw [eq] at h
  have h' : n-k = k := by omega
  rw [h'] at gap
  have a := Nat.mul_le_mul_left n rows
  have b : n*(2*g) = 4*(k*g) := by rw [size]; ring
  omega

-- Physical channel. A single binary target. Only the purchase has a
-- second-stage fee. Addresses have their own first-stage fee.
def strength (t : ℚ) := (8+3*t-t^2)/32
def raw (t : ℚ) := (3+4*t)/16
def risk (t : ℚ) := (32-3*t+t^2)/128
def cost (t : ℚ) := (1+t)/4
def price (t : ℚ) := (3-2*t)/32

theorem ranges (t : ℚ) (l : 0 ≤ t) (h : t ≤ 1) :
    1/4 ≤ strength t ∧ strength t ≤ 5/16 ∧
    1/32 ≤ price t ∧ price t ≤ 3/32 ∧
    3/16 ≤ raw t ∧ raw t + 1/4 ≤ 11/16 := by
  unfold strength price raw
  have a := mul_nonneg l (sub_nonneg.mpr h)
  have b := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)
  constructor
  · nlinarith
  constructor
  · nlinarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem positive_mixture (g u : ℚ) (lg : 1/4 ≤ g) (hg : g ≤ 5/16)
    (lu : -1 ≤ u) (hu : u ≤ 1) :
    3/16 ≤ 1/2+g*u ∧ 1/2+g*u ≤ 13/16 ∧
    7/48 ≤ 1/4-g*u/3 ∧ 1/4-g*u/3 ≤ 17/48 ∧
    (1/2+g*u)/4+3*(1/4-g*u/3)/4 = 5/16 := by
  have pos : 0 ≤ g := by linarith
  have a := mul_le_mul_of_nonneg_left lu pos
  have b := mul_le_mul_of_nonneg_left hu pos
  exact ⟨by linarith,by linarith,by linarith,by linarith,by ring⟩

theorem ideal (t : ℚ) :
    (1/2-strength t)/4+3/16 = risk t ∧ raw t + 1/16 = cost t := by
  unfold risk strength cost raw
  constructor <;> ring

theorem price_identity (t u : ℚ) :
    risk u + price t * cost u =
    risk t + price t * cost t + (u-t)^2/128 := by
  unfold risk price cost
  ring

theorem full_rank :
    (risk 0 - 5/16)*(cost 1 - raw 0) ≠ (risk 1 - 5/16)*(cost 0 - raw 0) := by
  norm_num [risk,cost,raw]

theorem left_separation (t u : ℚ) (b : u ≤ t) (nt : t ≤ 1) :
    t-u ≤ 128*(risk u-risk t) := by
  unfold risk
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 2-t-u by linarith)]

theorem right_separation (t u : ℚ) (b : t ≤ u) (nt : 0 ≤ t) :
    u-t ≤ 128*(risk u+cost u-(risk t+cost t)) := by
  unfold risk cost
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 28+t+u by linarith)]

-- On each active pilot receipt a skipped BUY costs at least 1/4 in
-- conditional risk; an ill-aligned purchase costs at least 1/8 extra.
theorem active_loss (d p : ℚ) (good : 1/4 ≤ d) (far : 1/4 ≤ p) :
    (1/2-d) + 1/8 ≤ (1/2-d) + 2*d*p ∧ (1/2-d)+1/4 ≤ 1/2 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr good) (sub_nonneg.mpr far)]
  linarith

-- A raw score at address u with a fraction miss of the globally
-- unavailable active programs, not necessarily the intended address.
-- sk: active STOP fraction; bad: misaligned active BUY fraction;
-- idle: indicator of buying the idle branch.
def feasible (u miss R C : ℚ) : Prop :=
  ∃ sk bad idle : ℚ,
    0 ≤ sk ∧ 0 ≤ bad ∧ 0 ≤ idle ∧
    (miss ≤ sk+bad ∨ (miss ≤ 1 ∧ 1 ≤ idle)) ∧
    risk u + sk/16 + bad/32 ≤ R ∧ C = cost u - sk/16 + 3*idle/16

theorem control (u miss R C : ℚ) (ok : feasible u miss R C) :
    risk u ≤ R ∧ risk u + cost u ≤ R + C := by
  obtain ⟨sk,bad,idle,x,y,z,_,r,c⟩ := ok
  constructor <;> linarith

theorem robust_expose (t u miss R C : ℚ) (l : 0 ≤ t) (h : t ≤ 1)
    (ok : feasible u miss R C) :
    (u-t)^2/128 + miss/256 ≤ R + price t*C - (risk t + price t*cost t) := by
  obtain ⟨sk,bad,idle,x,y,z,g,r,c⟩ := ok
  obtain ⟨_,_,lo,hi,_⟩ := ranges t l h
  have a := mul_le_mul_of_nonneg_right hi x
  have b := mul_le_mul_of_nonneg_right lo z
  rw [c]
  rcases g with g|⟨g,i⟩ <;> nlinarith [price_identity t u]

-- Ordered equally spaced addresses with separation at least 1/(2k).
def apart (k t u : ℚ) : Prop := t = u ∨ 1 ≤ 2*k*(t-u) ∨ 1 ≤ 2*k*(u-t)

theorem deterministic_floor (k t u : ℚ) (m : ℚ → ℚ) (R C e : ℚ)
    (pk : 1 ≤ k) (l : 0 ≤ t) (h : t ≤ 1)
    (wide : 1/4 ≤ m t) (grid : apart k t u)
    (ok : feasible u (m u) R C)
    (re : R ≤ risk t+e) (ce : C ≤ cost t+e) :
    1 ≤ 1120*k*e := by
  obtain ⟨r,rc⟩ := control _ _ _ _ ok
  have kp : 0 ≤ k := by linarith
  rcases grid with eq|left|right
  · subst u
    have f := robust_expose t t _ _ _ l h ok
    obtain ⟨_,_,pl,ph,_⟩ := ranges t l h
    have charge := mul_le_mul_of_nonneg_left ce (show 0 ≤ price t by linarith)
    have ne : 0 ≤ e := by linarith
    have u := mul_le_mul_of_nonneg_right ph ne
    nlinarith [mul_le_mul_of_nonneg_right pk ne]
  · have o : u ≤ t := by
      by_contra no
      nlinarith [mul_nonpos_of_nonneg_of_nonpos kp (show t-u ≤ 0 by linarith)]
    have g := left_separation t u o h
    have cut : t-u ≤ 128*e := by linarith
    nlinarith [mul_le_mul_of_nonneg_left cut kp]
  have o : t ≤ u := by
    by_contra no
    nlinarith [mul_nonpos_of_nonneg_of_nonpos kp (show u-t ≤ 0 by linarith)]
  have g := right_separation t u o l
  have cut : u-t ≤ 256*e := by linarith
  nlinarith [mul_le_mul_of_nonneg_left cut kp]

theorem public_floor (k t u : ℚ) (m : ℚ → ℚ) (R C : ℚ)
    (pk : 1 ≤ k) (l : 0 ≤ t) (h : t ≤ 1) (grid : apart k t u)
    (pm : ∀ x, 0 ≤ m x) (mm : m t ≤ 1)
    (ok : feasible u (m u) R C) :
    m t ≤ 512*k^2*(R+price t*C-(risk t+price t*cost t)) := by
  have gap := robust_expose t u _ _ _ l h ok
  have pf : 0 ≤ 512*k^2 := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left gap pf)
  have km : 1 ≤ k^2 := by nlinarith
  rcases grid with eq|left|right
  · subst u
    nlinarith [mul_le_mul_of_nonneg_right km (pm t), pm t]
  · have a := sq_nonneg (2*k*(t-u)-1)
    nlinarith [mul_nonneg (sq_nonneg k) (pm u)]
  have a := sq_nonneg (2*k*(u-t)-1)
  nlinarith [mul_nonneg (sq_nonneg k) (pm u)]

section Aggregate
variable {I U : Type} [Fintype I] [Fintype U]

-- Average the exposed losses only AFTER fixing the entire table.
theorem pricing (p : U → ℚ) (r c : U → ℚ) (t e : ℚ)
    (unit : ∑ u, p u = 1) (lo : 0 ≤ t) (hi : t ≤ 1) (nn : 0 ≤ e)
    (rr : (∑ u, p u * r u) ≤ risk t + e)
    (cc : (∑ u, p u * c u) ≤ cost t + e) :
    (∑ u, p u * (r u + price t*c u - (risk t + price t*cost t))) ≤ 35*e/32 := by
  have h : (∑ u, p u * (price t*c u)) = price t * ∑ u, p u*c u := by
    rw [mul_sum]
    exact sum_congr rfl (fun u _ => by ring)
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [h,←sum_mul,←sum_mul,unit]
  obtain ⟨_,_,a,b,_⟩ := ranges t lo hi
  have s := mul_le_mul_of_nonneg_left cc (show 0 ≤ price t by linarith)
  nlinarith [mul_le_mul_of_nonneg_right b nn]

theorem lower_mixed (p : U → ℚ) (q : I → ℚ) (miss gap : U → I → ℚ)
    (k s e : ℚ)
    (np : ∀ u, 0 ≤ p u) (nq : ∀ i, 0 ≤ q i)
    (ps : ∑ u, p u = 1) (qs : ∑ i, q i = 1)
    (missed : ∀ u, s/4 ≤ ∑ i, q i * miss u i)
    (floor : ∀ u i, miss u i ≤ 512*k^2 * gap u i)
    (upper : ∀ i, (∑ u, p u * gap u i) ≤ 35*e/32) :
    s ≤ 2240*k^2*e := by
  have low (u : U) : s/4 ≤ 512*k^2 * ∑ i, q i * gap u i := by
    apply le_trans (missed u)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (floor u i) (nq i)
    linarith
  have both := sum_le_sum (s:=univ) fun u _ =>
    mul_le_mul_of_nonneg_left (low u) (np u)
  have up := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (upper i) (nq i)
  have eq : (∑ u, p u * (512*k^2 * ∑ i, q i * gap u i)) =
      512*k^2 * ∑ i, q i * ∑ u, p u * gap u i := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by ring
  rw [eq,←sum_mul,ps] at both
  rw [←sum_mul,qs] at up
  have z := mul_le_mul_of_nonneg_left up (show 0 ≤ 512*k^2 by positivity)
  nlinarith

end Aggregate

-- Check the interface from a physical choice of active purchases to
-- feasible, without postulating that every affordable act was used.
def bit (a : Bool) : ℚ := if a then 1 else 0

def conditionalError (truth : ℚ) (out : Bool) : ℚ :=
  if out then 1-truth else truth

theorem mismatch (v : ℚ) (mask report : Bool) :
    conditionalError (if mask then 1/2+v else 1/2-v) report =
      (1/2-v) + 2*v*bit (mask != report) := by
  cases mask <;> cases report <;> simp [conditionalError,bit] <;> ring

theorem idle_bayes (v : ℚ) (out : Bool) (hi : v ≤ 17/48) :
    v ≤ conditionalError v out := by
  cases out <;> simp [conditionalError]; linarith

def active (u d : ℚ) (buy : Bool) :=
  if buy then (1/2-strength u) + 2*strength u*d else 1/2

theorem branch (u d : ℚ) (buy missing : Bool) (lo : 0 ≤ u) (hi : u ≤ 1)
    (nd : 0 ≤ d) (far : buy = true → missing = true → 1/4 ≤ d) :
    (1/2-strength u) + bit (!buy)/4 + bit (buy && missing)/8 ≤ active u d buy := by
  have p := (ranges u lo hi).1
  cases buy <;> cases missing <;> simp [bit,active] at far ⊢
  all_goals first | linarith | nlinarith [mul_nonneg (show 0 ≤ strength u by linarith) nd]

theorem measured {O : Type} [Fintype O] (q d : O → ℚ) (buy missing : O → Bool)
    (idle : Bool) (u idleRisk miss : ℚ) (lo : 0 ≤ u) (hi : u ≤ 1)
    (mass : ∑ j, q j = 1) (pos : ∀ j, 0 ≤ q j)
    (base : 1/4 ≤ idleRisk) (nd : ∀ j, 0 ≤ d j)
    (far : ∀ j, buy j = true → missing j = true → 1/4 ≤ d j)
    (absent : miss ≤ (∑ j, q j * bit (missing j)) ∨ (miss ≤ 1 ∧ idle = true)) :
    feasible u miss
      (3*idleRisk/4+(∑ j, q j * active u (d j) (buy j))/4)
      (raw u + (3*bit idle + ∑ j, q j * bit (buy j))/16) := by
  have bn (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
  let skip := fun j => bit (!buy j)
  let bad := fun j => bit (buy j && missing j)
  have risk_bound : (∑ j, q j *((1/2-strength u) + skip j/4 + bad j/8)) ≤
      ∑ j, q j * active u (d j) (buy j) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (branch u (d j) (buy j) (missing j) lo hi (nd j) (far j)) (pos j)
  have nb (b : O → Bool) : 0 ≤ ∑ j, q j * bit (b j) :=
    sum_nonneg (fun j _ => mul_nonneg (pos j) (bn _))
  have s_eq : (∑ j, q j * skip j) + (∑ j, q j * bit (buy j)) = 1 := by
    rw [←sum_add_distrib,←mass]
    apply sum_congr rfl
    intro j _
    cases h : buy j <;> simp [skip,bit,h]
  have r_eq : (∑ j, q j * bit (missing j)) ≤
      (∑ j, q j * skip j) + (∑ j, q j * bad j) := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (pos j)
    cases h : buy j <;> cases k : missing j <;> simp [skip,bad,bit,h,k]
  refine ⟨∑ j, q j * skip j,∑ j, q j * bad j,bit idle,nb (fun j => !buy j),
          nb (fun j => buy j && missing j),bn idle,?_,?_,?_⟩
  · rcases absent with a|⟨b,c⟩
    · exact Or.inl (a.trans r_eq)
    exact Or.inr ⟨b,by simp [c,bit]⟩
  · have aux : (∑ j, q j *((1/2-strength u) + skip j/4 + bad j/8)) =
        (1/2-strength u)+(∑ j, q j * skip j)/4+(∑ j, q j * bad j)/8 := by
      simp only [mul_add,sum_add_distrib,←mul_div_assoc,←sum_div,←sum_mul,mass,one_mul]
    rw [aux] at risk_bound
    linarith [(ideal u).1]
  linarith [(ideal u).2]

-- k=1, W=2. A STOP, a BUY with response H1, and any other BUY.
-- Values are in units 1/64. TinyRisk is a lower bound, not a
-- substitution of a rounded value for the physical risk.
def tinyRisk (expensive : Bool) (gate : Option Bool) : ℕ :=
  if expensive then
    match gate with | none => 20 | some true => 15 | some false => 16
  else
    match gate with | none => 20 | some true => 20 | some false => 16

def tinyCharge (expensive : Bool) (gate idle : Option Bool) : ℕ :=
  (if expensive then 28 else 12) + (if gate.isSome then 4 else 0)
    + (if idle.isSome then 12 else 0)

def chooseJob (x y : Option Bool) (atOne : Bool) := if atOne then y else x

set_option maxHeartbeats 1000000 in
theorem two_slot_support :
    ∀ (x y : Option Bool) (a b v w z : Bool),
      let r := tinyRisk a (chooseJob x y v)
      let c := tinyCharge a (chooseJob x y v) (chooseJob x y w)
      let h := tinyRisk b (chooseJob x y z)
      4*r + c + 12*h ≥ 272 ∧ (16 ≤ h ∨ 92 ≤ 4*r + c) := by decide

theorem hard_price (z h e : ℚ) (split : 16 ≤ h ∨ 92 ≤ z)
    (lo : z ≤ 80+5*e) (hi : h ≤ 15+e) : 1 ≤ e := by
  rcases split with s|s <;> linarith

theorem exact_prices (r c h e : ℚ) (support : 272 ≤ 4*r + c + 12*h)
    (lo : r ≤ 16+e) (hi : h ≤ 15+e) :
    (c ≤ 16+e → 12 ≤ 17*e) ∧ (c ≤ 16 → 3 ≤ 4*e) := by
  constructor <;> intro q <;> linarith

theorem mix_witness :
    (60+8+17:ℚ)=85 ∧ (15+1+4:ℚ)=20 ∧
    (-8+17*4:ℚ)=60 ∧ (16*8-17*4:ℚ)=60 ∧
    (-1+4*4:ℚ)=15 ∧ (16-4*4:ℚ)=0 ∧
    (60:ℚ)/85/64=3/272 ∧ (15:ℚ)/20/64=3/256 := by norm_num

-- Alternative tariffs. Cost must now be preserved exactly, so there
-- is no uniform upper bound on the supporting prices.
theorem geometric_price (n : ℕ) : 1 + 7*(n:ℚ) ≤ (8:ℚ)^n := by
  induction n with
  | zero => norm_num
  | succ n h =>
    rw [pow_succ, Nat.cast_succ]
    linarith [(show 0 ≤ (n:ℚ) by positivity)]

theorem strict_jump (t u a J y : ℚ)
    (lo : 0 ≤ t) (lo' : 0 ≤ u) (na : 0 ≤ a) (steps : 1 ≤ J)
    (addr : u = t+128*a*J) (tariff : 1+7*J ≤ y) :
    a/2 ≤ risk u-risk t+a*(y-1)/2 := by
  have d : 0 ≤ u-t := by nlinarith [mul_nonneg na (show 0 ≤ J by linarith)]
  have bound : risk t-risk u ≤ 3*a*J := by
    unfold risk
    nlinarith [mul_nonneg d (add_nonneg lo lo')]
  have y1 := mul_le_mul_of_nonneg_left tariff na
  have y2 := mul_le_mul_of_nonneg_left steps na
  nlinarith

theorem strict_drop (t u a y : ℚ) (hi : t ≤ 1)
    (na : 0 ≤ a) (steps : 128*a ≤ t-u) (tariff : 0 ≤ y) :
    a/2 ≤ risk u-risk t+a*(y-1)/2 := by
  have z := left_separation t u (by linarith) hi
  nlinarith [mul_nonneg na tariff]

-- "vacant" covers either a free STOP or a nearly constant zero BUY;
-- if no such slot exists the idle report disagrees on at least 1/4.
theorem strict_shortage (u a p rate s f d m A C V : ℚ)
    (sk : 0 ≤ s) (bad : 0 ≤ f) (idle : 0 ≤ d)
    (price0 : 0 ≤ rate) (tiny : rate*p ≤ 1/256)
    (gap : m ≤ s+f ∨ (m ≤ 1 ∧ 1/4 ≤ d))
    (risk_control : risk u + s/16 + f/32 + 7*d/32 ≤ A)
    (cost_control : V-p*s/4 ≤ C) (step : a ≤ 1/128) :
    m/32 ≤ A + rate*C - (risk u+rate*V) ∧ a/2 ≤ 1/32 := by
  have loss := mul_le_mul_of_nonneg_left cost_control price0
  have small := mul_le_mul_of_nonneg_right tiny sk
  rcases gap with h|⟨h,w⟩ <;> constructor <;> nlinarith

theorem strict_floor (t u a rate A C V T : ℚ) (m : ℚ → ℚ)
    (na : 0 ≤ a) (small : a/2 ≤ 1/32)
    (nm : ∀ x, 0 ≤ m x) (mm : m t ≤ 1)
    (sep : (t = u ∧ T = V) ∨ a/2 ≤ risk u-risk t + rate*(V-T))
    (short : m u/32 ≤ A + rate*C - (risk u+rate*V)) :
    a/2*m t ≤ A+rate*C - (risk t+rate*T) := by
  rcases sep with ⟨rfl,rfl⟩|h
  · nlinarith [mul_le_mul_of_nonneg_right small (nm t)]
  nlinarith [mul_le_mul_of_nonneg_left mm na,nm u]

theorem strict_dual {I U : Type} [Fintype I] [Fintype U]
    (p : U → ℚ) (q : I → ℚ) (A C : U → I → ℚ) (R V π : I → ℚ)
    (m : U → I → ℚ) (a s e : ℚ)
    (np : ∀ u, 0 ≤ p u) (nq : ∀ i, 0 ≤ q i) (nπ : ∀ i, 0 ≤ π i)
    (ps : ∑ u, p u = 1) (qs : ∑ i, q i = 1) (na : 0 ≤ a)
    (missed : ∀ u, s/4 ≤ ∑ i, q i * m u i)
    (floor : ∀ u i, a/2*m u i ≤ A u i+π i*C u i-(R i+π i*V i))
    (riskok : ∀ i, (∑ u, p u * A u i) ≤ R i+e)
    (costok : ∀ i, (∑ u, p u * C u i) ≤ V i) :
    s*a/8 ≤ e := by
  have hi (i : I) : (∑ u, p u*(a/2*m u i)) ≤ e := by
    have le := sum_le_sum (s:=univ) (fun u _ =>
      mul_le_mul_of_nonneg_left (floor u i) (np u))
    have hz : (∑ u, p u * (π i*C u i)) = π i * ∑ u, p u*C u i := by
      rw [mul_sum]
      exact sum_congr rfl (fun u _ => by ring)
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at le
    rw [hz,←sum_mul,←sum_mul,ps] at le
    linarith [riskok i,mul_le_mul_of_nonneg_left (costok i) (nπ i)]
  have lo (u : U) : s*a/8 ≤ ∑ i, q i * (a/2*m u i) := by
    have eq : (∑ i, q i * (a/2*m u i)) = a/2 * ∑ i, q i*m u i := by
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    rw [eq]
    nlinarith [mul_le_mul_of_nonneg_left (missed u) na]
  have left := sum_le_sum (s:=univ) (fun u _ => mul_le_mul_of_nonneg_left (lo u) (np u))
  have right := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (hi i) (nq i))
  have eq : (∑ u, p u * ∑ i, q i * (a/2*m u i)) =
      ∑ i, q i * ∑ u, p u * (a/2*m u i) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by ring
  rw [eq,←sum_mul,ps] at left
  rw [←sum_mul,qs] at right
  linarith

end Ranked
end

#print axioms Ranked.deterministic_lift
#print axioms Ranked.mean_le
#print axioms Ranked.public_lift
#print axioms Ranked.proxy_lift
#print axioms Ranked.padding
#print axioms Ranked.restore
#print axioms Ranked.propagate
#print axioms Ranked.sphere_projection
#print axioms Ranked.chart_error
#print axioms Ranked.plane_chord
#print axioms Ranked.lift_error
#print axioms Ranked.realize
#print axioms Ranked.low_card
#print axioms Ranked.shortage
#print axioms Ranked.unique_tag
#print axioms Ranked.split_width
#print axioms Ranked.count_miss
#print axioms Ranked.share
#print axioms Ranked.one_big
#print axioms Ranked.ranges
#print axioms Ranked.positive_mixture
#print axioms Ranked.ideal
#print axioms Ranked.price_identity
#print axioms Ranked.full_rank
#print axioms Ranked.left_separation
#print axioms Ranked.right_separation
#print axioms Ranked.active_loss
#print axioms Ranked.control
#print axioms Ranked.robust_expose
#print axioms Ranked.deterministic_floor
#print axioms Ranked.public_floor
#print axioms Ranked.pricing
#print axioms Ranked.lower_mixed
#print axioms Ranked.mismatch
#print axioms Ranked.idle_bayes
#print axioms Ranked.branch
#print axioms Ranked.measured
#print axioms Ranked.two_slot_support
#print axioms Ranked.hard_price
#print axioms Ranked.exact_prices
#print axioms Ranked.mix_witness
#print axioms Ranked.geometric_price
#print axioms Ranked.strict_jump
#print axioms Ranked.strict_drop
#print axioms Ranked.strict_shortage
#print axioms Ranked.strict_floor
#print axioms Ranked.strict_dual

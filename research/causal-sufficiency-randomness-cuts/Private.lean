import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! One probe, two modes, independent stage randomness. The row lower
bound allows signed affine encoder weights: it needs only the aggregate
mode probability to lie in the unit interval. -/
namespace PrivateCuts
variable {K U E R : Type}
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section Span
variable [Fintype U] [Fintype E]

def vec (v : E → U → K) : Option U → E → K
  | none => fun _ => 1
  | some u => fun e => v e u

def mix (w : E → K) (v : E → U → K) (u : U) : K := ∑ e, w e * v e u

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem affine_sum {v : E → U → K} (c : Option U → K)
    (hc : ∑ i, c i • vec v i = 0) {w : E → K} (hw : ∑ e, w e = 1) :
    c none + ∑ u, c (some u) * mix w v u = 0 := by
  have he : ∀ e, c none + ∑ u, c (some u) * v e u = 0 := by
    intro e
    have t := congrFun hc e
    simpa [Fintype.sum_option, Finset.sum_apply, vec] using t
  calc
    _ = ∑ e, w e * (c none + ∑ u, c (some u) * v e u) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
      congr 1
      simp only [mix, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = 0 := by simp [he]

/-- If the affine hull meets every open orthant, there must be at least
d+1 points; the constant column is what produces the additional state. -/
theorem orthant (v : E → U → K)
    (all : ∀ x : U → Bool, ∃ w : E → K, ∑ e, w e = 1 ∧
      ∀ u, if x u then 0 < mix w v u else mix w v u < 0) :
    Fintype.card U + 1 ≤ Fintype.card E := by
  classical
  have lin : LinearIndependent K (vec v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let x : U → Bool := fun u => decide (0 < c (some u))
    obtain ⟨w,hw,hpos⟩ := all x
    obtain ⟨t,ht,hneg⟩ := all (fun u => !(x u))
    have hp := affine_sum c hc hw
    have hn := affine_sum c hc ht
    have hs : ∑ u, c (some u) * (mix w v u - mix t v u) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (add_left_cancel (hp.trans hn.symm))
    have hg (u : U) : (0 < c (some u) ∧ mix t v u < mix w v u) ∨
        (c (some u) ≤ 0 ∧ mix w v u < mix t v u) := by
      have ha := hpos u
      have hb := hneg u
      by_cases h : 0 < c (some u)
      · simp [x,h] at ha hb
        exact Or.inl ⟨h, lt_trans hb ha⟩
      · simp [x,h] at ha hb
        exact Or.inr ⟨le_of_not_gt h, lt_trans ha hb⟩
    have nn : ∀ u ∈ Finset.univ, 0 ≤ c (some u) * (mix w v u - mix t v u) := by
      intro u _
      rcases hg u with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact mul_nonneg h1.le (sub_nonneg.mpr h2.le)
      · exact mul_nonneg_of_nonpos_of_nonpos h1 (sub_nonpos.mpr h2.le)
    have zero (u : U) : c (some u) = 0 := by
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).mp hs u
        (Finset.mem_univ u)) with z | z
      · exact z
      · have e := sub_eq_zero.mp z
        rcases hg u with ⟨_,h⟩|⟨_,h⟩
        · exact (h.ne e.symm).elim
        · exact (h.ne e).elim
    rintro (_|u)
    · simpa [zero] using hp
    · exact zero u
  simpa [Module.finrank_pi] using lin.fintype_card_le_finrank
end Span

/-- A two-mode terminal probe induces affine hit probabilities. Different
rows and different column choices have disjoint successful address sets. -/
structure Reader (R K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  left : R → Bool → K
  right : R → Bool → K
  disjoint : ∀ i j, i ≠ j → ∀ b, left i b + left j (!b) ≤ 1 ∧
    right i b + right j (!b) ≤ 1

def prob (p : K) : Prop := 0 ≤ p ∧ p ≤ 1

variable (D : Reader R K)
def hit (i : R) (b : Bool) (p : K) : K :=
  D.left i b + p * (D.right i b - D.left i b)

def easy (i : R) : Prop := ∃ p, prob p ∧ 1 < 2 * hit D i false p ∧ 1 < 2 * hit D i true p

theorem crossed {i j : R} (h : i ≠ j) (b : Bool) {p : K}
    (hp : prob p) (hi : 1 < 2 * hit D i b p) : 2 * hit D j (!b) p ≤ 1 := by
  obtain ⟨a,c⟩ := D.disjoint i j h b
  have e := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hp.2)
  have f := mul_le_mul_of_nonneg_left c hp.1
  unfold hit at *
  linarith only [e,f,hi]

theorem between (i : R) (b : Bool) {p q r : K} (hp : p ≤ q) (hr : q ≤ r)
    (a : 2 * hit D i b p ≤ 1) (c : 2 * hit D i b r ≤ 1) : 2 * hit D i b q ≤ 1 := by
  unfold hit at *
  rcases le_total (D.left i b) (D.right i b) with h|h
  · linarith only [c, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h)]
  · linarith only [a, mul_le_mul_of_nonpos_right hp (sub_nonpos.mpr h)]

theorem no_three {i j k : R} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : easy D i) (hj : easy D j) (hk : ∃ r, prob r ∧ 1 < 2 * hit D k false r) : False := by
  obtain ⟨p,hp,a,b⟩ := hi
  obtain ⟨q,hq,c,d⟩ := hj
  obtain ⟨r,hr,e⟩ := hk
  have iq : 2 * hit D i true q ≤ 1 := crossed D hij.symm false hq c
  have ir : 2 * hit D i true r ≤ 1 := crossed D hik.symm false hr e
  have jp : 2 * hit D j true p ≤ 1 := crossed D hij false hp a
  have jr : 2 * hit D j true r ≤ 1 := crossed D hjk.symm false hr e
  have kp : 2 * hit D k false p ≤ 1 := crossed D hik true hp b
  have kq : 2 * hit D k false q ≤ 1 := crossed D hjk true hq d
  rcases le_total p q with hpq|hqp
  · rcases le_total q r with hqr|hrq
    · exact d.not_ge (between D j true hpq hqr jp jr)
    · rcases le_total p r with hpr|hrp
      · exact e.not_ge (between D k false hpr hrq kp kq)
      · exact b.not_ge (between D i true hrp hpq ir iq)
  · rcases le_total p r with hpr|hrp
    · exact b.not_ge (between D i true hqp hpr iq ir)
    · rcases le_total q r with hqr|hrq
      · exact e.not_ge (between D k false hqr hrp kq kp)
      · exact d.not_ge (between D j true hrq hqp jr jp)

section Local
variable [Fintype E] [Fintype U]

def row (i : R) (v : E → U → K) : Prop :=
  ∀ x : U → Bool, ∃ w : E → K, ∑ e, w e = 1 ∧
    ∀ u, prob (mix w v u) ∧ 1 < 2 * hit D i (x u) (mix w v u)

omit [Fintype U] in
theorem mix_affine (i : R) (v : E → U → K) (b : Bool) (u : U)
    {w : E → K} (h : ∑ e, w e = 1) :
    mix w (fun e t => hit D i b (v e t)) u = hit D i b (mix w v u) := by
  unfold mix hit
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul,
    ← mul_assoc]

theorem hard_cost (i : R) (v : E → U → K) (h : row D i v) (hard : ¬ easy D i) :
    Fintype.card U + 1 ≤ Fintype.card E := by
  let f := fun e u => hit D i true (v e u) - hit D i false (v e u)
  refine orthant f ?_
  intro x
  obtain ⟨w,hw,ha⟩ := h x
  refine ⟨w,hw,?_⟩
  intro u
  have eq : mix w f u = hit D i true (mix w v u) - hit D i false (mix w v u) := by
    rw [← mix_affine D i v true u hw, ← mix_affine D i v false u hw]
    simp only [mix,f,mul_sub,Finset.sum_sub_distrib]
  obtain ⟨hp,good⟩ := ha u
  rw [eq]
  cases hh : x u with
  | true =>
    rw [hh] at good
    have bad : 2 * hit D i false (mix w v u) ≤ 1 :=
      le_of_not_gt (fun e => hard ⟨_,hp,e,good⟩)
    simp only [ite_true]
    linarith only [good,bad]
  | false =>
    rw [hh] at good
    have bad : 2 * hit D i true (mix w v u) ≤ 1 :=
      le_of_not_gt (fun e => hard ⟨_,hp,good,e⟩)
    simp
    linarith only [good,bad]
end Local

section Lower
variable [Fintype R] [Fintype U] [Nonempty U]

theorem sum_cost (r3 : 3 ≤ Fintype.card R)
    (A : R → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (B : ℕ) (attain : ∀ i, ∃ p, prob p ∧ 1 < 2 * hit D i false p)
    (charge : ∀ i, ¬easy D i → B ≤ Fintype.card (A i)) :
    1 + (Fintype.card R - 1) * B ≤ ∑ i, Fintype.card (A i) := by
  classical
  have unique : ∀ i j, easy D i → easy D j → i = j := by
    intro i j hi hj
    by_contra hij
    have ex : ∃ k, i ≠ k ∧ j ≠ k := by
      have bound : ({i,j} : Finset R).card ≤ 2 := by
        simp [hij]
      by_contra hn
      have sub : (Finset.univ : Finset R) ⊆ {i,j} := by
        intro k _
        by_cases a : i = k
        · simp [a]
        · have b : j = k := Classical.byContradiction (fun b => hn ⟨k,a,b⟩)
          simp [b]
      have le := Finset.card_le_card sub
      rw [Finset.card_univ] at le
      omega
    obtain ⟨k,hik,hjk⟩ := ex
    exact no_three D hij hik hjk hi hj (attain k)
  have ex : ∃ k, ∀ i, i ≠ k → ¬easy D i := by
    by_cases h : ∃ k, easy D k
    · obtain ⟨k,hk⟩ := h
      exact ⟨k, fun i ne hi => ne (unique i k hi hk)⟩
    · obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card R by omega)
      exact ⟨k, fun i _ hi => h ⟨i,hi⟩⟩
  obtain ⟨k,hk⟩ := ex
  have lb : ∑ i : R, (if i = k then 1 else B) ≤
      ∑ i, Fintype.card (A i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i = k
    · rw [ite_eq_left h]
      exact Fintype.card_pos
    · rw [ite_eq_right h]
      exact charge i (hk i h)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at lb
  have e : (∑ i ∈ Finset.univ.erase k, (if i = k then 1 else B)) =
      (Fintype.card R - 1) * (B) := by
    calc
      _ = ∑ _i ∈ (Finset.univ : Finset R).erase k, (B) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_right (Finset.mem_erase.mp hi).1
      _ = _ := by simp
  rw [e, ite_eq_left rfl, Nat.add_comm] at lb
  exact lb

theorem private_lower (r3 : 3 ≤ Fintype.card R)
    (A : R → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (v : ∀ i, A i → U → K) (ok : ∀ i, row D i (v i)) :
    1 + (Fintype.card R - 1) * (Fintype.card U + 1) ≤ ∑ i, Fintype.card (A i) := by
  classical
  obtain ⟨u⟩ := ‹Nonempty U›
  apply sum_cost D r3 A
  · intro i
    obtain ⟨w,_,h⟩ := ok i (fun _ => false)
    exact ⟨_,h u⟩
  · exact fun i => hard_cost D i (v i) (ok i)

theorem fixed_lower (r3 : 3 ≤ Fintype.card R)
    (A : R → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (enc : ∀ i, (U → Bool) → A i) (v : ∀ i, A i → U → K)
    (ok : ∀ i x u, prob (v i (enc i x) u) ∧ 1 < 2 * hit D i (x u) (v i (enc i x) u)) :
    1 + (Fintype.card R - 1) * 2^Fintype.card U ≤ ∑ i, Fintype.card (A i) := by
  classical
  obtain ⟨u⟩ := ‹Nonempty U›
  apply sum_cost D r3 A
  · exact fun i => ⟨_,ok i (fun _ => false) u⟩
  · intro i h
    have inj : Function.Injective (enc i) := by
      intro x y he
      funext z
      obtain ⟨hp,hx⟩ := ok i x z
      have hy := (ok i y z).2
      rw [← he] at hy
      cases a : x z <;> cases b : y z
      · rfl
      · rw [a] at hx
        rw [b] at hy
        exact (h ⟨_,hp,hx,hy⟩).elim
      · rw [a] at hx
        rw [b] at hy
        exact (h ⟨_,hp,hy,hx⟩).elim
      · rfl
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj
end Lower

section Upper
variable [DecidableEq R] [DecidableEq U] [Fintype U] [Nonempty U]

def share (d : K) := 1 / (4*d-1)
def base (d : K) := (d-1)/(2*d-1)

theorem share_ok {d : K} (hd : 1 ≤ d) : prob (share d) := by
  unfold share prob
  have h : 0 < 4*d-1 := by linarith
  exact ⟨div_nonneg zero_le_one h.le, (div_le_iff₀ h).mpr (by linarith)⟩

theorem base_ok {d : K} (hd : 1 ≤ d) : prob (base d) := by
  unfold base prob
  have h : 0 < 2*d-1 := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr hd) h.le, (div_le_iff₀ h).mpr (by linarith)⟩

/-- Each of the two labels requests its own column, except that with
probability a it requests one common special row. -/
def reserve (k : R) (a : K) (ha : prob a) : Reader R K where
  left i b := (if i = k then a else 0) + (if b then 0 else 1-a)
  right i b := (if i = k then a else 0) + (if b then 1-a else 0)
  disjoint := by
    intro i j h b
    by_cases x : i = k
    · have y : j ≠ k := fun e => h (x.trans e.symm)
      cases b <;> simp [x,y]
    · by_cases y : j = k
      · cases b <;> simp [x,y]
      · cases b <;> simp [x,y,ha.1]

def freq (x : U → Bool) (u : U) : K :=
  if x u then 1 / (Fintype.card U : K) else 0

def lottery (x : U → Bool) : Option U → K
  | none => 1 - ∑ u, freq x u
  | some u => freq x u

def action (e : Option U) (u : U) : K :=
  base (Fintype.card U : K) + (if e = some u then 1 - base (Fintype.card U : K) else 0)

omit [DecidableEq U] [LinearOrder K] [IsStrictOrderedRing K] [Nonempty U] in
theorem normalized (x : U → Bool) : ∑ e, lottery x e = (1:K) := by
  simp [Fintype.sum_option,lottery]

omit [DecidableEq U] in
theorem valid_lottery (x : U → Bool) (e : Option U) : 0 ≤ (lottery x e : K) := by
  have hd : 0 < (Fintype.card U : K) := Nat.cast_pos.mpr Fintype.card_pos
  cases e with
  | none =>
    apply sub_nonneg.mpr
    apply le_trans (b := ∑ _i : U, (1:K) / (Fintype.card U : K))
    · exact Finset.sum_le_sum (fun i _ => by unfold freq; split <;> simp)
    · simp [hd.ne']
  | some u => simpa only [lottery, freq] using
      (show 0 ≤ (if x u then (1:K)/(Fintype.card U : K) else 0) by split <;> simp)

theorem valid_action (e : Option U) (u : U) : prob (action e u : K) := by
  by_cases h : e = some u
  · simp [action,h,prob]
  · simpa [action,h] using base_ok
      (show (1:K) ≤ (Fintype.card U : K) from Nat.one_le_cast.mpr Fintype.card_pos)

omit [LinearOrder K] [IsStrictOrderedRing K] [Nonempty U] in
theorem averaged (x : U → Bool) (u : U) :
    mix (lottery x) action u =
    base (Fintype.card U : K) + freq x u * (1 - base (Fintype.card U : K)) := by
  unfold mix action
  simp [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mul_ite,lottery]

theorem achieved {d : K} (hd : 1 ≤ d) :
    share d + (1/2 : K) * (1 - share d) = 2*d/(4*d-1) ∧
    (1-share d) * (1 - base d) = 2*d/(4*d-1) ∧
    (1-share d) * (base d + (1/d)*(1-base d)) = 2*d/(4*d-1) ∧
    1 < 2 * (2*d/(4*d-1)) := by
  have h : 0 < 4*d-1 := by linarith
  have t : 0 < 2*d-1 := by linarith
  have hp : 0 < d := by linarith
  have h1 : 1 - base d = d/(2*d-1) := by
    unfold base
    rw [eq_div_iff t.ne', sub_mul, div_mul_cancel₀ _ t.ne']
    ring
  have h2 : base d + (1/d)*(1-base d) = d/(2*d-1) := by
    rw [h1]
    unfold base
    rw [eq_div_iff t.ne', add_mul, div_mul_cancel₀ _ t.ne', mul_assoc,
      div_mul_cancel₀ _ t.ne', div_mul_cancel₀ _ hp.ne']
    ring
  have h3 : (1-share d) * (d/(2*d-1)) = 2*d/(4*d-1) := by
    rw [← mul_div_assoc, div_eq_div_iff t.ne' h.ne', mul_right_comm, sub_mul]
    unfold share
    rw [div_mul_cancel₀ _ h.ne']
    ring
  rw [h2,h1]
  refine ⟨?_,h3,h3,?_⟩
  · unfold share
    rw [eq_div_iff h.ne',add_mul,div_mul_cancel₀ _ h.ne',mul_assoc,
      sub_mul,div_mul_cancel₀ _ h.ne']
    ring
  · rw [← mul_div_assoc, lt_div_iff₀ h]
    linarith

omit [Nonempty U] [DecidableEq U] in
theorem special (k : R) (x : U → Bool) (u : U)
    (hd : 1 ≤ (Fintype.card U : K)) :
    hit (reserve k _ (share_ok hd)) k (x u) (1/2) =
      2*(Fintype.card U : K)/(4*(Fintype.card U : K)-1) := by
  rw [← (achieved hd).1]
  cases hb : x u <;> simp [hit,reserve]; ring

omit [Nonempty U] in
theorem ordinary (k i : R) (hne : i ≠ k) (x : U → Bool) (u : U)
    (hd : 1 ≤ (Fintype.card U : K)) :
    hit (reserve k _ (share_ok hd)) i (x u) (mix (lottery x) action u) =
      2*(Fintype.card U : K)/(4*(Fintype.card U : K)-1) := by
  rw [averaged]
  cases hb : x u with
  | true =>
    rw [← (achieved hd).2.2.1]
    simp [hit,reserve,hne,freq,hb]
    ring
  | false =>
    rw [← (achieved hd).2.1]
    simp [hit,reserve,hne,freq,hb]
    ring

/-- The private-coin witness has one mode at k, d+1 at any other row.
Each row uses the same physical two-mode reader. -/
theorem private_upper (k : R) (hd : 1 ≤ (Fintype.card U : K)) :
    (∀ x : U → Bool, ∀ u,
      1 < 2 * hit (reserve k _ (share_ok hd)) k (x u) (1/2)) ∧
    (∀ i, i ≠ k → ∀ x : U → Bool,
      (∀ e, 0 ≤ (lottery x e : K)) ∧ (∑ e, lottery x e = (1:K)) ∧
      ∀ u, 1 < 2 * hit (reserve k _ (share_ok hd)) i (x u) (mix (lottery x) action u)) := by
  constructor
  · intro x u
    rw [special k x u hd]
    exact (achieved hd).2.2.2
  · intro i h x
    refine ⟨valid_lottery x, normalized x, ?_⟩
    intro u
    rw [ordinary k i h x u hd]
    exact (achieved hd).2.2.2
end Upper

theorem miss_necessary {hit0 e0 e1 : K}
    (loss : 1 - hit0 ≤ e0 + e1) (a : e0 < 1/4) (b : e1 < 1/4) :
    1 < 2 * hit0 := by linarith

theorem fair_fallback {h : K} (a : 1 < 2 * h) : (1-h)/2 < 1/4 := by linarith

/-- With deterministic old encoding, store the whole word for ordinary
rows and only the row name for the special row. -/
theorem fixed_upper [DecidableEq R] (k : R) (i : R) (b : Bool) :
    hit (reserve k (1/3:K) (by unfold prob; norm_num)) i b
      (if i = k then 1/2 else if b then 1 else 0) = 2/3 := by
  by_cases h : i = k <;> cases b <;> simp [hit,reserve,h] <;> ring

section Shared
abbrev Port := Fin 3 ⊕ Bool

def coverage (i : Fin 3) (p : Port) : ℕ :=
  match p with
  | Sum.inl k => if i = k then 2 else 0
  | Sum.inr _ => 1

/-- Fix all random choices. With three early states the old record can only
store the mandatory row, so the choice of label cannot depend on the word. -/
theorem four_of_six : ∀ (p q : Port) (a b c : Bool),
    coverage 0 (if a then p else q) + coverage 1 (if b then p else q) +
      coverage 2 (if c then p else q) ≤ 4 := by decide

theorem fair_loss (p : K) :
    (1 - (1-p+p/2))/2 = p/4 := by ring

/-- Condition on one shared atom of mass p; the conditional private
lower bound supplies a circumstance with hit probability at most one half. -/
theorem atom_floor {p h e : K} (hp : 0 ≤ p) (hbad : 2*h ≤ 1)
    (hm : p*(1-h) ≤ 2*e) : p/4 ≤ e := by
  linarith only [hm,mul_le_mul_of_nonneg_left hbad hp]

theorem heavy {p : K} (hp : 2/3 ≤ p) :
    1-p+p/2 ≤ p ∧ (1 - (1-p+p/2))/2 = p/4 ∧ 1/6 ≤ p/4 := by
  exact ⟨by linarith, fair_loss p, by linarith⟩

theorem balance {p : K} (h : 1/3 ≤ p) (t : p ≤ 2/3) :
    ∃ a b : K, prob a ∧ prob b ∧
      p*1+(1-p)*b = 2/3 ∧ p*a+(1-p)*(1-b) = 2/3 ∧
      p*(1-a)+(1-p)*1 = 2/3 := by
  have hp : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  let a := (1/3)/p
  let b := (2/3-p)/(1-p)
  have ha : p*a = 1/3 := mul_div_cancel₀ _ hp.ne'
  have hb : (1-p)*b = 2/3-p := mul_div_cancel₀ _ hq.ne'
  refine ⟨a,b,?_,?_,?_,?_,?_⟩
  · exact ⟨div_nonneg (by norm_num) hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩
  · exact ⟨div_nonneg (sub_nonneg.mpr t) hq.le,(div_le_iff₀ hq).mpr (by linarith)⟩
  · linarith only [hb]
  · linarith only [ha,hb]
  · linarith only [ha]

theorem cluster {I : Type} [Fintype I] (w : I → K) (hs : ∑ i, w i = 1)
    (hw : ∀ i, w i ≤ 2/3) :
    ∃ C : Finset I, 1/3 ≤ ∑ i ∈ C, w i ∧ (∑ i ∈ C, w i) ≤ 2/3 := by
  classical
  by_cases big : ∃ i, 1/3 ≤ w i
  · obtain ⟨i,hi⟩ := big
    exact ⟨{i}, by simpa using hi, by simpa using hw i⟩
  let F := (Finset.univ : Finset (Finset I)).filter fun C => 1/3 ≤ ∑ i ∈ C, w i
  have hf : F.Nonempty := by
    exact ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hs]; norm_num⟩⟩
  obtain ⟨C,hC,minimal⟩ := Finset.exists_min_image F Finset.card hf
  have ge := (Finset.mem_filter.mp hC).2
  have nonempty : C.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at ge
    norm_num at ge
  obtain ⟨i,hi⟩ := nonempty
  have small : (∑ j ∈ C.erase i, w j) < 1/3 := by
    by_contra! no
    have hm := minimal (C.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩)
    exact (Finset.card_erase_lt_of_mem hi).not_ge hm
  refine ⟨C,ge,?_⟩
  rw [← Finset.sum_erase_add C w hi]
  have hwi : w i < 1/3 := lt_of_not_ge (fun e => big ⟨i,e⟩)
  linarith

end Shared

section Endpoint
def ordinaryAt (i : R) (p : K) := hit D i false p + hit D i true p ≤ 1

theorem sum_crossed {i j : R} (h : i ≠ j) (p : K) (hp : prob p) (b : Bool) :
    hit D i b p + hit D j (!b) p ≤ 1 := by
  obtain ⟨a,c⟩ := D.disjoint i j h b
  have e := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hp.2)
  have f := mul_le_mul_of_nonneg_left c hp.1
  unfold hit
  linarith only [e,f]

theorem one_exception {i j : R} (h : i ≠ j) {p : K} (hp : prob p)
    (bad : ¬ordinaryAt D i p) : ordinaryAt D j p := by
  have a := sum_crossed D h p hp false
  have b := sum_crossed D h p hp true
  unfold ordinaryAt at *
  simp only [Bool.not_false,Bool.not_true] at a b
  linarith

theorem ordinary_witness {i j k : R} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ l, ordinaryAt D l 0 ∧ ordinaryAt D l 1 := by
  have h0 : prob (0:K) := ⟨le_rfl,zero_le_one⟩
  have h1 : prob (1:K) := ⟨zero_le_one,le_rfl⟩
  by_cases a : ordinaryAt D i 0
  · by_cases b : ordinaryAt D i 1
    · exact ⟨i,a,b⟩
    · by_cases c : ordinaryAt D j 0
      · exact ⟨j,c,one_exception D hij h1 b⟩
      · exact ⟨k,one_exception D hjk h0 c,one_exception D hik h1 b⟩
  · by_cases c : ordinaryAt D j 1
    · exact ⟨j,one_exception D hij h0 a,c⟩
    · exact ⟨k,one_exception D hik h0 a,one_exception D hjk h1 c⟩

theorem guess_dominates (l : R) (h0 : ordinaryAt D l 0) (h1 : ordinaryAt D l 1)
    {p : K} (hp : prob p) :
    hit D l true p ≤ 1 - hit D l false p := by
  unfold ordinaryAt hit at *
  have a := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp.2)
  have b := mul_le_mul_of_nonneg_left h1 hp.1
  linarith only [a,b]

theorem endpoint (i : R) (b : Bool) {p : K} (hp : prob p)
    (h : 2/3 < hit D i b p) : 2/3 < hit D i b 0 ∨ 2/3 < hit D i b 1 := by
  by_contra! hh
  unfold hit at *
  obtain ⟨h0,h1⟩ := hh
  have a := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp.2)
  have c := mul_le_mul_of_nonneg_left h1 hp.1
  linarith only [a,c,h]

theorem both_low {i j k : R} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : ∃ p, prob p ∧ 2/3 < hit D j false p)
    (hk : ∃ p, prob p ∧ 2/3 < hit D k true p)
    (cap : ∀ z b, prob z → hit D i b z ≤ 1)
    {p : K} (hp : prob p) : hit D i false p + hit D i true p ≤ 4/3 := by
  obtain ⟨s,hs,hj'⟩ := hj
  obtain ⟨t,ht,hk'⟩ := hk
  have h0 : prob (0:K) := ⟨le_rfl,zero_le_one⟩
  have h1 : prob (1:K) := ⟨zero_le_one,le_rfl⟩
  have aux (z : K) (hz : prob z)
      (good : 2/3 < hit D j false z ∨ 2/3 < hit D k true z) :
      hit D i false z + hit D i true z ≤ 4/3 := by
    rcases good with a|a
    · have g : hit D j false z + hit D i true z ≤ 1 :=
        sum_crossed D hij.symm z hz false
      linarith only [a,g,cap z false hz]
    · have g : hit D k true z + hit D i false z ≤ 1 :=
        sum_crossed D hik.symm z hz true
      linarith only [a,g,cap z true hz]
  have ends : (2/3 < hit D j false 0 ∨ 2/3 < hit D k true 0) ∧
      (2/3 < hit D j false 1 ∨ 2/3 < hit D k true 1) := by
    rcases endpoint D j false hs hj' with a|a <;> rcases endpoint D k true ht hk' with b|b
    · have g : hit D j false 0 + hit D k true 0 ≤ 1 := sum_crossed D hjk 0 h0 false
      linarith only [a,b,g]
    · exact ⟨Or.inl a,Or.inr b⟩
    · exact ⟨Or.inr b,Or.inl a⟩
    · have g : hit D j false 1 + hit D k true 1 ≤ 1 := sum_crossed D hjk 1 h1 false
      linarith only [a,b,g]
  have ha := mul_le_mul_of_nonneg_left (aux 0 h0 ends.1) (sub_nonneg.mpr hp.2)
  have hb := mul_le_mul_of_nonneg_left (aux 1 h1 ends.2) hp.1
  unfold hit at *
  linarith only [ha,hb]

theorem no_collision {i j k : R} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : ∃ p, prob p ∧ 2/3 < hit D j false p)
    (hk : ∃ p, prob p ∧ 2/3 < hit D k true p)
    (cap : ∀ z b, prob z → hit D i b z ≤ 1)
    (enc : (U → Bool) → E) (v : E → U → K)
    (ok : ∀ x u, prob (v (enc x) u) ∧ 2/3 < hit D i (x u) (v (enc x) u)) :
    Function.Injective enc := by
  intro x y he
  funext u
  obtain ⟨hp,hx⟩ := ok x u
  have hy := (ok y u).2
  rw [← he] at hy
  have bound := both_low D hij hik hjk hj hk cap hp
  cases a : x u <;> cases b : y u
  · rfl
  · rw [a] at hx
    rw [b] at hy
    linarith only [hx,hy,bound]
  · rw [a] at hx
    rw [b] at hy
    linarith only [hx,hy,bound]
  · rfl
end Endpoint
#print axioms affine_sum
#print axioms orthant
#print axioms crossed
#print axioms between
#print axioms no_three
#print axioms mix_affine
#print axioms hard_cost
#print axioms sum_cost
#print axioms private_lower
#print axioms fixed_lower
#print axioms share_ok
#print axioms base_ok
#print axioms normalized
#print axioms valid_lottery
#print axioms valid_action
#print axioms averaged
#print axioms achieved
#print axioms special
#print axioms ordinary
#print axioms private_upper
#print axioms miss_necessary
#print axioms fair_fallback
#print axioms fixed_upper
#print axioms four_of_six
#print axioms fair_loss
#print axioms atom_floor
#print axioms heavy
#print axioms balance
#print axioms cluster
#print axioms sum_crossed
#print axioms one_exception
#print axioms ordinary_witness
#print axioms guess_dominates
#print axioms endpoint
#print axioms both_low
#print axioms no_collision
end PrivateCuts

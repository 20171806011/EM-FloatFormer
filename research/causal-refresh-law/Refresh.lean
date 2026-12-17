import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Refresh
open Real Set Finset

open MeasureTheory
open scoped Classical
set_option maxHeartbeats 400000

section Packing
variable {I : Type} {m : ℕ}

theorem short_card (S : Finset (Fin m))
    (h : ∀ i∈S,∀ j∈S, i.val ≤ j.val+4) : S.card≤5 := by
  have hh : S.card ≤ (Finset.range 5).card := by
    refine card_le_card_of_injOn (fun i : Fin m => i.val % 5) ?_ ?_
    · exact fun i _ => mem_range.mpr (Nat.mod_lt _ (by decide))
    intro i hi j hj e
    have a := h i hi j hj
    have b := h j hj i hi
    change i.val % 5 = j.val % 5 at e
    omega
  simpa using hh

theorem local_card (i : Fin m) (S : Finset (Fin m))
    (h : ∀ j∈S, i.val ≤ j.val+4 ∧ j.val ≤ i.val+4) : S.card≤9 := by
  have hh : S.card ≤ (Finset.range 9).card := by
    refine card_le_card_of_injOn (fun i : Fin m => i.val % 9) ?_ ?_
    · exact fun j _ => mem_range.mpr (Nat.mod_lt _ (by decide))
    intro j hj k hk e
    have a := h j hj
    have b := h k hk
    change j.val % 9 = k.val % 9 at e
    omega
  simpa using hh

theorem light_capacity [DecidableEq I] (L : Finset (Fin m)) (U : Finset I)
    (A : Fin m → Finset I)
    (lo : ∀ i∈L, 5 ≤ (U ∩ A i).card)
    (span : ∀ i j, ∀ q∈A i,q∈A j → i.val ≤ j.val+4) :
    L.card≤U.card := by
  have f : L.card*5 ≤ U.card*5 := calc
    L.card*5 = ∑ _i∈L,5 := by simp
    _ ≤ ∑ i∈L,(U ∩ A i).card := Finset.sum_le_sum lo
    _ = ∑ i∈L,∑ q∈U, (if q∈A i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite_mem]
      simp
    _ = ∑ q∈U,∑ i∈L, (if q∈A i then 1 else 0) := Finset.sum_comm
    _ ≤ ∑ _q∈U,5 := by
      apply Finset.sum_le_sum
      intro q _
      rw [Finset.sum_boole, Nat.cast_id]
      exact short_card _ (fun i hi j hj => span i j q (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    _ = U.card*5 := by simp
  omega

theorem pack [DecidableEq I] [Nonempty I]
    (Q : Finset I) (A : Fin m → Finset I) (B : Fin m → I → Prop)
    (sub : ∀i,A i ⊆ Q)
    (span : ∀ i j, ∀ q∈A i,q∈A j → i.val ≤ j.val+4)
    (mass : ∀ i,(∃ q,B i q) ∨ 15 ≤ (A i).card)
    (near : ∀ i q,B i q → q∈A i)
    (uniq : ∀ i j q,B i q → B j q → i=j) :
    m ≤ Q.card := by
  let S := Finset.univ.filter (fun i => ∃ q,B i q)
  have select : ∀ i,∃ q, i∈S → B i q := by
    intro i
    by_cases a : i∈S
    · obtain ⟨q,hq⟩ := (mem_filter.mp a).2
      exact ⟨q,fun _ => hq⟩
    exact ⟨Classical.ofNonempty,fun h => False.elim (a h)⟩
  choose g hg using select
  have injective : Set.InjOn g ↑S := by
    intro i hi j hj e
    apply uniq i j (g i) (hg i hi)
    rw [e]
    exact hg j hj
  let R := S.image g
  have size : R.card=S.card := Finset.card_image_of_injOn injective
  have inc : R⊆Q := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact sub j (near j _ (hg j hj))
  have around : ∀ i, (A i ∩ R).card ≤ 9 := by
    intro i
    let J := S.filter (fun j => g j ∈ A i)
    have bound : J.card ≤ 9 := by
      apply local_card i
      intro j hj
      obtain ⟨hs,hq⟩ := mem_filter.mp hj
      have h := near j _ (hg j hs)
      exact ⟨span _ _ _ hq h,span _ _ _ h hq⟩
    have d : A i ∩ R ⊆ J.image g := by
      intro q hq
      obtain ⟨b,c⟩ := mem_inter.mp hq
      obtain ⟨j,hj,rfl⟩ := mem_image.mp c
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,b⟩,rfl⟩
    exact (Finset.card_le_card d).trans (Finset.card_image_le.trans bound)
  have lo : ∀i∈Sᶜ, 5 ≤ ((Q\R) ∩ A i).card := by
    intro i hi
    have no : ¬ ∃q,B i q := fun a => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,a⟩)
    have h : A i \ R ⊆ (Q\R) ∩ A i := by
      intro q hq
      obtain ⟨hx,hy⟩ := mem_sdiff.mp hq
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨sub i hx,hy⟩,hx⟩
    apply le_trans _ (Finset.card_le_card h)
    have a := card_sdiff_add_card_inter (A i) R
    have b := (mass i).resolve_left no
    have c := around i
    omega
  have f := light_capacity Sᶜ (Q\R) A lo span
  have c := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at c
  rw [Finset.card_sdiff_of_subset inc] at f
  have w := Finset.card_le_card inc
  omega

theorem enough_local_mass [DecidableEq I] (A : Finset I) (p : I→ℝ)
    (pass : 89/100 ≤ ∑ q∈A,p q)
    (light : ∀q∈A,p q ≤ 1/16) : 15 ≤ A.card := by
  have h := Finset.sum_le_sum light
  rw [Finset.sum_const,nsmul_eq_mul] at h
  by_contra contrary
  have a : (A.card:ℝ)≤14 := by exact_mod_cast (show A.card≤14 by omega)
  linarith

end Packing


section Geometry

variable {I : Type} [Fintype I]

def close (D a x : ℝ) := a-D/2≤x ∧ x≤a+D/2
def bin (c : I→ℝ) (l h : ℝ) := Finset.univ.filter (fun q => c q ∈ Ioo l (l+h))
def inner (l h D : ℝ) := Icc (l+D) (l+h-D)
def evol (r x u : ℝ) := r*x+(1-r)*u

variable {l h D r : ℝ} {c : I→ℝ}

theorem close_bin {x : ℝ} {q : I} (hd : 0<D) (hx : x∈inner l h D)
    (near : close D (c q) x) : q ∈ bin c l h := by
  apply mem_filter.mpr
  exact ⟨mem_univ _,by constructor <;> linarith [hx.1,hx.2,near.1,near.2]⟩

theorem close_mid {a x w : ℝ} (lo : close D a (x-w/2)) (hi : close D a (x+w/2)) :
    close D a x := by
  unfold close
  constructor <;> linarith [lo.1,lo.2,hi.1,hi.2]

theorem room_bound (hd : 0<D) (good : 2*D<h) {w : ℝ}
    (cov : ∀x ∈ inner l h D,∃ q, close D (c q) (x-w/2) ∧ close D (c q) (x+w/2)) :
    0<(bin c l h).card ∧ (h-2*D)/(bin c l h).card + w ≤ D := by
  let Q := bin c l h
  let R := fun q => Icc (c q-D/2+w/2) (c q+D/2-w/2)
  have non : l+D≤l+h-D := by linarith
  obtain ⟨q,lo,hi⟩ := cov _ (left_mem_Icc.mpr non)
  have nq : q∈Q := close_bin hd (left_mem_Icc.mpr non) (close_mid lo hi)
  have np : 0<Q.card := Finset.card_pos.mpr ⟨q,nq⟩
  have sub : inner l h D ⊆ ⋃q∈Q,R q := by
    intro x hx
    obtain ⟨a,aa,bb⟩ := cov _ hx
    exact mem_iUnion₂.mpr ⟨a,close_bin hd hx (close_mid aa bb),
      by constructor <;> linarith [aa.1,bb.2]⟩
  have b : volume (⋃ q∈Q,R q) ≠ ⊤ :=
    (measure_biUnion_lt_top Q.finite_toSet (fun _ _ => measure_Icc_lt_top)).ne
  have vol : h-2*D ≤ (Q.card:ℝ)*(D-w) := calc
    h-2*D = volume.real (inner l h D) := by
      rw [inner,Real.volume_real_Icc_of_le non]; ring
    _ ≤ volume.real (⋃ q∈Q,R q) := measureReal_mono sub b
    _ ≤ ∑ q∈Q,volume.real (R q) := measureReal_biUnion_finset_le Q R
    _ = ∑ _q∈Q,(D-w) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show R a=Icc (c a-D/2+w/2) (c a+D/2-w/2) from rfl,
        Real.volume_real_Icc_of_le (by linarith [lo.1,hi.2])]
      ring
    _ = _ := by simp [mul_sub]
  have hn : 0 < (Q.card:ℝ) := by exact_mod_cast np
  exact ⟨np, by
    change (h-2*D)/(Q.card:ℝ)+w ≤ D
    rw [← le_sub_iff_add_le,div_le_iff₀ hn,mul_comm (D-w)]; exact vol⟩

theorem one_cut (hd : 0<D) (good : 2*D<h)
    (cov : ∀x∈inner l h D,∃q, close D (c q) x) :
    0<(bin c l h).card ∧ (h-2*D)/(bin c l h).card ≤ D := by
  have w := room_bound (c:=c) (l:=l) (w:=0) hd good (fun x hx => by
    obtain ⟨q,hq⟩ := cov x hx
    exact ⟨q,by simpa using hq,by simpa using hq⟩)
  simpa using w

structure Field (l h D r : ℝ) : Prop where
  d : 0<D
  openCore : 2*D<h
  pos : 0<r
  contract : r<1
  left : r*h≤(1-r)*l
  right : r*h≤(1-r)*(1-l-h)

theorem same_receipt (cell : Field l h D r) {x y : ℝ}
    (hx : x∈inner l h D) (hy : y∈inner l h D) :
    ∃ u∈Icc (0:ℝ) 1, evol r x u=y := by
  have b : 0<1-r := by linarith [cell.contract]
  have a := mul_le_mul_of_nonneg_left (show x-y≤h by linarith [hx.2,hy.1,cell.d]) cell.pos.le
  have v := mul_le_mul_of_nonneg_left (show y-x≤h by linarith [hy.2,hx.1,cell.d]) cell.pos.le
  have f := mul_le_mul_of_nonneg_left (show l≤y by linarith [hy.1,cell.d]) b.le
  have g := mul_le_mul_of_nonneg_left (show y≤l+h by linarith [hy.2,cell.d]) b.le
  exact ⟨(y-r*x)/(1-r),⟨div_nonneg (by linarith [cell.left]) b.le,
    (div_le_iff₀ b).mpr (by linarith [cell.right])⟩,
    by unfold evol; rw [mul_div_cancel₀ _ b.ne']; ring⟩

def paired (c : I→ℝ) (D r x y : ℝ) :=
  ∀u∈Icc (0:ℝ) 1,∃q,close D (c q) (evol r x u) ∧ close D (c q) (evol r y u)

theorem paired_cost (cell : Field l h D r) {x y w : ℝ}
    (hx : x∈inner l h D) (hy : y∈inner l h D)
    (g : paired c D r (x-w/2) (y+w/2)) :
    (h-2*D)/(bin c l h).card + r*(y-x+w) ≤ D := by
  apply (room_bound (c:=c) (l:=l) cell.d cell.openCore _).2
  intro z hz
  have avg : (x+y)/2∈inner l h D := by
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  obtain ⟨u,hu,eq⟩ := same_receipt cell avg hz
  obtain ⟨q,a,b⟩ := g u hu
  refine ⟨q,?_,?_⟩
  · convert a using 1
    unfold evol at *
    linarith
  · convert b using 1
    unfold evol at *
    linarith

end Geometry


section Link
variable {I J : Type} [Fintype I] [Fintype J]
variable {l h D r b : ℝ} {c : I→ℝ} {d : J→ℝ}

def relevant (c : I→ℝ) (D x : ℝ) :=
   Finset.univ.filter (fun q => close D (c q) x)

def Work (c : I→ℝ) (d : J→ℝ) (l h D r b : ℝ) (P : ℝ→I→ℝ) : Prop :=
  (∀x∈inner l h D,89/100 ≤ ∑q∈relevant c D x,P x q) ∧
  (∀x∈inner l h D,∀y∈inner l h D, x<y → ∀q,1/16<P x q → 1/16<P y q →
    paired d D r (x-b/2) (y+b/2))

theorem route_cost [Nonempty I] (cell : Field l h D r)
    (pos : 0<(bin c l h).card)
    {P : ℝ→I→ℝ} (valid : Work c d l h D r b P) :
    r*((h-2*D)/(bin c l h).card+b) + (h-2*D)/(bin d l h).card ≤ D ∨
      5*(h-2*D) ≤ D*(bin c l h).card := by
  let Q := bin c l h
  let n := Q.card
  let s := (h-2*D)/(n:ℝ)
  let X := fun i:Fin (n+1) => l+D+i.val*s
  have pn : 0<(n:ℝ) := by exact_mod_cast pos
  have sr : 0<s := div_pos (by linarith [cell.openCore]) pn
  have eq : n*s=h-2*D := mul_div_cancel₀ _ pn.ne'
  have xi : ∀ i:Fin (n+1), X i∈inner l h D := by
    intro i
    have z : (i.val:ℝ)≤n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    unfold X
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) sr.le]
    linarith [mul_le_mul_of_nonneg_right z sr.le]
  by_contra deny
  have cost : D<r*(s+b)+(h-2*D)/(bin d l h).card :=
    lt_of_not_ge (fun a => deny (Or.inl a))
  have gap : D<5*s := by
    have a : D*n<5*(h-2*D) := lt_of_not_ge (fun f => deny (Or.inr f))
    apply (mul_lt_mul_iff_left₀ pn).mp
    linarith
  let A := fun i => relevant c D (X i)
  let B := fun i q => q∈A i ∧ 1/16<P (X i) q
  have inc : ∀i,A i⊆Q := by
    intro i q hq
    exact close_bin cell.d (xi i) (mem_filter.mp hq).2
  have short : ∀ i j, ∀ q∈A i,q∈A j → i.val ≤ j.val+4 := by
    intro i j q hi hj
    have v := (mem_filter.mp hi).2
    have w := (mem_filter.mp hj).2
    by_contra d'
    have a : (j.val:ℝ)+5 ≤ i.val := by exact_mod_cast (show j.val+5 ≤ i.val by omega)
    have u := v.2
    have t := w.1
    unfold X at u t
    linarith [mul_le_mul_of_nonneg_right a sr.le]
  have choice : ∀i,(∃q,B i q) ∨ 15≤(A i).card := by
    intro i
    by_cases g : ∃q,B i q
    · exact Or.inl g
    right
    exact enough_local_mass (A i) (P (X i)) (valid.1 _ (xi i))
      (fun q hq => le_of_not_gt (fun gt => g ⟨q,hq,gt⟩))
  have single : ∀i j q,B i q → B j q → i<j → False := by
    intro i j q gi gj ilt
    have a : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1≤j.val from ilt)
    have step : s ≤ X j - X i := by
      unfold X; linarith [mul_le_mul_of_nonneg_right a sr.le]
    have va := valid.2 _ (xi i) _ (xi j) (by linarith) q gi.2 gj.2
    have lo := paired_cost cell (xi i) (xi j) va
    have w := mul_le_mul_of_nonneg_left step cell.pos.le
    linarith
  have one : ∀ i j q,B i q → B j q → i=j := by
    intro i j q gi gj
    rcases lt_trichotomy i j with g|g|g
    · exact False.elim (single i j q gi gj g)
    · exact g
    exact False.elim (single j i q gj gi g)
  have too := pack Q A B inc short choice (fun _ _ h' => h'.1) one
  exact (Nat.not_succ_le_self n) too

end Link


section Probability
variable {I : Type} [Fintype I]

structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  nonneg : ∀q,0≤p q
  norm : ∑ q,p q=1

def prob (P : Law I) (A : Finset I) := ∑ q∈A,P.p q
def good (P : Law I) (c : I→ℝ) (D x : ℝ) :=
  19/20 ≤ prob P (relevant c D x)
def similar (P Q : Law I) := ∀A,prob P A ≤ prob Q A + 1/100

variable {P Q : Law I} {x y D : ℝ} {c d : I→ℝ}

theorem total (P : Law I) (A : Finset I) : prob P A ≤ 1 := by
  rw [←P.norm,prob]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => P.nonneg _)

theorem reflexive (P : Law I) : similar P P := fun _ => by linarith

theorem good_element (h : good P c D x) : ∃q,close D (c q) x := by
  by_contra a
  have e : relevant c D x = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun q g => a ⟨q,(mem_filter.mp g).2⟩)
  unfold good prob at h
  rw [e,Finset.sum_empty] at h
  linarith

theorem substantial [DecidableEq I] (h : good P c D x)
    {q:I} (mass : 1/20<P.p q) : close D (c q) x := by
  by_contra a
  let A := relevant c D x
  have nq : q∉A := fun g => a (mem_filter.mp g).2
  have s := total P (insert q A)
  unfold prob at s
  rw [Finset.sum_insert nq] at s
  change 19/20≤ ∑ i∈A,P.p i at h
  linarith

theorem weight [DecidableEq I] (h : similar P Q) {q:I}
    (mass : 1/16<P.p q) : 1/20<Q.p q := by
  have s := h {q}
  simp [prob] at s
  linarith

theorem joint_mass [DecidableEq I] (lo : good P c D x) (hi : good Q d D y)
    (sim : similar Q P) :
    89/100 ≤ prob P (relevant c D x ∩ relevant d D y) := by
  let A := relevant c D x
  let B := relevant d D y
  have a : prob P (A∪B) + prob P (A∩B) = prob P A + prob P B :=
    Finset.sum_union_inter
  change 19/20 ≤ prob P A at lo
  change 19/20 ≤ prob Q B at hi
  change 89/100 ≤ prob P (A∩B)
  linarith [sim B,total P (A∪B)]

theorem overlap [DecidableEq I] (lo : good P c D x) (hi : good Q d D y)
    (sim : similar Q P) :
    ∃q,close D (c q) x ∧ close D (d q) y := by
  have v := joint_mass lo hi sim
  have n : (relevant c D x ∩ relevant d D y).Nonempty := by
    by_contra bad
    rw [prob,Finset.not_nonempty_iff_eq_empty.mp bad,Finset.sum_empty] at v
    linarith
  obtain ⟨q,g⟩ := n
  obtain ⟨i,j⟩ := mem_inter.mp g
  exact ⟨q,(mem_filter.mp i).2,(mem_filter.mp j).2⟩

theorem midpoint_mass [DecidableEq I] {w : ℝ}
    (lo : good P c D (x-w/2)) (hi : good Q c D (x+w/2))
    (sim : similar Q P) :
    89/100 ≤ prob P (relevant c D x) := by
  apply (joint_mass lo hi sim).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => P.nonneg q)
  intro q g
  obtain ⟨a,b⟩ := mem_inter.mp g
  exact mem_filter.mpr ⟨mem_univ _,close_mid (mem_filter.mp a).2 (mem_filter.mp b).2⟩

end Probability

section Machine
variable {w : ℕ}

def unit := Icc (0:ℝ) 1

structure Plan (w : ℕ) where
  init : ℝ→Fin w
  buy : Fin w→Bool
  early : Fin w→ℝ→ℝ→Law (Fin w)
  wait : Fin w→ℝ→Fin w
  finish : Fin w→ℝ→Fin w
  late : Fin w→ℝ→ℝ→Law (Fin w)
  c0 : Fin w→ℝ
  c1 : Fin w→ℝ
  c2 : Fin w→ℝ

def after (P : Plan w) (u : ℝ) (q : Fin w) := P.c2 (P.finish q u)

structure Pass (P : Plan w) (D r : ℝ) : Prop where
  first : ∀x∈unit,close D (P.c0 (P.init x)) x
  early : ∀x∈unit,P.buy (P.init x)=true → ∀u∈unit,
    good (P.early (P.init x) u (evol r x u)) P.c1 D (evol r x u) ∧
    ∀v∈unit,good (P.early (P.init x) u (evol r x u)) (after P v) D (evol r (evol r x u) v)
  late : ∀x∈unit,P.buy (P.init x)=false → ∀u∈unit,
    close D (P.c1 (P.wait (P.init x) u)) (evol r x u) ∧
    ∀v∈unit,good (P.late (P.wait (P.init x) u) v (evol r (evol r x u) v)) P.c2 D (evol r (evol r x u) v)

def Modulus (K : Fin w→ℝ→ℝ→Law (Fin w)) (D : ℝ) :=
  ∀i,∀u∈unit,∀x y,|x-y|≤D → similar (K i u x) (K i u y)

variable {P : Plan w} {D r l h : ℝ}

theorem core_bounds (cell : Field l h D r) : 0≤l ∧ l+h≤1 := by
  have hp := mul_pos cell.pos (show 0<h by linarith [cell.d,cell.openCore])
  have b : 0<1-r := by linarith [cell.contract]
  exact ⟨nonneg_of_mul_nonneg_right (hp.le.trans cell.left) b,
    by linarith [nonneg_of_mul_nonneg_right (hp.le.trans cell.right) b]⟩

theorem inner_unit (cell : Field l h D r) {x : ℝ}
    (hx : x∈inner l h D) : x∈unit :=
  ⟨by linarith [hx.1,(core_bounds cell).1,cell.d],
   by linarith [hx.2,(core_bounds cell).2,cell.d]⟩

theorem flat (r x : ℝ) : evol r x x=x := by unfold evol; ring

theorem ranges (ok : Pass P D r) {x:ℝ} (hx:x∈unit) :
    (∃ q,close D (P.c1 q) x) ∧ (∃ q,close D (P.c2 q) x) := by
  cases a : P.buy (P.init x) with
  | false =>
    have s := ok.late x hx a x hx
    have z := s.2 x hx
    have g := s.1
    rw [flat] at z g
    rw [flat] at z
    exact ⟨⟨_,g⟩,good_element z⟩
  | true =>
    have s := ok.early x hx a x hx
    have z := s.2 x hx
    have g := s.1
    rw [flat] at z g
    rw [flat] at z
    obtain ⟨q,f⟩ := good_element z
    exact ⟨good_element g,⟨_,f⟩⟩

theorem close_gap {a x y : ℝ} (hx : close D a x) (hy : close D a y) :
    |x-y|≤D := by
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem same_gap {x y u : ℝ} (cell : Field l h D r)
    (e : |x-y|≤D) : |evol r x u-evol r y u|≤D := by
  have hp : 0≤r := cell.pos.le
  rw [show evol r x u-evol r y u=r*(x-y) by unfold evol; ring,abs_mul,abs_of_nonneg hp]
  exact (mul_le_of_le_one_left (abs_nonneg _) cell.contract.le).trans e

end Machine


section Aim

variable {w : ℕ} {l h D r x y z : ℝ}
def side (c : Fin w→ℝ) (l h D : ℝ) := (h-2*D)/(bin c l h).card

theorem collision {c:Fin w→ℝ} (cell : Field l h D r) (write : ℝ→Fin w)
    (legal : ∀u∈inner l h D,close D (c (write u)) u) :
    ∃x∈inner l h D,∃y∈inner l h D,write x=write y ∧ side c l h D≤y-x ∧ x<y := by
  let n := (bin c l h).card
  have pn : 0<(n:ℝ) := by
    exact_mod_cast (one_cut (l:=l) (c:=c) cell.d cell.openCore
      (fun u hu => ⟨_,legal _ hu⟩)).1
  let s := side c l h D
  let X := fun i:Fin (n+1) => l+D+i.val*s
  have sr : 0<s := div_pos (by linarith [cell.openCore]) pn
  have eq : n*s=h-2*D := mul_div_cancel₀ _ pn.ne'
  have xi : ∀ i:Fin (n+1), X i∈inner l h D := by
    intro i
    have z : (i.val:ℝ)≤n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    unfold X
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) sr.le]
    linarith [mul_le_mul_of_nonneg_right z sr.le]
  by_contra none
  have no : ∀i j:Fin (n+1), write (X i) = write (X j) → i<j → False := by
    intro i j same ij
    have z : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1≤j.val from ij)
    have len : s ≤ X j-X i := by
      unfold X; linarith [mul_le_mul_of_nonneg_right z sr.le]
    exact none ⟨_,xi i,_,xi j,same,len,by linarith⟩
  have f : (Finset.univ:Finset (Fin (n+1))).card ≤ (bin c l h).card := by
    refine Finset.card_le_card_of_injOn (fun i => write (X i)) ?_ ?_
    · exact fun i _ => close_bin cell.d (xi i) (legal _ (xi i))
    intro i _ j _ a
    exact le_antisymm (le_of_not_gt (no _ _ a.symm)) (le_of_not_gt (no _ _ a))
  rw [Finset.card_univ,Fintype.card_fin] at f
  exact (Nat.not_succ_le_self n) f

def aim (r x y z : ℝ) := (z-r*((x+y)/2))/(1-r)
def length (r x y : ℝ) := r*(y-x)

theorem aim_legal (cell : Field l h D r)
    (hx : x∈inner l h D) (hy : y∈inner l h D) (hz : z∈inner l h D) :
    aim r x y z ∈ unit := by
  have m : (x+y)/2 ∈ inner l h D := by
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  obtain ⟨u,hu,eq⟩ := same_receipt cell m hz
  have same : aim r x y z=u := by
    rw [aim,div_eq_iff (show 1-r≠0 by linarith [cell.contract])]
    unfold evol at eq; linarith
  exact same ▸ hu

theorem aim_left (r x y z : ℝ) (hr : r<1) :
    evol r x (aim r x y z)=z-length r x y/2 := by
  unfold evol aim length
  rw [mul_div_cancel₀ _ (show 1-r≠0 by linarith)]
  ring

theorem aim_right (r x y z : ℝ) (hr : r<1) :
    evol r y (aim r x y z)=z+length r x y/2 := by
  unfold evol aim length
  rw [mul_div_cancel₀ _ (show 1-r≠0 by linarith)]
  ring

variable {P : Plan w}

theorem late_rows (cell : Field l h D r) (ok : Pass P D r)
    (hx : x∈inner l h D) (hy : y∈inner l h D) (same : P.init x=P.init y)
    (mode : P.buy (P.init x)=false) (hz : z∈inner l h D) :
    let i := P.wait (P.init x) (aim r x y z)
    (close D (P.c1 i) (z-length r x y/2) ∧
      ∀v∈unit,good (P.late i v (evol r (z-length r x y/2) v)) P.c2 D
        (evol r (z-length r x y/2) v)) ∧
    (close D (P.c1 i) (z+length r x y/2) ∧
      ∀v∈unit,good (P.late i v (evol r (z+length r x y/2) v)) P.c2 D
        (evol r (z+length r x y/2) v)) := by
  have base := aim_legal cell hx hy hz
  have a := ok.late x (inner_unit cell hx) mode _ base
  have b := ok.late y (inner_unit cell hy) (same ▸ mode) _ base
  rw [aim_left _ _ _ _ cell.contract] at a
  rw [aim_right _ _ _ _ cell.contract,←same] at b
  exact ⟨a,b⟩

theorem late_old (cell : Field l h D r) (ok : Pass P D r)
    (hx : x∈inner l h D) (hy : y∈inner l h D) (same : P.init x=P.init y)
    (mode : P.buy (P.init x)=false) :
    side P.c1 l h D + length r x y ≤ D := by
  refine (room_bound (c:=P.c1) (l:=l) cell.d cell.openCore (w:=length r x y) ?_).2
  intro v hv
  obtain ⟨a,b⟩ := late_rows cell ok hx hy same mode hv
  exact ⟨_,a.1,b.1⟩

theorem late_cost (cell : Field l h D r) (ok : Pass P D r)
    (hx : x∈inner l h D) (hy : y∈inner l h D) (same : P.init x=P.init y)
    (mode : P.buy (P.init x)=false) (small : Modulus P.late D) :
    side P.c2 l h D + r*(side P.c1 l h D + length r x y) ≤ D := by
  let w1 := fun z => P.wait (P.init x) (aim r x y z)
  have a : ∀z∈inner l h D,close D (P.c1 (w1 z)) z := by
    intro z hz
    obtain ⟨aa,bb⟩ := late_rows cell ok hx hy same mode hz
    exact close_mid aa.1 bb.1
  obtain ⟨i,hi,j,hj,q,span,_⟩ := collision cell w1 a
  have ai := (late_rows cell ok hx hy same mode hi).1
  have bj := (late_rows cell ok hx hy same mode hj).2
  have pair : paired P.c2 D r (i-length r x y/2) (j+length r x y/2) := by
    intro u hu
    have g := ai.2 u hu
    have f := bj.2 u hu
    have ar := bj.1
    unfold w1 at q
    rw [←q] at ar f
    exact overlap g f (small _ _ hu _ _ (same_gap cell (close_gap ar ai.1)))
  have p := paired_cost cell hi hj pair
  unfold side at *
  linarith [mul_le_mul_of_nonneg_left span cell.pos.le]

end Aim


section Early
variable {w : ℕ} {l h D r x y z : ℝ} {P : Plan w}

def row (P : Plan w) (r x y z x' : ℝ) :=
    P.early (P.init x) (aim r x y z) (evol r x' (aim r x y z))

theorem row_pass (cell : Field l h D r) (ok : Pass P D r)
    (hx : x∈inner l h D) (hy : y∈inner l h D) (same : P.init x=P.init y)
    (mode : P.buy (P.init x)=true) (hz : z∈inner l h D) :
    (good (row P r x y z x) P.c1 D (z-length r x y/2) ∧
      ∀v∈unit,good (row P r x y z x) (after P v) D (evol r (z-length r x y/2) v)) ∧
    (good (row P r x y z y) P.c1 D (z+length r x y/2) ∧
      ∀v∈unit,good (row P r x y z y) (after P v) D (evol r (z+length r x y/2) v)) := by
  have base := aim_legal cell hx hy hz
  have a := ok.early x (inner_unit cell hx) mode _ base
  have b := ok.early y (inner_unit cell hy) (same ▸ mode) _ base
  rw [←same] at b
  rw [←aim_left _ _ _ _ cell.contract,←aim_right _ _ _ _ cell.contract]
  exact ⟨a,b⟩

theorem same_row (cell : Field l h D r) (ok : Pass P D r)
    (hx : x∈inner l h D) (hy : y∈inner l h D) (same : P.init x=P.init y)
    (small : x=y ∨ Modulus P.early D) (hz : z∈inner l h D) :
    similar (row P r x y z y) (row P r x y z x) ∧
    similar (row P r x y z x) (row P r x y z y) := by
  rcases small with eq | a
  · subst y
    exact ⟨reflexive _,reflexive _⟩
  have l' := ok.first x (inner_unit cell hx)
  have r' := ok.first y (inner_unit cell hy)
  rw [←same] at r'
  have b := aim_legal cell hx hy hz
  exact ⟨a _ _ b _ _ (same_gap cell (close_gap r' l')),
    a _ _ b _ _ (same_gap cell (close_gap l' r'))⟩

theorem work_from_sensor (cell : Field l h D r) (ok : Pass P D r)
    (hx : x∈inner l h D) (hy : y∈inner l h D) (same : P.init x=P.init y)
    (mode : P.buy (P.init x)=true) (small : x=y ∨ Modulus P.early D) :
    Work P.c1 P.c2 l h D r (length r x y) (fun z => (row P r x y z x).p) := by
  constructor
  · intro t ht
    obtain ⟨l',r'⟩ := row_pass cell ok hx hy same mode ht
    exact midpoint_mass l'.1 r'.1 (same_row cell ok hx hy same small ht).1
  intro i hi j hj _ q qi qj v hv
  have gl := (row_pass cell ok hx hy same mode hi).1.2 v hv
  have gr := (row_pass cell ok hx hy same mode hj).2.2 v hv
  have sim := (same_row cell ok hx hy same small hj).2
  exact ⟨P.finish q v,substantial gl (by linarith),substantial gr (weight sim qj)⟩

theorem early_cost (cell : Field l h D r) (ok : Pass P D r)
    (hx : x∈inner l h D) (hy : y∈inner l h D) (same : P.init x=P.init y)
    (mode : P.buy (P.init x)=true) (small : x=y ∨ Modulus P.early D) :
    side P.c2 l h D + r*length r x y ≤ D ∧
     (r*(side P.c1 l h D + length r x y) + side P.c2 l h D ≤ D ∨
       5*(h-2*D) ≤ D*(bin P.c1 l h).card) := by
  have : Nonempty (Fin w) := ⟨P.init x⟩
  constructor
  · have z : l+D∈inner l h D :=
      left_mem_Icc.mpr (by linarith [cell.openCore])
    obtain ⟨a,b⟩ := row_pass cell ok hx hy same mode z
    have same' := (same_row cell ok hx hy same small z).1
    have pair : paired P.c2 D r (l+D-length r x y/2) (l+D+length r x y/2) := by
      intro v hv
      obtain ⟨q,c,d⟩ := overlap (a.2 v hv) (b.2 v hv) same'
      exact ⟨P.finish q v,c,d⟩
    simpa [side] using paired_cost cell z z pair
  have pos := (one_cut (c:=P.c1) (l:=l) cell.d cell.openCore
      (fun _ hu => (ranges ok (inner_unit cell hu)).1)).1
  exact route_cost cell pos (work_from_sensor cell ok hx hy same mode small)

end Early


section Dual

structure Price (L D n s : ℝ) : Prop where
  count : 0<n
  point : 0<s
  mass : n*s=L
  room : s ≤ D

variable {L D n m p s t u r : ℝ}

theorem slot_price (a : Price L D n s) : L ≤ D*n := by
  linarith [mul_le_mul_of_nonneg_left a.room a.count.le,a.mass]

theorem schwarz (a : Price L D n s) (b : Price L D m t) (v : ℝ) :
    (1+v)^2*L ≤ (n+v^2*m)*(s+t) := by
  have nv := a.count
  have mv := b.count
  have hl := mul_pos nv a.point
  rw [a.mass] at hl
  apply (mul_le_mul_iff_right₀ (mul_pos nv mv)).mp
  have ea : s=L/n := by rw [eq_div_iff nv.ne']; linarith [a.mass]
  have eb : t=L/m := by rw [eq_div_iff mv.ne']; linarith [b.mass]
  rw [ea,eb]
  have step : n*m*((n+v^2*m)*(L/n+L/m)) - n*m*((1+v)^2*L) =
      L*(n-v*m)^2 := by field_simp; ring
  linarith [mul_nonneg hl.le (sq_nonneg (n-v*m))]

theorem weighted (a : Price L D n s) (b : Price L D m t) (v : ℝ)
    (hr : 0≤r) (rel : r*(s+t)≤D) :
    r*(1+v)^2*L ≤ D*(n+v^2*m) := by
  have mult := mul_le_mul_of_nonneg_left (schwarz a b v) hr
  have den : 0≤n+v^2*m := add_nonneg a.count.le (mul_nonneg (sq_nonneg _) b.count.le)
  linarith [mul_le_mul_of_nonneg_right rel den]

theorem all_three (a : Price L D n s) (b : Price L D m t) (c : Price L D p u)
    (hr : 0≤r) (rel : r*(s+t+u)≤D) :
    9*r*L ≤ D*(n+m+p) := by
  have y : 9*L≤(n+m+p)*(s+t+u) := by
    linarith [schwarz a b 1,schwarz b c 1,schwarz a c 1,a.mass,b.mass,c.mass]
  have den := add_pos (add_pos a.count b.count) c.count
  linarith [mul_le_mul_of_nonneg_left y hr,mul_le_mul_of_nonneg_right rel den.le]

theorem two_duals (a : Price L D n s) (b : Price L D m t)
    (hL : 0<L) (hr : 0≤r) (limit : r≤1)
    (rel : r*(s+t)≤D ∨ 5*L≤D*m) :
    4*r*L≤D*(n+m) ∧ (3+2*Real.sqrt 2)*r*L≤D*(n+2*m) := by
  have rt := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  rcases rel with g|g
  · have eq : (1+Real.sqrt 2)^2=3+2*Real.sqrt 2 := by linarith
    have z := weighted a b (Real.sqrt 2) hr g
    rw [eq,rt] at z
    constructor
    · linarith [weighted a b 1 hr g]
    linarith
  have root : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have rl : r*L ≤ L := mul_le_of_le_one_left hL.le limit
  constructor
  · linarith [(slot_price a)]
  linarith [(slot_price a),mul_le_mul_of_nonneg_right root (mul_nonneg hr hL.le)]

theorem weak_dual (a : Price L D n s) (b : Price L D m t) (c : Price L D p u)
    (hL : 0<L) (hi : r^2≤1)
    (rel : r^2*(s+t+u)≤D ∨ (r^2*(s+u)≤D ∧ 5*L≤D*m)) :
    9*r^2*L≤D*(n+m+p) := by
  rcases rel with aa|⟨aa,bb⟩
  · exact all_three a b c (sq_nonneg r) aa
  linarith [weighted a c 1 (sq_nonneg r) aa,mul_le_of_le_one_left hL.le hi]

end Dual


section Cells
variable {w : ℕ} {l h D r : ℝ} {P : Plan w}

def count (c : Fin w→ℝ) (l h : ℝ) := ((bin c l h).card:ℝ)
def online (r : ℝ) := (1+(3+2*Real.sqrt 2)*r)/4

theorem cost_of_range (cell : Field l h D r) {c : Fin w→ℝ}
    (ran : ∀x∈inner l h D,∃i,close D (c i) x) :
    Price (h-2*D) D (count c l h) (side c l h D) := by
  obtain ⟨a,b⟩ := one_cut cell.d cell.openCore ran
  have hp : 0<((bin c l h).card:ℝ) := by exact_mod_cast a
  exact ⟨hp,div_pos (by linarith [cell.openCore]) hp,mul_div_cancel₀ _ hp.ne',b⟩

theorem charges (cell : Field l h D r) (ok : Pass P D r) :
    Price (h-2*D) D (count P.c0 l h) (side P.c0 l h D) ∧
    Price (h-2*D) D (count P.c1 l h) (side P.c1 l h D) ∧
    Price (h-2*D) D (count P.c2 l h) (side P.c2 l h D) :=
  ⟨cost_of_range cell (fun _ hx => ⟨_,ok.first _ (inner_unit cell hx)⟩),
   cost_of_range cell (fun _ hx => (ranges ok (inner_unit cell hx)).1),
   cost_of_range cell (fun _ hx => (ranges ok (inner_unit cell hx)).2)⟩

theorem cell_price (cell : Field l h D r) (ok : Pass P D r) :
    4*online r*(h-2*D) ≤ D*(count P.c0 l h+2*count P.c1 l h+count P.c2 l h) ∧
    ((∀i,P.buy i=true) → 4*r*(h-2*D)≤D*(count P.c1 l h+count P.c2 l h)) ∧
    ((∀i,P.buy i=false) → 4*r*(h-2*D)≤D*(count P.c0 l h+count P.c1 l h)) := by
  obtain ⟨a,b,c⟩ := charges cell ok
  have L : 0<h-2*D := by linarith [cell.openCore]
  obtain ⟨x,hx,y,hy,same,g,_⟩ :=
    collision cell P.init (fun _ hy => ok.first _ (inner_unit cell hy))
  cases mode : P.buy (P.init x) with
  | false =>
    have u := late_old cell ok hx hy same mode
    unfold length at u
    have t : r*(side P.c0 l h D+side P.c1 l h D)≤D := by
      linarith [mul_le_mul_of_nonneg_left g cell.pos.le,
        mul_le_of_le_one_left b.point.le cell.contract.le]
    have p := two_duals a b L cell.pos.le cell.contract.le (Or.inl t)
    refine ⟨?_,fun all => ?_,fun _ => p.1⟩
    · unfold online
      linarith [p.2,(slot_price c)]
    simp [all] at mode
  | true =>
    have u := (early_cost cell ok hx hx rfl mode (Or.inl rfl)).2
    have v : r*(side P.c2 l h D+side P.c1 l h D)≤D ∨
        5*(h-2*D) ≤ D*count P.c1 l h := by
      rcases u with u|u
      · left
        unfold length at u
        linarith [mul_le_of_le_one_left c.point.le cell.contract.le]
      exact Or.inr u
    have p := two_duals c b L cell.pos.le cell.contract.le v
    refine ⟨?_,fun _ => ?_,fun all => ?_⟩
    · unfold online
      linarith [p.2,(slot_price a)]
    · linarith [p.1]
    simp [all] at mode

theorem low_information (cell : Field l h D r) (ok : Pass P D r)
    (left : Modulus P.early D) (right : Modulus P.late D) :
    9*r^2*(h-2*D) ≤ D*(count P.c0 l h+count P.c1 l h+count P.c2 l h) := by
  obtain ⟨a,b,c⟩ := charges cell ok
  have L : 0<h-2*D := by linarith [cell.openCore]
  have rr : r^2≤r := by nlinarith [cell.pos,cell.contract]
  have lim := rr.trans cell.contract.le
  obtain ⟨x,hx,y,hy,same,g,_⟩ :=
    collision cell P.init (fun _ hy => ok.first _ (inner_unit cell hy))
  have g' := mul_le_mul_of_nonneg_left g (sq_nonneg r)
  have bv := mul_le_mul_of_nonneg_right rr b.point.le
  have cv := mul_le_of_le_one_left c.point.le lim
  apply weak_dual a b c L lim
  cases mode : P.buy (P.init x) with
  | false =>
    have z := late_cost cell ok hx hy same mode right
    unfold length at z
    left; linarith
  | true =>
    obtain ⟨low,price⟩ := early_cost cell ok hx hy same mode (Or.inr left)
    unfold length at low price
    rcases price with u|u
    · left; linarith
    exact Or.inr ⟨by linarith,u⟩

end Cells


section Total
variable {N w : ℕ} {h a r D : ℝ} {P : Plan w}

def basepoint (a h : ℝ) (i : Fin N) := (a+(i.val:ℝ))*h

theorem zones (hp : 0<h) (_ha : 0≤a)
    (norm : ((N:ℝ)+2*a)*h=1)
    (hr : 0<r) (hs : r<1) (mix : r≤a*(1-r)) (pd : 0<D)
    (fit : 2*D<h) (i : Fin N) : Field (basepoint a h i) h D r := by
  have mid : a*h ≤ basepoint a h i := by
    unfold basepoint; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hp.le]
  have ri : a*h ≤ 1-basepoint a h i-h := by
    have k : (i.val:ℝ)+1≤N := by exact_mod_cast i.isLt
    unfold basepoint; linarith [mul_le_mul_of_nonneg_right k hp.le]
  have t : 0≤1-r := by linarith
  have g := mul_le_mul_of_nonneg_right mix hp.le
  exact ⟨pd,fit,hr,hs,by linarith [mul_le_mul_of_nonneg_left mid t],
    by linarith [mul_le_mul_of_nonneg_left ri t]⟩

theorem separate (hp : 0<h) {i j:Fin N} (lt:i<j) :
    basepoint a h i+h≤basepoint a h j := by
  have k : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1≤j.val from lt)
  unfold basepoint; linarith [mul_le_mul_of_nonneg_right k hp.le]

theorem count_all (a : ℝ) (hp : 0<h) (c:Fin w→ℝ) :
    (∑ i:Fin N,count c (basepoint a h i) h) ≤ (w:ℝ) := by
  let B := fun i:Fin N => bin c (basepoint a h i) h
  have dis : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint B := by
    intro i _ j _ neq
    refine Finset.disjoint_left.mpr ?_
    intro q qi qj
    have x := (mem_filter.mp qi).2
    have y := (mem_filter.mp qj).2
    rcases lt_or_gt_of_ne neq with u|u
    · linarith [x.2,y.1,separate (a:=a) hp u]
    linarith [y.2,x.1,separate (a:=a) hp u]
  have sum : ∑i:Fin N,(B i).card≤w := by
    rw [←Finset.card_biUnion dis]
    simpa using Finset.card_le_univ (Finset.univ.biUnion B)
  unfold count
  exact_mod_cast sum

def lower (w N : ℕ) (h D C : ℝ) := N*(h-2*D)*C ≤ D*w

theorem assemble (N : ℕ) {a h D r C u v z : ℝ} (c0 c1 c2 : Fin w→ℝ)
    (hp : 0<h) (ha : 0≤a) (norm : ((N:ℝ)+2*a)*h=1)
    (hr : 0<r) (hs : r<1) (mix : r≤a*(1-r)) (pd : 0<D)
    (hu : 0≤u) (hv : 0≤v) (hz : 0≤z) (hc : 0≤C) (sum : 0<u+v+z)
    (local_cost : ∀l, Field l h D r →
      (u+v+z)*(h-2*D)*C ≤ D*(u*count c0 l h+v*count c1 l h+z*count c2 l h)) :
    lower w N h D C := by
  unfold lower
  by_cases fit : 2*D<h
  · have pass := fun i:Fin N => local_cost _ (zones hp ha norm hr hs mix pd fit i)
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pass i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
      ←Finset.mul_sum,←Finset.mul_sum] at s
    have p0 := mul_le_mul_of_nonneg_left (count_all (N:=N) a hp c0) hu
    have p1 := mul_le_mul_of_nonneg_left (count_all (N:=N) a hp c1) hv
    have p2 := mul_le_mul_of_nonneg_left (count_all (N:=N) a hp c2) hz
    apply (mul_le_mul_iff_right₀ sum).mp
    linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add p0 p1) p2) pd.le]
  have small : h-2*D≤0 := by linarith
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) small) hc).trans (by positivity)

theorem joint_lower (hp : 0<h) (ha : 0≤a) (norm : ((N:ℝ)+2*a)*h=1)
    (hr : 0<r) (hs : r<1) (mix : r≤a*(1-r)) (pd : 0<D)
    (ok : Pass P D r) :
    lower w N h D (online r) ∧
    ((∀i,P.buy i=true) → lower w N h D (2*r)) ∧
    ((∀i,P.buy i=false) → lower w N h D (2*r)) ∧
    (Modulus P.early D → Modulus P.late D → lower w N h D (3*r^2)) := by
  have oc : 0≤online r := by unfold online; positivity
  refine ⟨?_,?_,?_,?_⟩
  · refine assemble N (u:=1) (v:=2) (z:=1) P.c0 P.c1 P.c2 hp ha norm hr hs mix pd
      (by norm_num) (by norm_num) (by norm_num) oc (by norm_num) ?_
    intro l g
    linarith [(cell_price g ok).1]
  · intro mode
    refine assemble N (u:=0) (v:=1) (z:=1) P.c0 P.c1 P.c2 hp ha norm hr hs mix pd
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num) ?_
    intro l g
    linarith [(cell_price g ok).2.1 mode]
  · intro mode
    refine assemble N (u:=1) (v:=1) (z:=0) P.c0 P.c1 P.c2 hp ha norm hr hs mix pd
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num) ?_
    intro l g
    linarith [(cell_price g ok).2.2 mode]
  intro f g
  refine assemble N (u:=1) (v:=1) (z:=1) P.c0 P.c1 P.c2 hp ha norm hr hs mix pd
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num) ?_
  intro l b
  linarith [low_information b ok f g]

end Total


section Grid
variable {n w : ℕ}
-- Unit interval primitives (digit, centre, centre_box, digit_box, rounded)
-- are copied from Repair.lean at e77ae5bbccf2a42dfe7734ee2cc68b18cba0e654.
def digit (hn : 0<n) (x : ℝ) : Fin n :=
  if h : ⌊(n:ℝ)*x⌋₊<n then ⟨_,h⟩ else ⟨n-1,Nat.sub_lt hn (by decide)⟩

def centre (i : Fin n) := ((i.val:ℝ)+1/2)/n

theorem centre_box (i : Fin n) : centre i∈Icc (0:ℝ) 1 := by
  have v : (i.val:ℝ)+1≤n := by exact_mod_cast i.isLt
  have w : 0<(n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  exact ⟨by unfold centre; positivity,(div_le_iff₀ w).mpr (by linarith)⟩

theorem digit_box (hn : 0<n) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    ((digit hn x).val:ℝ) ≤ n*x ∧ (n:ℝ)*x ≤ ((digit hn x).val:ℝ)+1 := by
  have hn' : 0≤(n:ℝ) := Nat.cast_nonneg n
  have h := mul_nonneg hn' hx.1
  have up : (n:ℝ)*x≤n := by linarith [mul_le_mul_of_nonneg_left hx.2 hn']
  unfold digit
  split_ifs with v
  · exact ⟨Nat.floor_le h,(Nat.lt_floor_add_one _).le⟩
  · have g : (n:ℝ)≤n*x := le_of_not_gt (mt (Nat.floor_lt h).mpr v)
    change ((n-1:ℕ):ℝ)≤n*x ∧ (n:ℝ)*x≤((n-1:ℕ):ℝ)+1
    rw [Nat.cast_sub hn,Nat.cast_one]
    constructor <;> linarith

theorem rounded (hn : 0<n) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |x-centre (digit hn x)| ≤ (1/(n:ℝ))/2 := by
  have h : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨lo,hi⟩ := digit_box hn hx
  unfold centre
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith


theorem evol_inside {r x u : ℝ} (hr : r∈unit) (hx : x∈unit) (hu : u∈unit) :
    evol r x u∈unit := by
  have b : 0≤1-r := by linarith [hr.2]
  constructor
  · exact add_nonneg (mul_nonneg hr.1 hx.1) (mul_nonneg b hu.1)
  unfold evol
  linarith [mul_le_mul_of_nonneg_left hx.2 hr.1,mul_le_mul_of_nonneg_left hu.2 b]

theorem evol_length (r x y u : ℝ) (hr : 0≤r) :
    |evol r x u-evol r y u|=r*|x-y| := by
  rw [show evol r x u-evol r y u=r*(x-y) by unfold evol; ring,
    abs_mul,abs_of_nonneg hr]

theorem old_grid_gap {i j:Fin n} (lt : i<j) :
    1/(n:ℝ)≤centre j-centre i := by
  have p : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have q : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1≤j.val from lt)
  unfold centre; field_simp; linarith

def relay (hw : 0<w) (r u : ℝ) (i : Fin n) :=
  digit hw (evol r (centre i) u)

theorem relay_step {r u : ℝ} (hr : r∈unit) (hu : u∈unit)
    (hw : 0<w) (gap : (n:ℝ)<r*w) (i j:Fin n) (lt : i<j) :
    relay hw r u i≠relay hw r u j := by
  have p : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have z : 0<(w:ℝ) := by exact_mod_cast hw
  have span : 1/(w:ℝ)<r*(1/(n:ℝ)) := by field_simp; linarith
  have target := span.trans_le (mul_le_mul_of_nonneg_left (old_grid_gap lt) hr.1)
  have lo := (digit_box hw (evol_inside hr (centre_box i) hu)).1
  have hi := (digit_box hw (evol_inside hr (centre_box j) hu)).2
  intro same
  unfold relay at same
  rw [same] at lo
  have enlarged := mul_lt_mul_of_pos_left target z
  rw [mul_one_div_cancel z.ne'] at enlarged
  unfold evol at lo hi
  linarith

theorem relay_injective {r u : ℝ} (hr : r∈unit) (hu : u∈unit)
    (hw : 0<w) (gap : (n:ℝ)<r*w) :
    Function.Injective (relay (n:=n) hw r u) := by
  intro i j eq
  rcases lt_trichotomy i j with g|g|g
  · exact False.elim (relay_step hr hu hw gap _ _ g eq)
  · exact g
  exact False.elim (relay_step hr hu hw gap _ _ g eq.symm)

def lookupOld (hw : 0<w) (hn : 0<n) (r u : ℝ) (q:Fin w) : Fin n :=
  if f : ∃ i:Fin n,relay hw r u i=q then Classical.choose f else ⟨0,hn⟩

theorem restored {r u : ℝ} (hr : r∈unit) (hu : u∈unit)
    (hw : 0<w) (hn : 0<n) (gap : (n:ℝ)<r*w) (i : Fin n) :
    lookupOld hw hn r u (relay hw r u i)=i := by
  have f : ∃ j:Fin n,relay hw r u j=relay hw r u i := ⟨i,rfl⟩
  rw [lookupOld,dite_eq_left f]
  exact relay_injective hr hu hw gap (Classical.choose_spec f)

def replay (hw : 0<w) (hn:0<n) (r u v : ℝ) (q : Fin w) :=
  digit hw (evol r (evol r (centre (lookupOld hw hn r u q)) u) v)

theorem replay_bound {r x u v : ℝ} (hr : r∈unit) (hx : x∈unit)
    (hu : u∈unit) (hv : v∈unit)
    (hw : 0<w) (hn : 0<n) (gap : (n:ℝ)<r*w) :
    let q := relay hw r u (digit hn x)
    |evol r x u-centre q| ≤ (r*(1/(n:ℝ))+1/(w:ℝ))/2 ∧
    |evol r (evol r x u) v-centre (replay hw hn r u v q)| ≤
      (r^2*(1/(n:ℝ))+1/(w:ℝ))/2 := by
  let a := centre (digit hn x)
  have one := evol_inside hr (centre_box (digit hn x)) hu
  have two := evol_inside hr one hv
  have s := rounded hn hx
  constructor
  · apply (abs_sub_le (evol r x u) (evol r a u) _).trans
    rw [evol_length _ _ _ _ hr.1]
    unfold relay a
    linarith [mul_le_mul_of_nonneg_left s hr.1,rounded hw one]
  rw [replay,restored hr hu hw hn gap]
  apply (abs_sub_le _ (evol r (evol r a u) v) _).trans
  rw [evol_length _ _ _ _ hr.1,evol_length _ _ _ _ hr.1]
  unfold a
  linarith [mul_le_mul_of_nonneg_left s (sq_nonneg r),rounded hw two]

end Grid


section Upper
variable {n : ℕ}

def clip (a b x : ℝ) := max a (min x b)
def estimate (hn : 0<n) (a L x : ℝ) :=
  a+L*centre (digit hn ((clip a (a+L) x - a)/L))

theorem zone_clip {a b x y : ℝ} (hx : x∈Icc a b) :
    clip a b y ∈ Icc a b ∧ |x - clip a b y| ≤ |x-y| := by
  unfold clip
  constructor
  · exact ⟨le_max_left _ _,max_le (hx.1.trans hx.2) (min_le_right _ _)⟩
  rcases le_total y a with t|t
  · rw [max_eq_left ((min_le_left y b).trans t),abs_of_nonneg (sub_nonneg.mpr hx.1),
      abs_of_nonneg (sub_nonneg.mpr (t.trans hx.1))]
    linarith
  rcases le_total y b with u|u
  · rw [min_eq_left u,max_eq_right t]
  rw [min_eq_right u,max_eq_right (hx.1.trans hx.2),abs_of_nonpos (sub_nonpos.mpr hx.2),
    abs_of_nonpos (sub_nonpos.mpr (hx.2.trans u))]
  linarith

theorem estimate_error {a L x y : ℝ} (hn : 0<n) (hl : 0<L) (hx : x∈Icc a (a+L)) :
    |x-estimate hn a L y| ≤ |x-y| + (L/n)/2 := by
  obtain ⟨i,dist⟩ := zone_clip (y:=y) hx
  have f : (clip a (a+L) y - a)/L∈Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr i.1) hl.le,(div_le_iff₀ hl).mpr (by linarith [i.2])⟩
  apply (abs_sub_le x (clip a (a+L) y) _).trans
  apply add_le_add dist
  have w := mul_le_mul_of_nonneg_left (rounded hn f) hl.le
  have v : ∀ t:ℝ, L*|t|=|L*t| := fun t => by rw [abs_mul,abs_of_pos hl]
  rw [v] at w
  rw [mul_sub,mul_div_cancel₀ _ hl.ne'] at w
  unfold estimate
  convert w using 2 <;> ring

theorem renewal {a L x y z u r E : ℝ} (hn : 0<n) (hl : 0<L)
    (hr : 0≤r) (hx : x∈Icc a (a+L)) (dyn : x=evol r y u) (bound : |y-z|≤E) :
    |x-estimate hn a L (evol r z u)| ≤ r*E + (L/n)/2 := by
  apply (estimate_error hn hl hx).trans
  exact add_le_add (by
    rw [dyn,evol_length _ _ _ _ hr]
    exact mul_le_mul_of_nonneg_left bound hr) le_rfl

def alpha := 1-Real.sqrt 2/2

theorem shares : 0<alpha ∧ alpha<1/2 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have t := Real.sqrt_nonneg 2
  unfold alpha; constructor <;> nlinarith

theorem price_peak :
    (1/2)/alpha = online 1 ∧ 1+(1/2)/(1-alpha) = online 1 := by
  obtain ⟨a,b⟩ := shares
  rw [div_eq_iff a.ne',←eq_sub_iff_add_eq',div_eq_iff (show 1-alpha≠0 by linarith)]
  unfold online alpha
  constructor <;> linarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]

theorem strict_gain : 1<online 1 ∧ online 1<2 := by
  have t := shares
  have h := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  unfold online
  unfold alpha at t
  constructor <;> nlinarith [t.1,t.2]

end Upper


section TwoNames
variable {A B Y Z R : Type}
-- Unreachable old names may be normalized to inactive. A,B include ordinary
-- input, Y,Z fresh values. The functions ignore the extra argument when off.
theorem small_policy
    (first second : Fin 2 → Bool)
    (f : Fin 2 → A → Y → Fin 2) (g : Fin 2 → B → Z → R)
    (before : ∀i,first i=false → ∀u y y', f i u y=f i u y')
    (afterwards : ∀j,second j=false → ∀v z z',g j v z=g j v z')
    (budget : ∀i,first i=true → ∀u y,second (f i u y)=false) :
    (∀i u y y',f i u y=f i u y') ∨ (∀j v z z',g j v z=g j v z') := by
  by_cases uses : ∃ j, second j=true
  · obtain ⟨j,hj⟩ := uses
    left
    intro i u y y'
    cases hh : first i with
    | false => exact before i hh u y y'
    | true =>
      have a : f i u y≠j := fun eq => by
        have h := budget i hh u y
        rw [eq,hj] at h
        contradiction
      have b : f i u y'≠j := fun eq => by
        have h := budget i hh u y'
        rw [eq,hj] at h
        contradiction
      omega
  right
  intro j
  apply afterwards j
  cases h : second j with
  | false => rfl
  | true => exact False.elim (uses ⟨j,h⟩)

end TwoNames

section Archive
variable {w k : ℕ} {l h D r : ℝ}

theorem tag_collision (hk : 0<k) {c:Fin w→ℝ} (cell : Field l h D r) (write : ℝ→Fin w × Fin k)
    (legal : ∀u∈inner l h D,close D (c (write u).1) u) :
    ∃x∈inner l h D,∃y∈inner l h D,write x=write y ∧ side c l h D≤k*(y-x) ∧ x<y := by
  let n := (bin c l h).card*k
  have pn : 0<(n:ℝ) := by
    exact_mod_cast Nat.mul_pos (one_cut (l:=l) (c:=c) cell.d cell.openCore
      (fun u hu => ⟨_,legal _ hu⟩)).1 hk
  let s := (h-2*D)/(n:ℝ)
  let X := fun i:Fin (n+1) => l+D+i.val*s
  have sr : 0<s := div_pos (by linarith [cell.openCore]) pn
  have eq : n*s=h-2*D := mul_div_cancel₀ _ pn.ne'
  have xi : ∀ i:Fin (n+1), X i∈inner l h D := by
    intro i
    have z : (i.val:ℝ)≤n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    unfold X
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) sr.le]
    linarith [mul_le_mul_of_nonneg_right z sr.le]
  by_contra none
  have no : ∀i j:Fin (n+1), write (X i) = write (X j) → i<j → False := by
    intro i j same ij
    have z : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1≤j.val from ij)
    have len : s ≤ X j-X i := by
      unfold X; linarith [mul_le_mul_of_nonneg_right z sr.le]
    have hK : 0<(k:ℝ) := by exact_mod_cast hk
    have e : side c l h D=k*s := by
      unfold side s n
      rw [Nat.cast_mul, div_mul_eq_div_div, mul_div_cancel₀ _ hK.ne']
    exact none ⟨_,xi i,_,xi j,same,e.le.trans (mul_le_mul_of_nonneg_left len hK.le),by linarith⟩
  have f : (Finset.univ:Finset (Fin (n+1))).card ≤ ((bin c l h) ×ˢ (Finset.univ:Finset (Fin k))).card := by
    refine Finset.card_le_card_of_injOn (fun i => write (X i)) ?_ ?_
    · exact fun i _ => mem_product.mpr ⟨close_bin cell.d (xi i) (legal _ (xi i)),mem_univ _⟩
    intro i _ j _ a
    exact le_antisymm (le_of_not_gt (no _ _ a.symm)) (le_of_not_gt (no _ _ a))
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_product,Finset.card_univ,Fintype.card_fin] at f
  exact (Nat.not_succ_le_self n) f


structure Recorder (w k : ℕ) where
  initial : ℝ→Fin w
  middle : Fin w→ℝ→Fin w × Fin k
  final : Fin w × Fin k→ℝ→Fin w
  c0 : Fin w→ℝ
  c1 : Fin w→ℝ
  c2 : Fin w→ℝ

structure Sound (A : Recorder w k) (D r : ℝ) : Prop where
  start : ∀x∈unit,close D (A.c0 (A.initial x)) x
  body : ∀x∈unit,∀u∈unit,
    let j := A.middle (A.initial x) u
    close D (A.c1 j.1) (evol r x u) ∧
      ∀v∈unit,close D (A.c2 (A.final j v)) (evol r (evol r x u) v)

variable {A : Recorder w k}

theorem archive_cell (hk : 0<k) (cell : Field l h D r) (acc : Sound A D r) :
    r^2*side A.c0 l h D + (r/k)*side A.c1 l h D + side A.c2 l h D ≤ D := by
  obtain ⟨x,hx,y,hy,same,span,_⟩ :=
    collision cell A.initial (fun i hi => acc.start _ (inner_unit cell hi))
  let j := fun z => A.middle (A.initial x) (aim r x y z)
  let b := length r x y
  have on : ∀z∈inner l h D,
      (close D (A.c1 (j z).1) (z-b/2) ∧
        ∀v∈unit,close D (A.c2 (A.final (j z) v)) (evol r (z-b/2) v)) ∧
      (close D (A.c1 (j z).1) (z+b/2) ∧
        ∀v∈unit,close D (A.c2 (A.final (j z) v)) (evol r (z+b/2) v)) := by
    intro z hz
    have ok := aim_legal cell hx hy hz
    have l' := acc.body x (inner_unit cell hx) _ ok
    have r' := acc.body y (inner_unit cell hy) _ ok
    dsimp only at l' r'
    rw [aim_left _ _ _ _ cell.contract] at l'
    rw [aim_right _ _ _ _ cell.contract,←same] at r'
    exact ⟨l',r'⟩
  obtain ⟨p,hp,q,hq,eq,sg,_⟩ := tag_collision hk cell j (fun z hz =>
    close_mid (on z hz).1.1 (on z hz).2.1)
  have both : paired A.c2 D r (p-b/2) (q+b/2) := by
    intro v hv
    refine ⟨A.final (j p) v,(on p hp).1.2 v hv,?_⟩
    rw [eq]
    exact (on q hq).2.2 v hv
  have cost := paired_cost cell hp hq both
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have mid := mul_le_mul_of_nonneg_left sg (div_pos cell.pos kp).le
  rw [←mul_assoc,div_mul_cancel₀ _ kp.ne'] at mid
  unfold side b length at *
  linarith [mul_le_mul_of_nonneg_left span (sq_nonneg r)]

theorem archive_charges (cell : Field l h D r) (acc : Sound A D r) :
    Price (h-2*D) D (count A.c0 l h) (side A.c0 l h D) ∧
    Price (h-2*D) D (count A.c1 l h) (side A.c1 l h D) ∧
    Price (h-2*D) D (count A.c2 l h) (side A.c2 l h D) := by
  refine ⟨cost_of_range cell (fun _ hx => ⟨_,acc.start _ (inner_unit cell hx)⟩),
     cost_of_range cell ?_,cost_of_range cell ?_⟩
  · intro z hz
    have i := inner_unit cell hz
    have e := (acc.body z i z i).1
    rw [flat] at e
    exact ⟨_,e⟩
  intro z hz
  have i := inner_unit cell hz
  have e := (acc.body z i z i).2 z i
  rw [flat,flat] at e
  exact ⟨_,e⟩

theorem tangent {L n s : ℝ} (p : Price L D n s) (t : ℝ) :
    2*t*L≤s+t^2*L*n := by
  rw [←p.mass]
  linarith [mul_nonneg p.point.le (sq_nonneg (1-t*n))]

theorem archive_local (hk : 0<k) (cell : Field l h D r) (acc : Sound A D r)
    (t : ℝ) :
    (r^2+r/k+1)*(2*t*(h-2*D)) ≤ D + t^2*(h-2*D)*
    (r^2*count A.c0 l h+r/k*count A.c1 l h+count A.c2 l h) := by
  obtain ⟨a,b,c⟩ := archive_charges cell acc
  have R := div_nonneg cell.pos.le (Nat.cast_nonneg (α:=ℝ) k)
  linarith [archive_cell hk cell acc, mul_le_mul_of_nonneg_left (tangent a t) (sq_nonneg r),
    mul_le_mul_of_nonneg_left (tangent b t) R,tangent c t]


theorem archive_lower {N : ℕ} {a : ℝ} (n : 0<N) (hk : 0<k)
    (hp : 0<h) (ha : 0≤a) (norm : ((N:ℝ)+2*a)*h=1)
    (hr : 0<r) (hs : r<1) (mix : r≤a*(1-r)) (pd : 0<D) (acc : Sound A D r) :
    lower w N h D (r^2+r/k+1) := by
  unfold lower
  by_cases fit : 2*D<h
  · have wp : 0<(w:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (A.initial 0).isLt
    have np : 0<(N:ℝ) := by exact_mod_cast n
    let t := (N:ℝ)/w
    have tw : t*w=N := div_mul_cancel₀ _ wp.ne'
    have cost := fun i:Fin N => archive_local hk (zones hp ha norm hr hs mix pd fit i) acc t
    have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cost i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ←Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ←Finset.mul_sum, ←Finset.mul_sum] at all
    let C := r^2+r/k+1
    let L := h-2*D
    have b0 := mul_le_mul_of_nonneg_left (count_all (N:=N) a hp A.c0) (sq_nonneg r)
    have b1 := mul_le_mul_of_nonneg_left (count_all (N:=N) a hp A.c1)
      (div_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) k))
    have b2 := count_all (N:=N) a hp A.c2
    have bound := add_le_add (add_le_add b0 b1) b2
    have totalBound := all.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left bound (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr fit.le))))
    have f : (N:ℝ)*(t*L*C) ≤ N*D := by
      unfold L C
      linear_combination totalBound + t*(h-2*D)*(r^2+r/k+1)*tw
    have s := mul_le_mul_of_nonneg_right ((mul_le_mul_iff_right₀ np).mp f) wp.le
    unfold L C at s
    linear_combination s - (h-2*D)*(r^2+r/k+1)*tw
  have nl : h-2*D≤0 := by linarith
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) nl) (by positivity)).trans (by positivity)

end Archive

section Phase
variable {n k w : ℕ} {s r x u v : ℝ}

def drift (s r u : ℝ) := 1/2+(1-r)*u/s
def fractionOf (s r u : ℝ) := drift s r u - ⌊drift s r u⌋₊
def phaseAddress (s r u : ℝ) (i : Fin n) : ℕ := i.val + ⌊drift s r u⌋₊
def memo (hk : 0<k) (s r u : ℝ) := digit hk (fractionOf s r u)
def reconstruct (s : ℝ) (a : ℕ) (code : Fin k) := s*(a+centre code)

theorem fractional (hr : r∈unit) (hs : 0<s) (hu : u∈unit) :
    fractionOf s r u ∈ unit := by
  have q : 0≤drift s r u := add_nonneg (by norm_num)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) hu.1) hs.le)
  unfold fractionOf
  exact ⟨sub_nonneg.mpr (Nat.floor_le q),by linarith [Nat.lt_floor_add_one (drift s r u)]⟩

theorem decomposition (eq : s=r/n) (hs : 0<s) (i : Fin n) :
    evol r (centre i) u=s*((phaseAddress s r u i:ℝ)+fractionOf s r u) := by
  have scale : r*centre i=s*(i.val+1/2) := by rw [eq]; unfold centre; ring
  unfold evol
  rw [scale]
  unfold phaseAddress fractionOf drift
  rw [Nat.cast_add]
  linear_combination - mul_div_cancel₀ ((1-r)*u) hs.ne'

theorem address_fits (eq : s=r/n) (hs : 0<s) (hr : r∈unit)
    (hu : u∈unit) (range : 1<s*w) (i : Fin n) : phaseAddress s r u i < w := by
  have top := (evol_inside hr (centre_box i) hu).2
  rw [decomposition eq hs] at top
  have low := mul_nonneg hs.le (fractional hr hs hu).1
  by_contra bad
  have f : (w:ℝ)≤phaseAddress s r u i := by exact_mod_cast le_of_not_gt bad
  linarith [mul_le_mul_of_nonneg_left f hs.le]

theorem phase_error (eq : s=r/n) (hs : 0<s) (hr : r∈unit)
    (hu : u∈unit) (i : Fin n) (hk : 0<k) :
    |evol r (centre i) u-reconstruct s (phaseAddress s r u i) (memo hk s r u)| ≤
     s*(1/(k:ℝ))/2 := by
  rw [decomposition eq hs]
  unfold reconstruct memo
  rw [←mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (rounded hk (fractional hr hs hu)) hs.le).trans
    (by ring_nf; exact le_rfl)

theorem visible_error (eq : s=r/n) (hs : 0<s) (hr : r∈unit)
    (hu : u∈unit) (i : Fin n) :
    |evol r (centre i) u-s*((phaseAddress s r u i:ℝ)+1/2)| ≤ s/2 := by
  rw [decomposition eq hs,←mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos hs]
  have f := fractional hr hs hu
  have fr : |fractionOf s r u-1/2|≤1/2 := abs_le.mpr
    ⟨by linarith [f.1],by linarith [f.2]⟩
  linarith [mul_le_mul_of_nonneg_left fr hs.le]

theorem phase_bound (eq : s=r/n) (hs : 0<s) (hr : r∈unit)
    (hx : x∈unit) (hu : u∈unit) (hv : v∈unit)
    (range : 1<s*w) (hw : 0<w) (hn : 0<n) (hk : 0<k) :
    let i := digit hn x
    let a := phaseAddress s r u i
    let b := reconstruct s a (memo hk s r u)
    a < w ∧ |evol r x u-s*((a:ℝ)+1/2)|≤ (r*(1/(n:ℝ))+s)/2 ∧
      |evol r (evol r x u) v-estimate hw 0 1 (evol r b v)|≤
        (r^2*(1/(n:ℝ))+r*s*(1/(k:ℝ))+1/(w:ℝ))/2 := by
  let i := digit hn x
  let a := phaseAddress s r u i
  let b := reconstruct s a (memo hk s r u)
  have err : |evol r x u-evol r (centre i) u| ≤ r*(1/(n:ℝ)/2) := by
    rw [evol_length _ _ _ _ hr.1]
    exact mul_le_mul_of_nonneg_left (rounded hn hx) hr.1
  refine ⟨address_fits eq hs hr hu range i,?_,?_⟩
  · apply (abs_sub_le _ (evol r (centre i) u) _).trans
    linarith [visible_error eq hs hr hu i]
  have tot : |evol r x u-b|≤r*(1/(n:ℝ)/2)+s*(1/(k:ℝ))/2 :=
    (abs_sub_le _ (evol r (centre i) u) _).trans
      (add_le_add err (phase_error eq hs hr hu i hk))
  have valid : evol r (evol r x u) v ∈ Set.Icc (0:ℝ) (0+1) := by
    rw [zero_add]; exact evol_inside hr (evol_inside hr hx hu) hv
  apply (renewal hw (by norm_num) hr.1 valid rfl tot).trans
  ring_nf
  exact le_rfl

end Phase

end Refresh
end
#print axioms Refresh.short_card
#print axioms Refresh.local_card
#print axioms Refresh.light_capacity
#print axioms Refresh.pack
#print axioms Refresh.enough_local_mass
#print axioms Refresh.close_bin
#print axioms Refresh.close_mid
#print axioms Refresh.room_bound
#print axioms Refresh.one_cut
#print axioms Refresh.same_receipt
#print axioms Refresh.paired_cost
#print axioms Refresh.route_cost
#print axioms Refresh.total
#print axioms Refresh.reflexive
#print axioms Refresh.good_element
#print axioms Refresh.substantial
#print axioms Refresh.weight
#print axioms Refresh.joint_mass
#print axioms Refresh.overlap
#print axioms Refresh.midpoint_mass
#print axioms Refresh.core_bounds
#print axioms Refresh.inner_unit
#print axioms Refresh.flat
#print axioms Refresh.ranges
#print axioms Refresh.close_gap
#print axioms Refresh.same_gap
#print axioms Refresh.collision
#print axioms Refresh.aim_legal
#print axioms Refresh.aim_left
#print axioms Refresh.aim_right
#print axioms Refresh.late_rows
#print axioms Refresh.late_old
#print axioms Refresh.late_cost
#print axioms Refresh.row_pass
#print axioms Refresh.same_row
#print axioms Refresh.work_from_sensor
#print axioms Refresh.early_cost
#print axioms Refresh.slot_price
#print axioms Refresh.schwarz
#print axioms Refresh.weighted
#print axioms Refresh.all_three
#print axioms Refresh.two_duals
#print axioms Refresh.weak_dual
#print axioms Refresh.cost_of_range
#print axioms Refresh.charges
#print axioms Refresh.cell_price
#print axioms Refresh.low_information
#print axioms Refresh.zones
#print axioms Refresh.separate
#print axioms Refresh.count_all
#print axioms Refresh.assemble
#print axioms Refresh.joint_lower
#print axioms Refresh.centre_box
#print axioms Refresh.digit_box
#print axioms Refresh.rounded
#print axioms Refresh.evol_inside
#print axioms Refresh.evol_length
#print axioms Refresh.old_grid_gap
#print axioms Refresh.relay_step
#print axioms Refresh.relay_injective
#print axioms Refresh.restored
#print axioms Refresh.replay_bound
#print axioms Refresh.zone_clip
#print axioms Refresh.estimate_error
#print axioms Refresh.renewal
#print axioms Refresh.shares
#print axioms Refresh.price_peak
#print axioms Refresh.strict_gain
#print axioms Refresh.small_policy
#print axioms Refresh.tag_collision
#print axioms Refresh.archive_cell
#print axioms Refresh.archive_charges
#print axioms Refresh.tangent
#print axioms Refresh.archive_local
#print axioms Refresh.archive_lower
#print axioms Refresh.fractional
#print axioms Refresh.decomposition
#print axioms Refresh.address_fits
#print axioms Refresh.phase_error
#print axioms Refresh.visible_error
#print axioms Refresh.phase_bound

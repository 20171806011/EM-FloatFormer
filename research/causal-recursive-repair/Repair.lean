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
namespace Repair
open Real Set Finset


open MeasureTheory
open scoped Classical
def mix (r x u : ℝ) := r*x+(1-r)*u
def prob (x : ℝ) := 1/4+x/2
def stepMass (r b u : ℝ) := r*b+(1-r)*prob u

theorem update (r x u : ℝ) :
    (1-prob x)*stepMass r 0 u + prob x*stepMass r 1 u = prob (mix r x u) := by
  unfold mix stepMass prob; ring

theorem prob_box {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    1/4 ≤ prob u ∧ prob u ≤ 3/4 := by
  unfold prob; constructor <;> linarith [hu.1,hu.2]

theorem full_support {r b u : ℝ} (hr : r∈Ico (0:ℝ) 1)
    (hb : b∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    (1-r)/4 ≤ stepMass r b u ∧ stepMass r b u ≤ 1-(1-r)/4 ∧
    0 < stepMass r b u ∧ stepMass r b u < 1 := by
  obtain ⟨p,q⟩ := prob_box hu
  have h : 0≤1-r := by linarith [hr.2]
  unfold stepMass
  have h1 := mul_le_mul_of_nonneg_left p h
  have h2 := mul_le_mul_of_nonneg_left q h
  have h3 := mul_le_mul_of_nonneg_left hb.1 hr.1
  have h4 := mul_le_mul_of_nonneg_left hb.2 hr.1
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith [hr.2]

theorem mix_box {r x u : ℝ} (hr : r∈Icc (0:ℝ) 1)
    (hx : x∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    mix r x u ∈ Icc (0:ℝ) 1 := by
  have h : 0≤1-r := by linarith [hr.2]
  exact ⟨add_nonneg (mul_nonneg hr.1 hx.1) (mul_nonneg h hu.1),
    by unfold mix; linarith [mul_le_mul_of_nonneg_left hx.2 hr.1,
      mul_le_mul_of_nonneg_left hu.2 h]⟩

theorem same_input (r x y u : ℝ) :
    mix r x u - mix r y u = r*(x-y) := by unfold mix; ring

theorem equal_suffix (r x y u v : ℝ) :
    prob (mix r x u) - prob (mix r y u) =
    prob (mix r x v) - prob (mix r y v) := by unfold prob mix; ring

theorem step_perturb {r x y u : ℝ} (hr : 0≤r) :
    |mix r x u - mix r y u| = r*|x-y| := by
  rw [same_input,abs_mul,abs_of_nonneg hr]

theorem stay (r x : ℝ) : mix r x x = x := by unfold mix; ring

/- The argument below never takes the measure of a name's preimage. -/
def width (S : Set ℝ) := sSup S - sInf S
def middle (S : Set ℝ) := (sInf S+sSup S)/2
def lives (S : Set ℝ) := S.Nonempty ∧ BddBelow S ∧ BddAbove S
def slim (S : Set ℝ) (E : ℝ) := S.Nonempty → lives S ∧ width S ≤ E

theorem by_report {S : Set ℝ} {z e : ℝ} (h : ∀ x∈S,|prob x-z|≤e) :
    slim S (4*e) := by
  intro hn
  have hb : ∀ x∈S,2*z-1/2-2*e≤x := by
    intro x hx; have a := (abs_le.mp (h x hx)).1
    unfold prob at a; linarith
  have ha : ∀ x∈S,x≤2*z-1/2+2*e := by
    intro x hx; have a := (abs_le.mp (h x hx)).2
    unfold prob at a; linarith
  exact ⟨⟨hn,⟨_,hb⟩,⟨_,ha⟩⟩,
    by unfold width; linarith [le_csInf hn hb,csSup_le hn ha]⟩

theorem width_nn {S : Set ℝ} (h : lives S) : 0≤width S := by
  obtain ⟨x,hx⟩ := h.1
  exact sub_nonneg.mpr ((csInf_le h.2.1 hx).trans (le_csSup h.2.2 hx))

theorem in_hull {S : Set ℝ} (h : lives S) {x : ℝ} (hx : x∈S) :
    x∈Icc (sInf S) (sSup S) := ⟨csInf_le h.2.1 hx,le_csSup h.2.2 hx⟩

theorem image_low {S U : Set ℝ} (hs : lives S) (hu : lives U)
    {r u : ℝ} (hr : 0≤r) (h : ∀ x∈S, mix r x u ∈ U) :
    sInf U ≤ mix r (sInf S) u := by
  rcases hr.eq_or_lt with e|p
  · obtain ⟨x,hx⟩ := hs.1
    simpa [←e,mix] using (in_hull hu (h x hx)).1
  have h' : (sInf U - (1-r)*u)/r ≤ sInf S := by
    apply le_csInf hs.1
    intro x hx
    apply (div_le_iff₀ p).mpr
    have v := (in_hull hu (h x hx)).1
    unfold mix at v; linarith
  unfold mix; linarith [(div_le_iff₀ p).mp h']

theorem image_high {S U : Set ℝ} (hs : lives S) (hu : lives U)
    {r u : ℝ} (hr : 0≤r) (h : ∀ x∈S, mix r x u ∈ U) :
    mix r (sSup S) u ≤ sSup U := by
  rcases hr.eq_or_lt with e|p
  · obtain ⟨x,hx⟩ := hs.1
    simpa [←e,mix] using (in_hull hu (h x hx)).2
  have h' : sSup S ≤ (sSup U - (1-r)*u)/r := by
    apply csSup_le hs.1
    intro x hx
    apply (le_div_iff₀ p).mpr
    have v := (in_hull hu (h x hx)).2
    unfold mix at v; linarith
  unfold mix; linarith [(le_div_iff₀ p).mp h']

def room (U : Set ℝ) (D : ℝ) := Icc (sInf U+D/2) (sSup U-D/2)

theorem room_for_image {S U : Set ℝ} (hs : lives S) (hu : lives U)
    {r u : ℝ} (hr : 0≤r) (h : ∀ x∈S, mix r x u ∈ U) :
    mix r (middle S) u ∈ room U (r*width S) := by
  have a := image_low hs hu hr h
  have b := image_high hs hu hr h
  unfold mix at a b
  unfold room middle mix width
  constructor <;> linarith

theorem room_size (S : Set ℝ) (D : ℝ) :
    volume.real (room S D) = max (width S - D) 0 := by
  rw [room,Real.volume_real_Icc]
  unfold width
  congr 1; ring

theorem into_cell {U : Set ℝ} {D l h y E : ℝ} (hD : 0≤D) (w : width U ≤ E)
    (hy : y∈Ioo (l+E/2) (l+h-E/2)) (hu : y∈room U D) :
    middle U ∈ Ioo l (l+h) := by
  unfold middle
  unfold width at w
  constructor <;> linarith [hy.1,hy.2,hu.1,hu.2]


section Tiles
variable {I : Type} [Fintype I]

def names (F : I→Set ℝ) (l h : ℝ) : Finset I :=
  Finset.univ.filter fun i => (F i).Nonempty ∧ middle (F i) ∈ Ioo l (l+h)

theorem name_iff {F : I→Set ℝ} {l h : ℝ} {i : I} :
    i∈names F l h ↔ (F i).Nonempty ∧ middle (F i)∈Ioo l (l+h) := by
  simp [names]

def peak (F : I→Set ℝ) (l h : ℝ) :=
  if he : (names F l h).Nonempty
  then width (F (Classical.choose ((names F l h).exists_max_image (fun i => width (F i)) he)))
  else 0

theorem peak_attained {F : I→Set ℝ} {l h : ℝ} (he : (names F l h).Nonempty) :
    ∃ i∈names F l h,width (F i)=peak F l h ∧
    ∀ j∈names F l h,width (F j)≤peak F l h := by
  let e := (names F l h).exists_max_image (fun i => width (F i)) he
  rw [peak,dite_eq_left he]
  exact ⟨Classical.choose e,(Classical.choose_spec e).1,rfl,(Classical.choose_spec e).2⟩

theorem peak_limit {F : I→Set ℝ} {l h E : ℝ} (he : (names F l h).Nonempty)
    (sl : ∀ i,slim (F i) E) : peak F l h ≤ E := by
  obtain ⟨i,hi,rfl',_⟩ := peak_attained he
  rw [←rfl']
  exact (sl i (name_iff.mp hi).1).2

theorem cover_size {F : I→Set ℝ} {l h E D : ℝ} (hE : E<h) (hD : 0≤D)
    (sl : ∀ i,slim (F i) E)
    (cv : ∀ y∈Ioo (l+E/2) (l+h-E/2), ∃ i,(F i).Nonempty ∧ y∈room (F i) D) :
    (names F l h).Nonempty ∧ D+(h-E)/(names F l h).card ≤ peak F l h := by
  let Q := names F l h
  let Y := Ioo (l+E/2) (l+h-E/2)
  let U := fun i => room (F i) D
  have inside : ∀ y∈Y,∃ i∈Q, y∈U i := by
    intro y hy
    obtain ⟨i,hi,hiy⟩ := cv y hy
    exact ⟨i,name_iff.mpr ⟨hi,into_cell hD (sl i hi).2 hy hiy⟩,hiy⟩
  have hv : l+E/2<l+h-E/2 := by linarith
  obtain ⟨y,hy⟩ := Set.nonempty_Ioo.mpr hv
  obtain ⟨i,hi,hiy⟩ := inside y hy
  have hn : Q.Nonempty := ⟨i,hi⟩
  refine ⟨hn,?_⟩
  obtain ⟨_,_,_,pm⟩ := peak_attained hn
  have level : 0≤peak F l h-D := by
    have hx := pm i hi
    unfold width at hx
    linarith [hiy.1,hiy.2]
  have sub : Y ⊆ ⋃ i∈Q, U i := by
    intro z hz
    obtain ⟨j,hj,hjz⟩ := inside z hz
    exact mem_iUnion₂.mpr ⟨j,hj,hjz⟩
  have bound : volume (⋃ i∈Q,U i) ≠ ⊤ :=
    (measure_biUnion_lt_top Q.finite_toSet (fun _ _ => measure_Icc_lt_top)).ne
  have hm : h-E ≤ (Q.card:ℝ)*(peak F l h-D) := calc
    h-E = volume.real Y := by
      rw [Real.volume_real_Ioo_of_le hv.le]; ring
    _ ≤ volume.real (⋃ i∈Q,U i) := measureReal_mono sub bound
    _ ≤ ∑ i∈Q,volume.real (U i) := measureReal_biUnion_finset_le Q U
    _ ≤ ∑ _i∈Q,(peak F l h-D) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (room_size (F j) D).trans_le (max_le (sub_le_sub (pm j hj) (le_refl D)) level)
    _ = _ := by simp [mul_sub]
  have hc : 0<(Q.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have hd := (div_le_iff₀ hc).mpr (show h-E ≤ (peak F l h-D)*Q.card by linarith)
  change D+(h-E)/Q.card ≤ peak F l h
  linarith

theorem first_cover {F : I→Set ℝ} {l h E : ℝ} (hE : E<h)
    (he : 0≤E) (hl : 0≤l) (hh : l+h≤1)
    (sl : ∀ i,slim (F i) E) (cv : ∀ y∈Icc (0:ℝ) 1,∃ i,y∈F i) :
    (names F l h).Nonempty ∧ 0+(h-E)/(names F l h).card ≤ peak F l h := by
  apply cover_size hE le_rfl sl
  intro y hy
  obtain ⟨i,hi⟩ := cv y ⟨by linarith [hy.1],by linarith [hy.2]⟩
  refine ⟨i,⟨y,hi⟩,?_⟩
  simpa [room] using in_hull (sl i ⟨y,hi⟩).1 hi

theorem transport_input {r x y l h : ℝ} (hr : r∈Ico (0:ℝ) 1)
    (hL : r*h≤(1-r)*l) (hU : r*h≤(1-r)*(1-l-h))
    (hx : x∈Ioo l (l+h)) (hy : y∈Ioo l (l+h)) :
    ∃ u∈Icc (0:ℝ) 1,mix r x u=y := by
  have hp : 0<1-r := by linarith [hr.2]
  have hx₁ := mul_le_mul_of_nonneg_left hx.1.le hr.1
  have hx₂ := mul_le_mul_of_nonneg_left hx.2.le hr.1
  refine ⟨(y-r*x)/(1-r),⟨div_nonneg (by linarith [hy.1]) hp.le,
    (div_le_iff₀ hp).mpr (by linarith [hy.2])⟩,?_⟩
  rw [mix,mul_div_cancel₀ _ hp.ne']; ring

theorem step_cover {J : Type} [Fintype J] {F : I→Set ℝ} {G : J→Set ℝ}
    {l h E r : ℝ} (hE : E<h) (he : 0≤E) (hr : r∈Ico (0:ℝ) 1)
    (hL : r*h≤(1-r)*l) (hU : r*h≤(1-r)*(1-l-h))
    (sl : ∀ i,slim (F i) E) (sg : ∀ j,slim (G j) E)
    (hn : (names F l h).Nonempty)
    (flow : ∀ i,∀ u∈Icc (0:ℝ) 1,∃ j, ∀ x∈F i, mix r x u ∈ G j) :
    (names G l h).Nonempty ∧ r*peak F l h+(h-E)/(names G l h).card ≤ peak G l h := by
  obtain ⟨i,hi,hiw,_⟩ := peak_attained hn
  obtain ⟨ne,loc⟩ := name_iff.mp hi
  have hf := (sl i ne).1
  rw [←hiw]
  apply cover_size hE (mul_nonneg hr.1 (width_nn hf)) sg
  intro y hy
  obtain ⟨u,hu,ue⟩ := transport_input hr hL hU loc
    (show y∈Ioo l (l+h) from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  obtain ⟨j,hj⟩ := flow i u hu
  obtain ⟨x,hx⟩ := ne
  have nj : (G j).Nonempty := ⟨_,hj x hx⟩
  exact ⟨j,nj,ue ▸ room_for_image hf (sg j nj).1 hr.1 hj⟩

end Tiles


section Sums
variable {N : ℕ}
def left (a h : ℝ) (j : Fin N) := (a+(j.val:ℝ))*h

theorem left_bound {a h : ℝ} (_ha : 0≤a) (hh : 0≤h)
    (eq : ((N:ℝ)+2*a)*h=1) (j : Fin N) :
    a*h≤left a h j ∧ left a h j+h≤1-a*h := by
  have hj : (j.val:ℝ)+1≤N := by exact_mod_cast j.isLt
  have v : 0≤(j.val:ℝ) := by positivity
  unfold left
  constructor
  · linarith [mul_nonneg v hh]
  · linarith [mul_le_mul_of_nonneg_right hj hh]

theorem carries {a h l r : ℝ} (hh : 0≤h) (hr : r∈Ico (0:ℝ) 1)
    (ha : r≤a*(1-r)) (hl : a*h≤l ∧ l+h≤1-a*h) :
    r*h≤(1-r)*l ∧ r*h≤(1-r)*(1-l-h) := by
  have hp : 0≤1-r := by linarith [hr.2]
  have v := mul_le_mul_of_nonneg_right ha hh
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl.1 hp]
  · have hx : a*h≤1-l-h := by linarith [hl.2]
    linarith [mul_le_mul_of_nonneg_left hx hp]

theorem left_separates {a h : ℝ} (hh : 0≤h)
    {j k : Fin N} (hjk : j<k) : left a h j+h ≤ left a h k := by
  have v : (j.val:ℝ)+1≤k.val := by exact_mod_cast hjk
  unfold left; linarith [mul_le_mul_of_nonneg_right v hh]

theorem counts {I : Type} [Fintype I] (F : I→Set ℝ)
    (a : ℝ) {h : ℝ} (hh : 0≤h) :
    (∑ j:Fin N,(names F (left a h j) h).card) ≤ Fintype.card I := by
  let p := fun j:Fin N => names F (left a h j) h
  have dis : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint p := by
    intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro i hi hk
    have w := (name_iff.mp hi).2
    have v := (name_iff.mp hk).2
    rcases lt_or_gt_of_ne hjk with b|b
    · linarith [w.2,v.1,left_separates (a:=a) hh b]
    · linarith [w.1,v.2,left_separates (a:=a) hh b]
  rw [←Finset.card_biUnion dis]
  exact Finset.card_le_univ _

theorem tangent {n W m : ℝ} (hn : 0<n) :
    2*m*W≤W^2*(1/n)+m^2*n := by
  field_simp
  nlinarith [sq_nonneg (W-m*n)]

theorem reciprocal {W : ℝ} (hW : 0<W) (f : Fin N→ℝ)
    (hf : ∀ j,0<f j) (hs : ∑ j,f j ≤ W) :
    (N:ℝ)^2/W ≤ ∑ j,1/f j := by
  have a : (∑ _j:Fin N,2*(N:ℝ)*W) ≤ ∑ j,(W^2*(1/f j)+(N:ℝ)^2*f j) := by
    exact Finset.sum_le_sum (fun j _ => tangent (hf j))
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum,←Finset.mul_sum,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  apply (div_le_iff₀ hW).mpr
  apply (mul_le_mul_iff_left₀ hW).mp
  linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (N:ℝ))]

theorem sum_cost {W : ℕ} (hW : 0<W) {a h E : ℝ} (hh : 0≤h) (he : E<h)
    (F : Fin W→Set ℝ) (P : Fin N→ℝ)
    (hc : ∀ j:Fin N,(names F (left a h j) h).Nonempty ∧
      P j+(h-E)/(names F (left a h j) h).card ≤ peak F (left a h j) h) :
    (∑ j,P j) + (h-E)*(N:ℝ)^2/W ≤ ∑ j:Fin N,peak F (left a h j) h := by
  let f := fun j:Fin N => ((names F (left a h j) h).card:ℝ)
  have hs : ∑ j,f j ≤ (W:ℝ) := by
    have v := counts (N:=N) F a hh
    rw [Fintype.card_fin] at v
    unfold f; exact_mod_cast v
  have hf : ∀ j,0<f j := by
    intro j; unfold f; exact_mod_cast Finset.card_pos.mpr (hc j).1
  have hw : 0<(W:ℝ) := by exact_mod_cast hW
  have b := mul_le_mul_of_nonneg_left (reciprocal hw f hf hs) (sub_nonneg.mpr he.le)
  calc
    _ ≤ (∑ j,P j)+(h-E)*(∑ j,1/f j) := by rw [mul_div_assoc];exact add_le_add le_rfl b
    _ = ∑ j,(P j+(h-E)/f j) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      simp [div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => (hc j).2)

end Sums


section Layers

def gain (W : ℕ→ℕ) (r : ℕ→ℝ) : ℕ→ℝ
| 0 => 1 / (W 0:ℝ)
| t+1 => r t * gain W r t + 1 / (W (t+1):ℝ)

variable {N T : ℕ} {W : ℕ→ℕ} {r : ℕ→ℝ} {a h E : ℝ}

theorem gain_pos (hw : ∀ t,0<W t) (hr : ∀ t,0≤r t) (t : ℕ) : 0<gain W r t := by
  induction t with
  | zero => rw [gain]; have v := hw 0; positivity
  | succ t ih =>
    rw [gain]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hr t) ih.le)
      (one_div_pos.mpr (by exact_mod_cast hw (t+1)))

def costSummary (F : ∀ t,Fin (W t)→Set ℝ) (N : ℕ) (a h : ℝ) (t : ℕ) :=
  ∑ j:Fin N,peak (F t) (left a h j) h

theorem layers (F : ∀ t,Fin (W t)→Set ℝ)
    (hw : ∀ t,0<W t) (ha : 0≤a) (he : 0≤E)
    (hh : E<h) (eq : ((N:ℝ)+2*a)*h=1)
    (hr : ∀ t,r t∈Ico (0:ℝ) 1) (had : ∀ t<T,r t≤a*(1-r t))
    (sl : ∀ t≤T,∀ i,slim (F t i) E)
    (cv : ∀ y∈Icc (0:ℝ) 1,∃ i,y∈F 0 i)
    (flow : ∀ t<T, ∀ i,∀ u∈Icc (0:ℝ) 1,∃ j, ∀ x∈F t i,mix (r t) x u∈F (t+1) j)
    (t : ℕ) (ht : t≤T) :
    (∀ j:Fin N,(names (F t) (left a h j) h).Nonempty) ∧
    (h-E)*(N:ℝ)^2*gain W r t ≤ costSummary F N a h t := by
  have hp := he.trans hh.le
  induction t with
  | zero =>
    have sp : ∀ j:Fin N,0≤left a h j ∧ left a h j+h≤1 := by
      intro j
      have x := left_bound ha hp eq j
      exact ⟨(mul_nonneg ha hp).trans x.1,by linarith [x.2,mul_nonneg ha hp]⟩
    have e := fun j:Fin N => first_cover hh he (sp j).1 (sp j).2 (sl 0 ht) cv
    refine ⟨fun j => (e j).1,?_⟩
    have v := sum_cost (hw 0) hp hh (F 0) (fun _ : Fin N => 0) e
    rw [gain,mul_one_div]
    simp only [Finset.sum_const_zero,zero_add] at v
    exact v
  | succ t ih =>
    obtain ⟨hn,b⟩ := ih (Nat.le_of_succ_le ht)
    have vv := fun j:Fin N => carries hp (hr t) (had t ht) (left_bound ha hp eq j)
    have e := fun j:Fin N => step_cover hh he (hr t) (vv j).1 (vv j).2
      (sl t (Nat.le_of_succ_le ht)) (sl (t+1) ht) (hn j) (flow t ht)
    refine ⟨fun j => (e j).1,?_⟩
    have v := sum_cost (hw (t+1)) hp hh (F (t+1))
      (fun j : Fin N => r t*peak (F t) (left a h j) h) e
    rw [←Finset.mul_sum] at v
    have z := mul_le_mul_of_nonneg_left b (hr t).1
    rw [gain,mul_add,mul_one_div]
    unfold costSummary at *
    linarith

theorem layers_end (F : ∀ t,Fin (W t)→Set ℝ)
    (hn : 0<N) (hw : ∀ t,0<W t) (ha : 0≤a) (he : 0≤E)
    (_hh : 0<h) (eq : ((N:ℝ)+2*a)*h=1)
    (hr : ∀ t,r t∈Ico (0:ℝ) 1) (had : ∀ t<T,r t≤a*(1-r t))
    (sl : ∀ t≤T,∀ i,slim (F t i) E)
    (cv : ∀ y∈Icc (0:ℝ) 1,∃ i,y∈F 0 i)
    (flow : ∀ t<T, ∀ i,∀ u∈Icc (0:ℝ) 1,∃ j, ∀ x∈F t i,mix (r t) x u∈F (t+1) j) :
    (N:ℝ)*h*gain W r T / (1+(N:ℝ)*gain W r T) ≤ E := by
  have hp : 0<(N:ℝ) := by exact_mod_cast hn
  have g := gain_pos hw (fun t => (hr t).1) T
  apply (div_le_iff₀ (by positivity : 0<(1:ℝ)+N*gain W r T)).mpr
  by_cases hc : E<h
  · obtain ⟨ne,b⟩ := layers F hw ha he hc eq hr had sl cv flow T le_rfl
    have ub : costSummary F N a h T ≤ N*E := by
      have t := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N))
        (fun j => peak (F T) (left a h j) h) E (fun j _ => peak_limit (ne j) (sl T le_rfl))
      simpa only [costSummary,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using t
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith
  · have v := mul_le_mul_of_nonneg_right (le_of_not_gt hc)
      (show 0≤(N:ℝ)*gain W r T from (mul_pos hp g).le)
    linarith

end Layers


section Machine

abbrev UnitX := ↥(Icc (0:ℝ) 1)
abbrev StreamX := ℕ→UnitX
structure Program (W : ℕ→ℕ) where
  init : UnitX→Fin (W 0)
  write : ∀ t,Fin (W t)→UnitX→Fin (W (t+1))
  report : ∀ t,Fin (W t)→ℝ

variable {W : ℕ→ℕ}

def state (P : Program W) (u : StreamX) : ∀ t,Fin (W t)
| 0 => P.init (u 0)
| t+1 => P.write t (state P u t) (u (t+1))

def latent (r : ℕ→ℝ) (u : StreamX) : ℕ→ℝ
| 0 => (u 0).val
| t+1 => mix (r t) (latent r u t) (u (t+1)).val

theorem prefix_identical (P : Program W) (r : ℕ→ℝ) (u v : StreamX) (t : ℕ)
    (h : ∀ b≤t,u b=v b) :
    state P u t=state P v t ∧ latent r u t=latent r v t := by
  induction t with
  | zero => simp only [state,latent,h 0 le_rfl,and_self]
  | succ t ih =>
    obtain ⟨s,m⟩ := ih (fun b hb => h b (Nat.le.step hb))
    exact ⟨by rw [state,state,h (t+1) le_rfl,s],
      by rw [latent,latent,h (t+1) le_rfl,m]⟩

def fibre (P : Program W) (r : ℕ→ℝ) (t : ℕ) (i : Fin (W t)) :=
  {x : ℝ|∃ u : StreamX, state P u t=i ∧ latent r u t=x}

theorem initial_fibre (P : Program W) (r : ℕ→ℝ) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
    ∃ i,y∈fibre P r 0 i :=
  ⟨P.init ⟨y,hy⟩,(fun _ => ⟨y,hy⟩),rfl,rfl⟩

theorem state_flow (P : Program W) (r : ℕ→ℝ) (t : ℕ)
    (i : Fin (W t)) (z : ℝ) (hz : z∈Icc (0:ℝ) 1) :
    ∃ j,∀ x∈fibre P r t i, mix (r t) x z ∈ fibre P r (t+1) j := by
  refine ⟨P.write t i ⟨z,hz⟩,?_⟩
  rintro x ⟨u,rfl',rfl''⟩
  let v : StreamX := fun b => if b≤t then u b else ⟨z,hz⟩
  have h := prefix_identical P r v u t (fun b hb => by simp [v,hb])
  have endv : v (t+1)=⟨z,hz⟩ := by simp [v]
  exact ⟨v,by rw [state,endv,h.1,rfl'],by rw [latent,endv,h.2,rfl'']⟩

def accurate (P : Program W) (r : ℕ→ℝ) (T : ℕ) (e : ℝ) :=
  ∀ u : StreamX,∀ t≤T, |prob (latent r u t) - P.report t (state P u t)| ≤ e

theorem common_program_lower (P : Program W)
    {N T : ℕ} {e a : ℝ} {r : ℕ→ℝ}
    (hn : 0<N) (hw : ∀ t,0<W t) (ha : 0≤a) (he : 0≤e)
    (hr : ∀ t,r t∈Ico (0:ℝ) 1) (had : ∀ t<T,r t≤a*(1-r t))
    (ok : accurate P r T e) :
    ((N:ℝ)/((N:ℝ)+2*a))*gain W r T / (1+(N:ℝ)*gain W r T) ≤ 4*e := by
  have sl : ∀ t≤T,∀ i, slim (fibre P r t i) (4*e) := by
    intro t ht i
    apply by_report (z:=P.report t i)
    rintro _ ⟨u,hs,hx⟩
    rw [←hs,←hx]
    exact ok u t ht
  have hp : 0<(N:ℝ)+2*a := by positivity
  have v := layers_end (fibre P r) hn hw ha (show 0≤4*e by positivity)
    (one_div_pos.mpr hp) (mul_one_div _ _ |>.trans (div_self hp.ne'))
    hr had sl (initial_fibre P r) (fun t _ => state_flow P r t)
  rw [mul_one_div] at v
  exact v

theorem uniform_all_times (P : Program W)
    {N T : ℕ} {e a : ℝ} {r : ℕ→ℝ}
    (hn : 0<N) (hw : ∀ t,0<W t) (ha : 0≤a) (he : 0≤e)
    (hr : ∀ t,r t∈Ico (0:ℝ) 1) (had : ∀ t<T,r t≤a*(1-r t))
    (ok : accurate P r T e) (t : ℕ) (ht : t≤T) :
    ((N:ℝ)/((N:ℝ)+2*a))*gain W r t / (1+(N:ℝ)*gain W r t) ≤ 4*e :=
  common_program_lower P hn hw ha he hr (fun j hj => had j (lt_of_lt_of_le hj ht))
    (fun u j hj => ok u j (hj.trans ht))

end Machine


section Grid
variable {n : ℕ}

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

variable {W : ℕ→ℕ}

def grid (hw : ∀ t,0<W t) (r : ℕ→ℝ) : Program W where
  init u := digit (hw 0) u.val
  write t i u := digit (hw (t+1)) (mix (r t) (centre i) u.val)
  report _ i := prob (centre i)

theorem grid_bound (hw : ∀ t,0<W t) {r : ℕ→ℝ} (hr : ∀ t,r t∈Ico (0:ℝ) 1)
    (u : StreamX) (t : ℕ) :
    |latent r u t - centre (state (grid hw r) u t)| ≤ gain W r t / 2 := by
  induction t with
  | zero => exact rounded (hw 0) (u 0).property
  | succ t ih =>
    let i := state (grid hw r) u t
    let x := mix (r t) (centre i) (u (t+1)).val
    have hx : x∈Icc (0:ℝ) 1 := mix_box ⟨(hr t).1,(hr t).2.le⟩ (centre_box i) (u (t+1)).property
    have h1 : |latent r u (t+1)-x| ≤ r t * (gain W r t / 2) := by
      rw [latent]
      unfold x
      rw [step_perturb (hr t).1]
      exact mul_le_mul_of_nonneg_left ih (hr t).1
    have h2 : |x-centre (state (grid hw r) u (t+1))| ≤ 1/(W (t+1):ℝ)/2 :=
      rounded (hw (t+1)) hx
    rw [gain]
    exact (abs_sub_le _ x _).trans (by linarith)

theorem grid_precision (hw : ∀ t,0<W t) {r : ℕ→ℝ} (hr : ∀ t,r t∈Ico (0:ℝ) 1)
    (u : StreamX) (t : ℕ) :
    |prob (latent r u t) - (grid hw r).report t (state (grid hw r) u t)| ≤ gain W r t / 4 := by
  obtain ⟨a,b⟩ := abs_le.mp (grid_bound hw hr u t)
  change |prob (latent r u t)-prob (centre (state (grid hw r) u t))|≤_
  unfold prob
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem executable (hw : ∀ t,0<W t) {r : ℕ→ℝ} (hr : ∀ t,r t∈Ico (0:ℝ) 1)
    (T : ℕ) {e : ℝ} (budget : ∀ t≤T,gain W r t ≤ 4*e) :
    ∃ P : Program W,accurate P r T e :=
  ⟨grid hw r,fun u t ht => (grid_precision hw hr u t).trans (by linarith [budget t ht])⟩

end Grid


section Comparison

def sched (k t : ℕ) := ((k:ℝ)+t)/((k:ℝ)+t+1)

theorem sched_pos (k t : ℕ) : sched k t ∈ Ico (0:ℝ) 1 := by
  unfold sched
  exact ⟨by positivity,(div_lt_iff₀ (by positivity : 0<(k:ℝ)+t+1)).mpr (by linarith)⟩

theorem sched_const (k t : ℕ) :
    (1-sched k t)*((k:ℝ)+t+1)=1 := by
  unfold sched; field_simp; ring

theorem sched_le {k t : ℕ} (ht : t≤k) :
    sched k t ≤ 2*(k:ℝ)*(1-sched k t) := by
  have th : (t:ℝ)≤k := by exact_mod_cast ht
  unfold sched; field_simp; linarith

def on (x : UnitX) : ℕ := if x.val<1/2 then 0 else 1

theorem on_le (x : UnitX) : on x ≤ 1 := by unfold on; split <;> simp

theorem bit_box (x : UnitX) : (on x:ℝ)∈Icc (0:ℝ) 1 :=
  ⟨by positivity,by exact_mod_cast on_le x⟩

theorem receipt_distance (x : UnitX) : |x.val - (on x:ℝ)| ≤ 1/2 := by
  unfold on
  apply abs_le.mpr
  split <;> norm_num <;> constructor <;> linarith [x.property.1,x.property.2]

def nearBit (c : UnitX) (x : UnitX) : UnitX :=
  ⟨mix c.val x.val (on x:ℝ),mix_box c.property x.property (bit_box x)⟩

def tilted (c : UnitX) (u : StreamX) : StreamX
| 0 => u 0
| t+1 => nearBit c (u (t+1))

theorem near_dist (c x : UnitX) :
    |(nearBit c x).val - (on x:ℝ)|≤c.val/2 := by
  change |mix c.val x.val (on x:ℝ)-(on x:ℝ)|≤_
  have m := step_perturb (x:=x.val) (y:=(on x:ℝ)) (u:=(on x:ℝ)) c.property.1
  rw [stay] at m
  rw [m]
  linarith [mul_le_mul_of_nonneg_left (receipt_distance x) c.property.1]

def steps (k L t : ℕ) := (k+t)*L

def tick {k L t : ℕ} (i : Fin (steps k L t)) (x : UnitX) : Fin (steps k L (t+1)) :=
  ⟨i.val+on x*L,by
    have b := Nat.mul_le_mul_right L (on_le x)
    rw [one_mul] at b
    have s : steps k L (t+1) = steps k L t+L := by unfold steps; ring
    rw [s]
    exact Nat.add_lt_add_of_lt_of_le i.isLt b⟩

def counter {k L : ℕ} (hk : 0<k) (hL : 0<L) : Program (steps k L) where
  init x := digit (by unfold steps; positivity) x.val
  write _ i x := tick i x
  report _ i := prob (centre i)

theorem tick_exact {k L t : ℕ} (hk : 0<k) (hL : 0<L)
    (i : Fin (steps k L t)) (x : UnitX) :
    centre (tick i x) = mix (sched k t) (centre i) (on x:ℝ) := by
  unfold centre tick mix sched
  simp only [steps,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  field_simp
  ring

theorem mix_stable {r x y u v E : ℝ} (hr : r∈Ico (0:ℝ) 1)
    (hx : |x-y|≤E) (hu : |u-v|≤E) : |mix r x u-mix r y v|≤E := by
  have m := mul_nonneg (show 0≤1-r by linarith [hr.2]) (sub_nonneg.mpr hu)
  have m' := mul_nonneg hr.1 (sub_nonneg.mpr hx)
  have a : mix r x u-mix r y v=r*(x-y)+(1-r)*(u-v) := by unfold mix; ring
  rw [a]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr.1,abs_of_nonneg (by linarith [hr.2] : 0≤1-r)]
  linarith

theorem common_counter {k L : ℕ} (hk : 0<k) (hL : 0<L) (c : UnitX)
    (hc : c.val ≤ 1/((k:ℝ)*L)) (u : StreamX) (t : ℕ) :
    |latent (sched k) (tilted c u) t - centre (state (counter hk hL) u t)| ≤ 1/((k:ℝ)*L)/2 := by
  induction t with
  | zero =>
    have p : 0<steps k L 0 := by unfold steps; positivity
    have x := rounded p (u 0).property
    have a : ((steps k L 0):ℝ)=(k:ℝ)*L := by simp [steps]
    rw [a] at x
    exact x
  | succ t ih =>
    change |mix (sched k t) (latent (sched k) (tilted c u) t) (nearBit c (u (t+1))).val -
      centre (tick (state (counter hk hL) u t) (u (t+1)))|≤_
    rw [tick_exact hk hL]
    exact mix_stable (sched_pos k t) ih ((near_dist _ _).trans (by linarith))

theorem counter_error {k L : ℕ} (hk : 0<k) (hL : 0<L) (c : UnitX)
    (hc : c.val ≤ 1/((k:ℝ)*L)) (u : StreamX) (t : ℕ) :
    |prob (latent (sched k) (tilted c u) t) -
      (counter hk hL).report t (state (counter hk hL) u t)| ≤ 1/((k:ℝ)*L)/4 := by
  obtain ⟨a,b⟩ := abs_le.mp (common_counter hk hL c hc u t)
  change |prob _ - prob (centre _)| ≤ _
  unfold prob
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem counter_limit {k L t : ℕ} (ht : t≤k) : steps k L t ≤ 2*k*L := by
  unfold steps
  exact Nat.mul_le_mul_right _ (by omega)

theorem common_gain {k W : ℕ} (hk : 0<k) (hw : 0<W) (t : ℕ) :
    gain (fun _ => W) (sched k) t =
      ((t:ℝ)+1)*(2*k+t)/(2*((k:ℝ)+t)*W) := by
  induction t with
  | zero =>
    rw [gain]
    norm_num; field_simp
  | succ t ih =>
    rw [gain,ih]
    unfold sched
    push_cast
    field_simp
    ring

theorem peak_gain {k W : ℕ} (hk : 0<k) (hw : 0<W) :
    gain (fun _ => W) (sched k) k = 3*((k:ℝ)+1)/(4*W) := by
  rw [common_gain hk hw]
  field_simp
  ring

theorem highest {k W t : ℕ} (hk : 0<k) (hw : 0<W) (ht : t≤k) :
    gain (fun _ => W) (sched k) t ≤ gain (fun _ => W) (sched k) k := by
  rw [common_gain hk hw,peak_gain hk hw]
  have th : (t:ℝ)≤k := by exact_mod_cast ht
  have hp : (1:ℝ)≤k := by exact_mod_cast hk
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr th)
    (show 0≤3*(k:ℝ)+2*t-1 by linarith [Nat.cast_nonneg (α:=ℝ) t])]

end Comparison


section Sharp

theorem two_filter_cost {k W N L : ℕ} (hk : 0<k) (hw : 0<W) (hn : 0<N) (hl : 0<L)
    (P : Program (fun _ => W))
    (ok : accurate P (sched k) k (1/((k:ℝ)*L)/4)) :
    3*((k:ℝ)+1)*N*((k:ℝ)*L-N-4*k) ≤ 4*(W:ℝ)*(N+4*k) := by
  have hp : 0≤2*(k:ℝ) := by positivity
  have lo := common_program_lower P hn (fun _ => hw) hp (by positivity)
    (sched_pos k) (fun t ht => sched_le (Nat.le_of_lt ht)) ok
  rw [peak_gain hk hw] at lo
  field_simp at lo
  linarith

theorem two_filter_enough {k W L : ℕ} (hk : 0<k) (hw : 0<W) (hl : 0<L)
    (price : 3*((k:ℝ)+1)*k*L ≤ 4*W) :
    ∃ P : Program (fun _ => W),accurate P (sched k) k (1/((k:ℝ)*L)/4) := by
  apply executable (fun _ => hw) (sched_pos k)
  intro t ht
  apply (highest hk hw ht).trans
  rw [peak_gain hk hw]
  field_simp
  linarith

theorem local_update {x y u r E : ℝ} {n : ℕ} (hn : 0<n)
    (hy : y∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) (hr : r∈Ico (0:ℝ) 1)
    (hx : |x-y|≤E) :
    |mix r x u - centre (digit hn (mix r y u))|≤r*E+1/(n:ℝ)/2 := by
  have hx' := step_perturb (x:=x) (y:=y) (u:=u) hr.1
  have v := rounded hn (mix_box (r:=r) ⟨hr.1,hr.2.le⟩ hy hu)
  apply (abs_sub_le _ (mix r y u) _).trans
  exact add_le_add (hx'.trans_le (mul_le_mul_of_nonneg_left hx hr.1)) v

theorem snapshot_gain {n : ℕ} (hn : 0<n) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |prob x - prob (centre (digit hn x))| ≤ 1/(n:ℝ)/4 := by
  obtain ⟨a,b⟩ := abs_le.mp (rounded hn hx)
  unfold prob
  apply abs_le.mpr
  constructor <;> linarith

theorem gain_window {n : ℕ} (hn : 0<n) {r : ℕ→ℝ} (hr : ∀ t,r t∈Ico (0:ℝ) 1)
    (t : ℕ) :
    gain (fun _ => n) r t ≤ ((t:ℝ)+1)/n := by
  induction t with
  | zero => simp [gain]
  | succ t ih =>
    have a := gain_pos (W:=fun _ => n) (fun _ => hn) (fun j => (hr j).1) t
    have b := mul_le_mul_of_nonneg_right (hr t).2.le a.le
    rw [gain,Nat.cast_add_one,add_div]
    apply add_le_add _ le_rfl
    linarith

theorem suffix_nonexpansion {r : ℕ→ℝ}
    (hr : ∀ t,r t∈Ico (0:ℝ) 1)
    (z u : StreamX) (t : ℕ)
    (h : ∀ b, 0<b → b≤t → z b=u b) :
    |latent r z t-latent r u t| ≤ |(z 0).val-(u 0).val| := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have v := ih (fun b hb hj => h b hb (Nat.le.step hj))
    have e : z (t+1)=u (t+1) := h _ (Nat.succ_pos _) le_rfl
    rw [latent,latent,e,step_perturb (hr t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hr t).2.le).trans v

end Sharp


section Coupled

/- The norm ball in the appendix is in the zero-sum plane, not a
   product of d independent binary forecasts. -/
variable {I : Type} [Fintype I]

def simplex (u s : ℝ) (x : I→ℝ) (i : I) := u+s*x i
def roll (q : Equiv.Perm I) (x : I→ℝ) (i : I) := x (q.symm i)
def step (r : ℝ) (q : Equiv.Perm I) (x z : I→ℝ) (i : I) :=
  mix r (roll q x i) (z i)

theorem normalizes (u s : ℝ) (x : I→ℝ) (hu : (Fintype.card I:ℝ)*u=1)
    (hx : ∑ i,x i=0) : ∑ i,simplex u s x i=1 := by
  simp [simplex,Finset.sum_add_distrib,←Finset.mul_sum,hu,hx]

theorem perm_sum (q : Equiv.Perm I) (x : I→ℝ) :
    ∑ i,roll q x i=∑ i,x i := Equiv.sum_comp q.symm x

theorem step_sum (r : ℝ) (q : Equiv.Perm I) (x z : I→ℝ)
    (hx : ∑ i,x i=0) (hz : ∑ i,z i=0) :
    ∑ i,step r q x z i=0 := by
  unfold step mix
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,perm_sum,hx,hz]
  ring

theorem range_coord [Nonempty I] (x : I→ℝ) (hx : ∑ i,x i=0)
    (bd : ∀ i j,x i-x j≤1) (i : I) : -1≤x i ∧ x i≤1 := by
  have hc : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=I)
  have down : (∑ j,(x j-x i)) ≤ ∑ _j:I,(1:ℝ) :=
    Finset.sum_le_sum (fun j _ => bd j i)
  have up : (∑ j,(x i-x j)) ≤ ∑ _j:I,(1:ℝ) :=
    Finset.sum_le_sum (fun j _ => bd i j)
  simp [Finset.sum_sub_distrib,hx] at down up
  constructor
  · apply (mul_le_mul_iff_right₀ hc).mp; linarith
  · apply (mul_le_mul_iff_right₀ hc).mp; linarith

theorem simplex_positive [Nonempty I] (x : I→ℝ) (hx : ∑ i,x i=0)
    (bd : ∀ i j,x i-x j≤1) (i : I) {u s : ℝ} (hs : 0<s) (hu : s<u) :
    0<simplex u s x i := by
  unfold simplex
  linarith [mul_le_mul_of_nonneg_left (range_coord x hx bd i).1 hs.le]

omit [Fintype I] in
theorem step_contract (x z : I→ℝ) (bx : ∀ i j,x i-x j≤1)
    (bz : ∀ i j,z i-z j≤1) (i j : I) {r : ℝ} (hr : r∈Ico (0:ℝ) 1) (q : Equiv.Perm I) :
    step r q x z i-step r q x z j≤1 := by
  unfold step mix roll
  linarith [mul_le_mul_of_nonneg_left (bx (q.symm i) (q.symm j)) hr.1,
    mul_le_mul_of_nonneg_left (bz i j) (sub_nonneg.mpr hr.2.le)]

theorem hidden_update [DecidableEq I] (x z : I→ℝ) (r u s : ℝ) (q : Equiv.Perm I)
    (mass : ∑ i,simplex u s x i=1) (j : I) :
    ∑ i,simplex u s x i*((if i=q.symm j then r else 0)+(1-r)*simplex u s z j) =
    simplex u s (step r q x z) j := by
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mass]
  unfold simplex step roll mix
  ring

theorem noisy_late_score [DecidableEq I] (x : I→ℝ) (u s : ℝ) (i j : I)
    (mass : ∑ k,simplex u s x k=1) :
    ∑ k,simplex u s x k*((1:ℝ)/2+((if k=i then 1 else 0)-(if k=j then 1 else 0))/4) =
    (1:ℝ)/2+s*(x i-x j)/4 := by
  simp only [mul_add,←mul_div_assoc,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,mass]
  unfold simplex; ring

omit [Fintype I] in
theorem coupled_error (x y : I→ℝ) (q : Equiv.Perm I) (r : ℝ) (u : I→ℝ) (i j : I) :
    (step r q x u i-step r q y u i)-(step r q x u j-step r q y u j)=
    r*((x (q.symm i)-y (q.symm i))-(x (q.symm j)-y (q.symm j))) := by
  unfold step roll mix; ring

omit [Fintype I] in
theorem projects {v x : I→ℝ} (hr : ∀ i j,x i-x j≤1) {m : I} (i j : I)
    {e : ℝ} (he : ∀ i j,(v i-x i)-(v j-x j)≤e) (z : ℝ) :
    (min (v i) (v m+1)-z-x i)-(min (v j) (v m+1)-z-x j) ≤ e := by
  have h1 : min (v i) (v m+1)≤v i := min_le_left _ _
  rcases le_total (v j) (v m+1) with l|r
  · rw [min_eq_left l]; linarith [he i j]
  · rw [min_eq_right r]; linarith [he i m,hr j m]

omit [Fintype I] in
theorem project_range {v : I→ℝ} {m : I} (hm : ∀ i,v m≤v i) (i j : I) (z : ℝ) :
    (min (v i) (v m+1)-z)-(min (v j) (v m+1)-z)≤1 := by
  have h1 : min (v i) (v m+1)≤v m+1 := min_le_right _ _
  have h2 : v m≤min (v j) (v m+1) := le_min (hm j) (by linarith)
  linarith

end Coupled


section Step

variable {n : ℕ} {F : Fin n→Set ℝ} {E L H D : ℝ}

theorem finite_room (Q : Finset (Fin n)) (h0 : L≤H) (sl : ∀ i,slim (F i) E)
    (cv : ∀ y∈Icc L H, ∃ i∈Q,(F i).Nonempty ∧ y∈room (F i) D) :
    H-L ≤ (Q.card:ℝ)*(E-D) := by
  let U := fun i => room (F i) D
  obtain ⟨i,_,hi,hiy⟩ := cv L ⟨le_rfl,h0⟩
  have pos : 0≤E-D := by
    have w := (sl i hi).2
    unfold width at w
    linarith [hiy.1,hiy.2]
  have sub : Icc L H ⊆ ⋃ i∈Q,U i := by
    intro z hz
    obtain ⟨j,hj,_,hjz⟩ := cv z hz
    exact mem_iUnion₂.mpr ⟨j,hj,hjz⟩
  have bound : volume (⋃ i∈Q,U i) ≠ ⊤ :=
    (measure_biUnion_lt_top Q.finite_toSet (fun _ _ => measure_Icc_lt_top)).ne
  calc
    H-L = volume.real (Icc L H) := (Real.volume_real_Icc_of_le h0).symm
    _ ≤ volume.real (⋃ i∈Q,U i) := measureReal_mono sub bound
    _ ≤ ∑ i∈Q,volume.real (U i) := measureReal_biUnion_finset_le Q U
    _ ≤ ∑ _i∈Q,(E-D) := by
      apply Finset.sum_le_sum
      intro j _
      refine (room_size (F j) D).trans_le ?_
      by_cases ne : (F j).Nonempty
      · exact max_le (sub_le_sub (sl j ne).2 le_rfl) pos
      · have s0 : F j = ∅ := Set.not_nonempty_iff_eq_empty.mp ne
        have e : 0≤E := (width_nn (sl i hi).1).trans (sl i hi).2
        have b : width (F j)=0 := by simp [s0,width]
        exact max_le (by linarith) pos
    _ = _ := by simp [mul_sub]

theorem spread_initial (sl : ∀ i,slim (F i) E)
    (cv : ∀ y∈Icc (0:ℝ) 1,∃ i,y∈F i) : 1≤(n:ℝ)*E := by
  have cov : ∀ y∈Icc (0:ℝ) 1,∃ i∈Finset.univ,(F i).Nonempty ∧ y∈room (F i) 0 := by
    intro y hy
    obtain ⟨i,hi⟩ := cv y hy
    exact ⟨i,Finset.mem_univ _,⟨_,hi⟩,by simpa [room] using in_hull (sl i ⟨_,hi⟩).1 hi⟩
  simpa using finite_room Finset.univ (by norm_num : (0:ℝ)≤1) sl cov

theorem sharp_step {r : ℝ} {S : Set ℝ} (sr : r∈Ico (0:ℝ) 1) (hs : lives S)
    (sl : ∀ i,slim (F i) E) (zero : ∃ i,0∈F i) (one : ∃ i,1∈F i)
    (flow : ∀ u∈Icc (0:ℝ) 1,∃ i,∀ x∈S,mix r x u∈F i) :
    1-r*width S ≤ (n:ℝ)*(E-r*width S) ∨
    1-r ≤ ((n:ℝ)-1)*(E-r*width S) := by
  let z := r*middle S
  let d := r*width S
  let Y := Icc z (z+(1-r))
  have hp : 0<1-r := by linarith [sr.2]
  have hn : 0<n := lt_of_le_of_lt (Nat.zero_le _) (Classical.choose zero).isLt
  have cv : ∀ y∈Y, ∃ i,(F i).Nonempty ∧ y∈room (F i) d := by
    intro y hy
    let u := (y-z)/(1-r)
    have hu : u∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hy.1) hp.le,
        (div_le_iff₀ hp).mpr (by linarith [hy.2])⟩
    obtain ⟨i,hx⟩ := flow u hu
    obtain ⟨x,hx'⟩ := hs.1
    have he : (F i).Nonempty := ⟨_,hx x hx'⟩
    have hm : mix r (middle S) u=y := by
      unfold mix u; rw [mul_div_cancel₀ _ hp.ne']; unfold z; ring
    exact ⟨i,he,hm ▸ room_for_image hs (sl i he).1 sr.1 hx⟩
  by_cases useful : ∀ i, ∃ y∈Y,y∈room (F i) d
  · left
    by_cases hd : d/2 ≤ 1-d/2
    · have ex : ∀ y∈Icc (d/2) (1-d/2),∃ i∈Finset.univ,(F i).Nonempty ∧ y∈room (F i) d := by
        intro y hy
        by_cases hl : z≤y
        · by_cases hh : y≤z+(1-r)
          · obtain ⟨i,w,q⟩ := cv y ⟨hl,hh⟩
            exact ⟨i,Finset.mem_univ _,w,q⟩
          · obtain ⟨i,hi⟩ := one
            obtain ⟨w,hw,q⟩ := useful i
            have b := (in_hull (sl i ⟨1,hi⟩).1 hi).2
            exact ⟨i,Finset.mem_univ _,⟨1,hi⟩,by
              constructor <;> linarith [hy.2,hw.2,q.1]⟩
        · obtain ⟨i,hi⟩ := zero
          obtain ⟨w,hw,q⟩ := useful i
          have b := (in_hull (sl i ⟨0,hi⟩).1 hi).1
          exact ⟨i,Finset.mem_univ _,⟨0,hi⟩,by
            constructor <;> linarith [hy.1,hw.1,q.2]⟩
      have v := finite_room Finset.univ hd sl ex
      rw [Finset.card_univ,Fintype.card_fin] at v
      change 1-d≤n*(E-d)
      linarith
    · obtain ⟨i,hi,q⟩ := cv z ⟨le_rfl,by linarith⟩
      have w := (sl i hi).2
      unfold width at w
      have e : 0≤E-d := by linarith [q.1,q.2]
      exact le_trans (show 1-d≤0 by linarith) (mul_nonneg (Nat.cast_nonneg _) e)
  · right
    obtain ⟨i,hi⟩ := not_forall.mp useful
    have ex : ∀ y∈Y,∃ j∈Finset.univ.erase i,(F j).Nonempty ∧ y∈room (F j) d := by
      intro y hy
      obtain ⟨j,w,q⟩ := cv y hy
      have ne : j≠i := by rintro rfl; exact hi ⟨y,hy,q⟩
      exact ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,w,q⟩
    have v := finite_room _ (show z≤z+(1-r) by linarith) sl ex
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub hn,Nat.cast_one] at v
    change 1-r≤((n:ℝ)-1)*(E-d)
    linarith

end Step


section BitLow

def keep (r d : ℝ) := 1-r+r*d
def fan (r d : ℝ) := (1+r*d)/2
def nextBit (r d : ℝ) := min (keep r d) (fan r d)
def bitD (r : ℕ→ℝ) : ℕ→ℝ
| 0 => 1/2
| t+1 => nextBit (r t) (bitD r t)

theorem keep_iff (r d : ℝ) : keep r d ≤ fan r d ↔ 1≤r*(2-d) := by
  unfold keep fan; constructor <;> intro h <;> linarith

theorem bit_range {r d : ℝ} (sr : r∈Ico (0:ℝ) 1) (hd : d∈Icc (0:ℝ) 1) :
    0 ≤ nextBit r d ∧ nextBit r d ≤ 1 := by
  have w := mul_le_mul_of_nonneg_left hd.2 sr.1
  unfold nextBit keep fan
  exact ⟨le_min (by linarith [sr.2,mul_nonneg sr.1 hd.1]) (by linarith [mul_nonneg sr.1 hd.1]),
    (min_le_right _ _).trans (by linarith [sr.2])⟩

theorem bit_span {r : ℕ→ℝ} (hr : ∀ t,r t∈Ico (0:ℝ) 1) (t : ℕ) :
    bitD r t ∈ Icc (0:ℝ) 1 := by
  induction t with
  | zero => rw [bitD]; constructor <;> norm_num
  | succ t ih =>
    have w := bit_range (hr t) ih
    exact ⟨w.1,w.2⟩

theorem bit_mono {r : ℝ} (hr : r∈Ico (0:ℝ) 1) :
    Monotone (bitD (fun _ => r)) := by
  let d := bitD (fun _ => r)
  apply monotone_nat_of_le_succ
  intro t
  induction t with
  | zero =>
    rw [bitD,bitD,bitD,nextBit,keep,fan]
    exact le_min (by linarith [hr.2]) (by linarith [hr.1])
  | succ t ih =>
    change nextBit r (d t) ≤ nextBit r (d (t+1))
    have v := mul_le_mul_of_nonneg_left ih hr.1
    change r*d t ≤ r*d (t+1) at v
    unfold nextBit keep fan
    exact min_le_min (by linarith) (by linarith)

theorem latent_valid {r : ℕ→ℝ} (hr : ∀ t,r t∈Ico (0:ℝ) 1) (t : ℕ) (u : StreamX) :
    latent r u t ∈ Icc (0:ℝ) 1 := by
  induction t with
  | zero => exact (u 0).property
  | succ t ih => exact mix_box ⟨(hr t).1,(hr t).2.le⟩ ih (u (t+1)).property

theorem latent_flat (r : ℕ→ℝ) (x : UnitX) (t : ℕ) :
    latent r (fun _ => x) t = x.val := by
  induction t with
  | zero => rfl
  | succ t ih => rw [latent,ih,stay]

theorem full_range {W : ℕ→ℕ} (P : Program W) (r : ℕ→ℝ) (t : ℕ)
    (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : ∃ i,x∈fibre P r t i :=
  ⟨_,(fun _ => ⟨x,hx⟩),rfl,latent_flat r ⟨x,hx⟩ t⟩

theorem biggest {W : ℕ→ℕ} (P : Program W) {r : ℕ→ℝ}
    (hr : ∀ t,r t∈Ico (0:ℝ) 1) (t : ℕ) :
    ∃ i,lives (fibre P r t i) ∧ ∀ j,slim (fibre P r t j) (width (fibre P r t i)) := by
  let F := fibre P r t
  let Q := Finset.univ.filter (fun i => (F i).Nonempty)
  have liv : ∀ i,(F i).Nonempty→ lives (F i) := by
    intro i hi
    have bounds : ∀ y∈F i,y∈Icc (0:ℝ) 1 := by
      rintro _ ⟨u,_,e⟩; rw [←e]; exact latent_valid hr _ _
    exact ⟨hi,⟨0,fun _ hy => (bounds _ hy).1⟩,⟨1,fun _ hy => (bounds _ hy).2⟩⟩
  obtain ⟨i,hi⟩ := full_range P r t 0 ⟨le_rfl,zero_le_one⟩
  have e : Q.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨0,hi⟩⟩⟩
  obtain ⟨j,hj,hp⟩ := Q.exists_max_image (fun a => width (F a)) e
  exact ⟨j,liv j (Finset.mem_filter.mp hj).2, fun a ha =>
    ⟨liv a ha,hp a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)⟩⟩

theorem bit_obstruction (P : Program (fun _ => 2)) {r : ℕ→ℝ}
    (hr : ∀ t,r t∈Ico (0:ℝ) 1) (t : ℕ) :
    ∃ i,lives (fibre P r t i) ∧ bitD r t ≤ width (fibre P r t i) := by
  induction t with
  | zero =>
    obtain ⟨i,h,hs⟩ := biggest P hr 0
    have v := spread_initial hs (full_range P r 0)
    norm_num at v
    exact ⟨i,h,by rw [bitD]; linarith⟩
  | succ t ih =>
    obtain ⟨i,hi,hz⟩ := ih
    obtain ⟨j,hj,hs⟩ := biggest P hr (t+1)
    have w := sharp_step (hr t) hi hs (full_range P r (t+1) 0 ⟨le_rfl,zero_le_one⟩)
      (full_range P r (t+1) 1 ⟨zero_le_one,le_rfl⟩) (state_flow P r t i)
    have b := mul_le_mul_of_nonneg_left hz (hr t).1
    refine ⟨j,hj,?_⟩
    rw [bitD,nextBit,keep,fan]
    norm_num at w
    rcases w with v|v
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)

theorem bit_necessary (P : Program (fun _ => 2)) {r : ℕ→ℝ}
    (hr : ∀ t,r t∈Ico (0:ℝ) 1) {T : ℕ} {e : ℝ}
    (ok : accurate P r T e) : bitD r T ≤ 4*e := by
  obtain ⟨i,hi,w⟩ := bit_obstruction P hr T
  have h : slim (fibre P r T i) (4*e) := by
    apply by_report (z:=P.report T i)
    rintro _ ⟨u,hs,hx⟩
    rw [←hs,←hx]
    exact ok u T le_rfl
  exact w.trans (h hi.1).2

end BitLow


section BitUp

def slotBase (i : Fin 2) (d : ℝ) := if i=0 then 0 else 1-d
def slot (i : Fin 2) (d : ℝ) := Icc (slotBase i d) (slotBase i d+d)
def answer (i : Fin 2) (d : ℝ) := prob (slotBase i d+d/2)
def put (r d : ℝ) (i : Fin 2) (u : ℝ) : Fin 2 :=
  if keep r d ≤ fan r d then i else
    if mix r (slotBase i d+d) u ≤ fan r d then 0 else 1

theorem slot_push {i : Fin 2} {x d r u : ℝ} (hr : r∈Ico (0:ℝ) 1)
    (hx : x∈slot i d) (v : x∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    mix r x u ∈ slot (put r d i u) (nextBit r d) := by
  have h1 := mul_le_mul_of_nonneg_left hx.1 hr.1
  have h2 := mul_le_mul_of_nonneg_left hx.2 hr.1
  have vp := mix_box ⟨hr.1,hr.2.le⟩ v hu
  by_cases b : keep r d ≤ fan r d
  · rw [put,ite_eq_left b,nextBit,min_eq_left b]
    have q := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hr.2.le)
    have w := mul_nonneg (sub_nonneg.mpr hr.2.le) hu.1
    unfold mix slot keep slotBase
    unfold slotBase at h1 h2
    unfold mix at vp
    split_ifs at * <;> constructor <;> linarith [vp.1,vp.2]
  · rw [put,ite_eq_right b,nextBit,min_eq_right (le_of_not_ge b)]
    by_cases h : mix r (slotBase i d+d) u≤fan r d
    · rw [ite_eq_left h]
      change mix r x u∈Icc 0 (0+fan r d)
      unfold mix at h
      exact ⟨vp.1,by unfold mix; linarith⟩
    · rw [ite_eq_right h]
      have g : slotBase 1 (fan r d) = 1-fan r d := by simp [slotBase]
      rw [slot,g]
      unfold mix fan at h
      exact ⟨by unfold mix fan; linarith,by linarith [vp.2]⟩

def binary (r : ℕ→ℝ) : Program (fun _ => 2) where
  init u := if u.val≤1/2 then 0 else 1
  write t i u := put (r t) (bitD r t) i u.val
  report t i := answer i (bitD r t)

theorem bit_runs {r : ℕ→ℝ} (hr : ∀ t,r t∈Ico (0:ℝ) 1) (u : StreamX) (t : ℕ) :
    latent r u t ∈ slot (state (binary r) u t) (bitD r t) := by
  induction t with
  | zero =>
    change (u 0).val ∈ slot (if (u 0).val≤1/2 then 0 else 1) (1/2)
    split_ifs <;> simp [slot,slotBase] <;>
      constructor <;> linarith [(u 0).property.1,(u 0).property.2]
  | succ t ih => exact slot_push (hr t) ih (latent_valid hr t u) (u (t+1)).property

theorem slot_accuracy {x d : ℝ} {i : Fin 2} (h : x∈slot i d) :
    |prob x-answer i d| ≤ d/4 := by
  unfold answer prob
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

theorem bit_exact {r : ℕ→ℝ} (hr : ∀ t,r t∈Ico (0:ℝ) 1) {T : ℕ} {e : ℝ} :
    (∃ P : Program (fun _ => 2),accurate P r T e) ↔ (∀ t≤T,bitD r t≤4*e) := by
  constructor
  · rintro ⟨P,ok⟩ t ht
    exact bit_necessary P hr (fun u b hb => ok u b (hb.trans ht))
  · intro h
    refine ⟨binary r,fun u t ht => ?_⟩
    exact (slot_accuracy (bit_runs hr u t)).trans (by linarith [h t ht])

theorem bit_exact_fixed {r : ℝ} (hr : r∈Ico (0:ℝ) 1) {T : ℕ} {e : ℝ} :
    (∃ P : Program (fun _ => 2),accurate P (fun _ => r) T e) ↔
    bitD (fun _ => r) T≤4*e := by
  rw [bit_exact (fun _ => hr)]
  exact ⟨fun h => h T le_rfl,fun h _ ht => (bit_mono hr ht).trans h⟩

theorem initial_choice (r : ℝ) :
    keep r (1/2)≤fan r (1/2) ↔ 2/3≤r := by
  rw [keep_iff]; constructor <;> intro v <;> linarith

theorem no_return {r : ℝ} (hr : r∈Ico (0:ℝ) 1) {t s : ℕ} (ht : t≤s)
    (cut : fan r (bitD (fun _ => r) t)≤keep r (bitD (fun _ => r) t)) :
    fan r (bitD (fun _ => r) s) ≤ keep r (bitD (fun _ => r) s) := by
  have h := mul_le_mul_of_nonneg_left (bit_mono hr ht) hr.1
  unfold fan keep at *
  linarith

theorem holding_length {r : ℝ} {t : ℕ} (cut :
    ∀ j<t,keep r (bitD (fun _ => r) j)≤fan r (bitD (fun _ => r) j)) :
    bitD (fun _ => r) t = 1-r^t/2 := by
  induction t with
  | zero => rw [bitD]; norm_num
  | succ t ih =>
    rw [bitD,nextBit,min_eq_left (cut t (Nat.lt_succ_self t)),keep,
      ih (fun j hj => cut j (Nat.lt_succ_of_lt hj)),pow_succ]
    ring

theorem switch_time {r : ℝ} {t : ℕ} (cut :
    ∀ j<t,keep r (bitD (fun _ => r) j)≤fan r (bitD (fun _ => r) j)) :
    fan r (bitD (fun _ => r) t)≤keep r (bitD (fun _ => r) t) ↔
      r^(t+1)≤2*(1-r) := by
  rw [holding_length cut,pow_succ,fan,keep]
  constructor <;> intro v <;> linarith

end BitUp


section Strong

def fullD (w c : ℝ) := c+(1-c)/w

theorem small_rate {w E r x : ℝ} (hw : 1≤w) (hs : r<1) (hr : w*r≤1) (hx : 0≤x)
    (h : 1-x ≤ w*(E-x) ∨ 1-r ≤ (w-1)*(E-x)) : fullD w x ≤ E := by
  have hp : 0<w := by linarith
  unfold fullD
  rw [←le_sub_iff_add_le',div_le_iff₀ hp]
  rcases h with h|h
  · linarith
  rcases eq_or_lt_of_le hw with he|he
  · subst w
    linarith
  · have p : 0<w-1 := by linarith
    apply (mul_le_mul_iff_right₀ p).mp
    linarith [mul_le_mul_of_nonneg_left h hp.le,mul_nonneg p.le hx]

theorem fullD_inc {w a b : ℝ} (hw : 1≤w) (h : a≤b) : fullD w a ≤ fullD w b := by
  have hp : 0<w := by linarith
  unfold fullD
  field_simp
  linarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr h)]

def dense (W : ℕ→ℕ) (r : ℕ→ℝ) : ℕ→ℝ
| 0 => 1 / (W 0:ℝ)
| t+1 => fullD (W (t+1)) (r t*dense W r t)

theorem strong_obstruction {W : ℕ→ℕ} (P : Program W) {r : ℕ→ℝ}
    (hr : ∀ t,r t∈Ico (0:ℝ) 1) (hw : ∀ t,0<W t)
    (T : ℕ) (rate : ∀ t<T,(W (t+1):ℝ)*r t≤1) :
    ∃ i,lives (fibre P r T i) ∧ dense W r T ≤ width (fibre P r T i) := by
  induction T with
  | zero =>
    obtain ⟨i,h,hs⟩ := biggest P hr 0
    have v := spread_initial hs (full_range P r 0)
    have pos : 0<(W 0:ℝ) := by exact_mod_cast hw 0
    exact ⟨i,h,(div_le_iff₀ pos).mpr (by linarith)⟩
  | succ t ih =>
    obtain ⟨i,hi,hz⟩ := ih (fun j hj => rate j (Nat.lt_succ_of_lt hj))
    obtain ⟨j,hj,hs⟩ := biggest P hr (t+1)
    have w := sharp_step (hr t) hi hs (full_range P r (t+1) 0 ⟨le_rfl,zero_le_one⟩)
      (full_range P r (t+1) 1 ⟨zero_le_one,le_rfl⟩) (state_flow P r t i)
    have sw : 1≤(W (t+1):ℝ) := by exact_mod_cast hw (t+1)
    have b := mul_le_mul_of_nonneg_left hz (hr t).1
    have st := small_rate sw (hr t).2 (rate t (Nat.lt_succ_self _)) (mul_nonneg (hr t).1 (width_nn hi)) w
    exact ⟨j,hj,(fullD_inc sw b).trans st⟩

theorem full_move {n : ℕ} (hn : 0<n) {c a : ℝ} (_hc : 0≤c) (cx : c<1)
    (ha : 0≤a) (he : a+c≤1) :
    ∃ i:Fin n, (i.val:ℝ)*((1-c)/n) ≤ a ∧
      a+c ≤ (i.val:ℝ)*((1-c)/n)+fullD n c := by
  have h : 0<1-c := sub_pos.mpr cx
  let j := digit hn (a/(1-c))
  have q := digit_box hn (show a/(1-c)∈Icc (0:ℝ) 1 from
    ⟨div_nonneg ha h.le,(div_le_iff₀ h).mpr (by linarith)⟩)
  have lo : (j.val:ℝ)≤n*(a/(1-c)) := q.1
  have hi : (n:ℝ)*(a/(1-c))≤(j.val:ℝ)+1 := q.2
  refine ⟨j,?_⟩
  field_simp at lo hi
  unfold fullD
  constructor <;> field_simp <;> linarith

end Strong

end Repair
end
#print axioms Repair.update
#print axioms Repair.prob_box
#print axioms Repair.full_support
#print axioms Repair.mix_box
#print axioms Repair.same_input
#print axioms Repair.equal_suffix
#print axioms Repair.step_perturb
#print axioms Repair.stay
#print axioms Repair.by_report
#print axioms Repair.width_nn
#print axioms Repair.in_hull
#print axioms Repair.image_low
#print axioms Repair.image_high
#print axioms Repair.room_for_image
#print axioms Repair.room_size
#print axioms Repair.into_cell
#print axioms Repair.name_iff
#print axioms Repair.peak_attained
#print axioms Repair.peak_limit
#print axioms Repair.cover_size
#print axioms Repair.first_cover
#print axioms Repair.transport_input
#print axioms Repair.step_cover
#print axioms Repair.left_bound
#print axioms Repair.carries
#print axioms Repair.left_separates
#print axioms Repair.counts
#print axioms Repair.tangent
#print axioms Repair.reciprocal
#print axioms Repair.sum_cost
#print axioms Repair.gain_pos
#print axioms Repair.layers
#print axioms Repair.layers_end
#print axioms Repair.prefix_identical
#print axioms Repair.initial_fibre
#print axioms Repair.state_flow
#print axioms Repair.common_program_lower
#print axioms Repair.uniform_all_times
#print axioms Repair.centre_box
#print axioms Repair.digit_box
#print axioms Repair.rounded
#print axioms Repair.grid_bound
#print axioms Repair.grid_precision
#print axioms Repair.executable
#print axioms Repair.sched_pos
#print axioms Repair.sched_const
#print axioms Repair.sched_le
#print axioms Repair.on_le
#print axioms Repair.bit_box
#print axioms Repair.receipt_distance
#print axioms Repair.near_dist
#print axioms Repair.tick_exact
#print axioms Repair.mix_stable
#print axioms Repair.common_counter
#print axioms Repair.counter_error
#print axioms Repair.counter_limit
#print axioms Repair.common_gain
#print axioms Repair.peak_gain
#print axioms Repair.highest
#print axioms Repair.two_filter_cost
#print axioms Repair.two_filter_enough
#print axioms Repair.local_update
#print axioms Repair.snapshot_gain
#print axioms Repair.gain_window
#print axioms Repair.suffix_nonexpansion
#print axioms Repair.normalizes
#print axioms Repair.perm_sum
#print axioms Repair.step_sum
#print axioms Repair.range_coord
#print axioms Repair.simplex_positive
#print axioms Repair.step_contract
#print axioms Repair.hidden_update
#print axioms Repair.noisy_late_score
#print axioms Repair.coupled_error
#print axioms Repair.projects
#print axioms Repair.project_range
#print axioms Repair.finite_room
#print axioms Repair.spread_initial
#print axioms Repair.sharp_step
#print axioms Repair.keep_iff
#print axioms Repair.bit_range
#print axioms Repair.bit_span
#print axioms Repair.bit_mono
#print axioms Repair.latent_valid
#print axioms Repair.latent_flat
#print axioms Repair.full_range
#print axioms Repair.biggest
#print axioms Repair.bit_obstruction
#print axioms Repair.bit_necessary
#print axioms Repair.slot_push
#print axioms Repair.bit_runs
#print axioms Repair.slot_accuracy
#print axioms Repair.bit_exact
#print axioms Repair.bit_exact_fixed
#print axioms Repair.initial_choice
#print axioms Repair.no_return
#print axioms Repair.holding_length
#print axioms Repair.switch_time
#print axioms Repair.small_rate
#print axioms Repair.fullD_inc
#print axioms Repair.strong_obstruction
#print axioms Repair.full_move

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Inspect
open Real MeasureTheory Set


section TV
variable {I : Type} [Fintype I]

def distPlus (p q : I → ℝ) := ∑ i,max (p i-q i) 0
def eval (p f : I → ℝ) := ∑ i,p i * f i
def bounded (f : I → ℝ) := ∀ i,0≤f i ∧ f i≤1

theorem dist_half (p q : I → ℝ) (h : ∑ i,p i = ∑ i,q i) :
    distPlus p q = (∑ i,|p i-q i|)/2 := by
  have he : 2*distPlus p q = (∑ i,|p i-q i|)+(∑ i,p i)-(∑ i,q i) := by
    unfold distPlus
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases le_total (p i-q i) 0 with hx|hx
    · rw [max_eq_right hx,abs_of_nonpos hx];ring
    · rw [max_eq_left hx,abs_of_nonneg hx];ring
  linarith only [he,h]

theorem dist_gain (p q f : I → ℝ) (hf : bounded f) :
    eval p f - eval q f ≤ distPlus p q := by
  unfold eval distPlus
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [←sub_mul]
  rcases le_total (p i-q i) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (hf i).1).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_right h (hf i).2).trans (le_max_left _ _)

theorem dist_convex (p : I → ℝ) (δ : ℝ) :
    Convex ℝ {q|distPlus p q ≤ δ} := by
  intro q hq r hr a b ha hb hab
  change distPlus p q ≤ δ at hq
  change distPlus p r ≤ δ at hr
  change distPlus p (a • q + b • r) ≤ δ
  calc
    _ ≤ a * distPlus p q + b * distPlus p r := by
      unfold distPlus
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply max_le
      · linarith only [congrArg (fun x => x * p i) hab,
          mul_le_mul_of_nonneg_left (le_max_left (p i-q i) 0) ha,
          mul_le_mul_of_nonneg_left (le_max_left (p i-r i) 0) hb]
      · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
    _ ≤ a*δ + b*δ := add_le_add (mul_le_mul_of_nonneg_left hq ha)
      (mul_le_mul_of_nonneg_left hr hb)
    _ = δ := by rw [← add_mul,hab,one_mul]

theorem dist_closed (p : I → ℝ) (δ : ℝ) :
    IsClosed {q|distPlus p q ≤ δ} := by
  apply isClosed_le _ continuous_const
  unfold distPlus
  exact continuous_finsetSum _ fun i _ => (continuous_const.sub (continuous_apply i)).max continuous_const

variable [DecidableEq I]

def atom (i : I) : I → ℝ := Pi.single i 1

theorem dual_coords (f : StrongDual ℝ (I → ℝ)) (p : I → ℝ) :
    f p = eval p (fun i => f (atom i)) := by
  have h : p = ∑ i,p i • atom i := by
    funext j
    simp [Finset.sum_apply,atom,Pi.single_apply]
  conv_lhs => rw [h,map_sum]
  simp [eval]

theorem dist_perturb (p : I → ℝ) (i : I) (s : ℝ) :
    distPlus p (p - s • atom i) = max s 0 := by
  unfold distPlus
  rw [Finset.sum_eq_single i]
  · simp [atom]
  · intro j _ hji
    simp [atom,hji]
  · simp

variable [Nonempty I]

theorem separator {p : I → ℝ} {D : Set (I → ℝ)} {δ : ℝ} (hd : 0≤δ)
    (h₀ : D.Nonempty) (hc : Convex ℝ D) (hk : IsCompact D)
    (h : ¬ ∃ q ∈ D, distPlus p q ≤ δ) :
    ∃ f : I → ℝ,bounded f ∧ ∀ q ∈ D,δ < eval p f - eval q f := by
  classical
  have hj : Disjoint D {q|distPlus p q ≤ δ} :=
    Set.disjoint_left.mpr fun q hq hq' => h ⟨q,hq,hq'⟩
  obtain ⟨g,u,v,ha,hb,hw⟩ := geometric_hahn_banach_compact_closed hc hk
    (dist_convex p δ) (dist_closed p δ) hj
  have hgen (i : I) (s : ℝ) (hs : s≤δ) : v < g p - s*g (atom i) := by
    have hp : p - s • atom i ∈ {q|distPlus p q ≤ δ} := by
      change distPlus p (p - s • atom i) ≤ δ
      rw [dist_perturb]; exact max_le hs hd
    simpa only [map_sub,map_smul,smul_eq_mul] using hw _ hp
  have hg (i : I) : 0≤g (atom i) := by
    by_contra! hn
    have hpos : 0 < g p - v := by linarith only [hgen i 0 hd]
    have hs : (g p - v) / g (atom i) ≤ δ :=
      (div_nonpos_of_nonneg_of_nonpos hpos.le hn.le).trans hd
    have ht := hgen i _ hs
    rw [div_mul_cancel₀ _ hn.ne,sub_sub_cancel] at ht
    exact (lt_irrefl _ ht)
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => g (atom i))
     Finset.univ_nonempty
  have hp : 0<g (atom j) := by
    by_contra! hn
    obtain ⟨q,hq⟩ := h₀
    have hz (i : I) : g (atom i) = 0 := le_antisymm ((hm i (Finset.mem_univ _)).trans hn) (hg i)
    have hz' (r : I → ℝ) : g r = 0 := by rw [dual_coords];simp [eval,hz]
    linarith only [hz' p,hz' q,ha q hq,hgen j 0 hd,hb]
  let f (i : I) := g (atom i) / g (atom j)
  have he (r : I → ℝ) : eval r f = g r / g (atom j) := by
    conv_rhs => rw [dual_coords g r]
    simp [f,eval,Finset.sum_div,mul_div_assoc]
  refine ⟨f,fun i => ⟨div_nonneg (hg i) hp.le,
    (div_le_one hp).mpr (hm i (Finset.mem_univ _))⟩,?_⟩
  intro q hq
  rw [he,he,←sub_div,lt_div_iff₀ hp]
  linarith only [ha q hq,hb,hgen j δ le_rfl]

theorem all_scores_iff {S D : Set (I → ℝ)} {δ : ℝ} (hd : 0≤δ)
    (h₀ : D.Nonempty) (hc : Convex ℝ D) (hk : IsCompact D) :
    (∀ f,bounded f → ∀ p ∈ S,∃ q ∈ D,eval p f-eval q f ≤ δ) ↔
    (∀ p ∈ S,∃ q ∈ D,distPlus p q ≤ δ) := by
  constructor
  · intro h p hp
    by_contra he
    obtain ⟨f,hf,hs⟩ := separator hd h₀ hc hk he
    obtain ⟨q,hq,ht⟩ := h f hf p hp
    exact (hs q hq).not_ge ht
  · intro h f hf p hp
    obtain ⟨q,hq,ht⟩ := h p hp
    exact ⟨q,hq,(dist_gain p q f hf).trans ht⟩

end TV


section Pack
variable {r b : ℕ}

def boxAt (b : ℕ) (x : ℝ) (k : Fin b) :=
  4 * k.val ≤ b * (x+2) ∧ (b:ℝ) * (x+2) ≤ 4 * (k.val+1:ℝ)

theorem box_exists (hb : 0 < b) {x : ℝ} (hx : -2 ≤ x) (hy : x ≤ 2) :
    ∃ k : Fin b, boxAt b x k := by
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  rcases lt_or_eq_of_le hy with h|rfl
  · let t := (b:ℝ)*(x+2)/4
    have ht : 0 ≤ t := div_nonneg (mul_nonneg hbr.le (by linarith)) (by norm_num)
    have ht' : t < b := by
      unfold t
      nlinarith only [mul_lt_mul_of_pos_left h hbr]
    refine ⟨⟨⌊t⌋₊,(Nat.floor_lt ht).mpr ht'⟩,?_⟩
    have hlo := Nat.floor_le ht
    have hhi := Nat.lt_floor_add_one t
    unfold boxAt
    dsimp [t] at *
    constructor <;> linarith only [hlo,hhi]
  · refine ⟨⟨b-1,by omega⟩,?_⟩
    unfold boxAt
    dsimp
    rw [Nat.cast_sub hb,Nat.cast_one]
    constructor <;> linarith

theorem shared_box {k : Fin b} {x y u v : ℝ}
    (hx : boxAt b (x+u) k) (hy : boxAt b (y+v) k) :
    (b:ℝ)^2 * ((x-y)*(u-v)) ≤ 4 := by
  unfold boxAt at *
  have h₁ : -4 ≤ b * ((x+u)-(y+v)) := by linarith only [hx.1,hy.2]
  have h₂ : b * ((x+u)-(y+v)) ≤ 4 := by linarith only [hx.2,hy.1]
  have aux := mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)
  nlinarith only [aux,sq_nonneg ((b:ℝ)*(x-y-u+v))]

def line (x v : Fin r → ℝ) (a : ℝ) := a + ∑ j,x j*v j

theorem regret_identity (x y u v : Fin r → ℝ) (a c : ℝ) :
    line x u a - line x v c + (line y v c - line y u a) =
      ∑ j,(x j-y j)*(u j-v j) := by
  unfold line
  simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib]
  ring

theorem co_located (hb : 0<b) {x y u v : Fin r → ℝ} {a c : ℝ}
    (h : ∀ j,∃ k : Fin b, boxAt b (x j+u j) k ∧ boxAt b (y j+v j) k)
    (hopt : line y u a ≤ line y v c) :
    line x u a ≤ line x v c + 4*r/(b:ℝ)^2 := by
  have he : (b:ℝ)^2 * (∑ j,(x j-y j)*(u j-v j)) ≤ 4*r := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _j : Fin r,(4:ℝ) := Finset.sum_le_sum fun j _ => by
        obtain ⟨_,hx,hy⟩ := h j
        exact shared_box hx hy
      _ = 4*r := by simp [mul_comm]
  rw [← regret_identity x y u v a c] at he
  have hbr : (0:ℝ)<(b:ℝ)^2 := by positivity
  rw [←sub_le_iff_le_add',le_div_iff₀ hbr]
  linarith only [he,mul_le_mul_of_nonneg_left hopt hbr.le]

theorem compress_menu {I : Type} [Nonempty I]
    (x v : I → Fin r → ℝ) (a : I → ℝ) (hb : 0<b)
    (hbnd : ∀ i j,-2 ≤ x i j+v i j ∧ x i j+v i j ≤ 2)
    (hopt : ∀ i j,line (x i) (v j) (a j) ≤ line (x i) (v i) (a i)) :
    ∃ (enc : I → (Fin r → Fin b)) (rep : (Fin r → Fin b) → I),
    ∀ i, line (x i) (v i) (a i) ≤
         line (x i) (v (rep (enc i))) (a (rep (enc i))) + 4*r/(b:ℝ)^2 := by
  have h (i : I) (j : Fin r) :
      ∃ k : Fin b,boxAt b (x i j+v i j) k :=
    box_exists hb (hbnd i j).1 (hbnd i j).2
  choose enc he using h
  refine ⟨enc,Function.invFun enc,fun i => co_located hb ?_ (hopt _ _)⟩
  intro j
  refine ⟨enc i j,he i j,?_⟩
  have h' := he (Function.invFun enc (enc i)) j
  rw [Function.invFun_eq (show ∃ z,enc z=enc i from ⟨i,rfl⟩)] at h'
  exact h'

theorem menu_size (r b : ℕ) :
    Fintype.card (Fin r → Fin b) = b^r := by simp

theorem averaged_error {I : Type} [Fintype I] (weight f g : I → ℝ) (δ : ℝ)
    (hw : ∀ i, 0≤weight i) (hn : ∑ i,weight i = 1)
    (h : ∀ i,f i ≤ g i + δ) :
    eval weight f ≤ eval weight g + δ := by
  calc
    _ ≤ ∑ i,weight i * (g i + δ) := Finset.sum_le_sum fun i _ =>
       mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = _ := by simp [eval,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hn]

theorem transfer (largeP largeQ smallP smallQ Δ δ : ℝ)
    (hp : largeP ≤ smallP + δ) (hq : smallQ ≤ largeQ)
    (h : smallP - smallQ ≤ Δ) : largeP - largeQ ≤ Δ + δ := by linarith

end Pack



section Lower
variable {I H D : Type} [Fintype I] [Fintype H] [Fintype D]

def sq (p q : H → ℝ) := ∑ i,(p i-q i)^2
def proper (q : H → ℝ) (x : H) := 1/2 + q x - (∑ i,(q i)^2)/2

theorem proper_interval {q : H → ℝ} (hq : ∀ i,0≤q i) (hs : ∑ i,q i=1)
    (x : H) : 0 ≤ proper q x ∧ proper q x ≤ 1 := by
  have h1 (i : H) : q i ≤ 1 := hs ▸ (Finset.single_le_sum
    (f:=q) (fun k _ => hq k) (Finset.mem_univ i))
  have h2 : ∑ i,(q i)^2 ≤ 1 :=
    (Finset.sum_le_sum fun i _ => show (q i)^2 ≤ q i from by
      nlinarith only [mul_le_mul_of_nonneg_left (h1 i) (hq i)]).trans_eq hs
  have h3 : (q x)^2 ≤ ∑ i,(q i)^2 := Finset.single_le_sum
    (f:=fun i => (q i)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ x)
  unfold proper
  constructor <;> linarith only [h2,h3,hq x,sq_nonneg (1-q x)]

theorem proper_regret (p q : H → ℝ) (h : ∑ i,p i = 1) :
    eval p (proper p) - eval p (proper q) = sq p q / 2 := by
  let c := ((∑ i,(q i)^2) - (∑ i,(p i)^2))/2
  have he : eval p (proper p) - eval p (proper q) =
            (∑ i,p i*(p i-q i)) + (∑ i,p i)*c := by
    unfold eval
    rw [←Finset.sum_sub_distrib,Finset.sum_mul,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold proper c;ring
  rw [he,h,one_mul]
  dsimp [c,sq]
  rw [←Finset.sum_sub_distrib, Finset.sum_div,Finset.sum_div,
     ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem one_coord (p q : H → ℝ) (j : H) (d : ℝ)
    (h : d^2 ≤ (p j-q j)^2) : d^2 ≤ sq p q :=
  h.trans (Finset.single_le_sum (f:=fun i => (p i-q i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

theorem spacing (i j : ℕ) (d a : ℝ) (h : i≠j) :
    d^2 ≤ (a+d*i-(a+d*j))^2 := by
  have hh : (1:ℝ) ≤ ((i:ℝ) - j)^2 := by
    rcases lt_or_gt_of_ne h with h|h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      nlinarith
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg d)]

theorem too_few {pred : I → D} {read : D → I} [DecidableEq I]
    (loss : I → ℝ) (d : ℝ) (h : ∀ i,0≤loss i)
    (h' : ∀ i,read (pred i) ≠ i → d^2/2 ≤ loss i) :
    ((Fintype.card I:ℝ) - Fintype.card D) * (d^2/2) ≤ ∑ i,loss i := by
  let f := Finset.univ.image read
  have hc : (f.card:ℝ) ≤ Fintype.card D := by
    exact_mod_cast (show f.card ≤ Fintype.card D from Finset.card_image_le.trans_eq
      Finset.card_univ)
  have hh : ∀ i : I,(d^2/2) - (if i∈f then d^2/2 else 0) ≤ loss i := by
    intro i
    by_cases hi : i∈f
    · simp [hi,h]
    · rw [ite_eq_right hi,sub_zero]
      exact h' i fun he => hi (Finset.mem_image.mpr ⟨pred i,Finset.mem_univ _,he⟩)
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => hh i))
  rw [Finset.sum_sub_distrib, ←Finset.sum_filter]
  have hf : Finset.univ.filter (fun i => i∈f) = f := by ext;simp
  rw [hf]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hc (by positivity)) _

theorem grid_deficit [DecidableEq I] (p : I → H → ℝ)
    (pred : I → D) (read : D → I) (δ : ℝ)
    (hs : ∀ i,∑ j,p i j=1)
    (hp : ∀ i j,i≠j → δ^2 ≤ sq (p i) (p j))
    (hn : 2*Fintype.card D ≤ Fintype.card I) :
    Fintype.card I * (δ^2/4) ≤
      ∑ i,(eval (p i) (proper (p i)) - eval (p i) (proper (p (read (pred i))))) := by
  simp_rw [proper_regret _ _ (hs _)]
  have hh : (2:ℝ)*Fintype.card D ≤ Fintype.card I := by exact_mod_cast hn
  refine le_trans ?_ (too_few (pred:=pred) (read:=read) _ δ ?_ ?_)
  · nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg δ)]
  · exact fun i => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  · exact fun i hi => div_le_div_of_nonneg_right (hp i _ (Ne.symm hi)) (by norm_num)

omit [Fintype I] [Fintype D] in
theorem follow_decision (vote : I → D) (gain : I → D → ℝ) :
    ∃ (compress : I → D) (decide : D → D),
    ∀ i,gain i (decide (compress i)) = gain i (vote i) :=
  ⟨vote,id,fun _ => rfl⟩

end Lower


section Sensor
variable {Y R X A : Type}

def kernel [Fintype Y] [DecidableEq Y] (κ v : ℝ) (t y : Y) : ℝ :=
   (1 - κ*v) / Fintype.card Y + if t=y then κ*v else 0

def quality (n : ℕ) (κ v : ℝ) := 1/(n:ℝ) + κ*(1-1/(n:ℝ))*v

theorem kernel_pos [Fintype Y] [DecidableEq Y] [Nonempty Y] {κ v : ℝ}
    (hk : 0≤κ) (hk' : κ<1) (hv : 0≤v) (hv' : v≤1) (t y : Y) :
    0 < kernel κ v t y := by
  have ht : κ*v<1 := by nlinarith
  have hh : 0 < (1-κ*v) / (Fintype.card Y : ℝ) :=
    div_pos (sub_pos.mpr ht) (by exact_mod_cast Fintype.card_pos)
  unfold kernel
  exact add_pos_of_pos_of_nonneg hh (by split <;> positivity)

theorem kernel_sums [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (κ v : ℝ) (y : Y) :
    (∑ t,kernel κ v t y) = 1 ∧ (∑ t,kernel κ v y t) = 1 := by
  have h : (Fintype.card Y : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast (Fintype.card_pos (α:=Y)))
  constructor <;> simp [kernel,Finset.sum_add_distrib] <;> field_simp <;> ring

theorem kernel_match [Fintype Y] [DecidableEq Y]
    (κ v : ℝ) (t : Y) : kernel κ v t t = quality (Fintype.card Y) κ v := by
  simp only [kernel,ite_true,quality]; ring

theorem kernel_upper [Fintype Y] [DecidableEq Y]
    {κ v : ℝ} (hk : 0≤κ) (hv : 0≤v) (t y : Y) :
    kernel κ v t y ≤ quality (Fintype.card Y) κ v := by
  rw [←kernel_match _ _ y]
  simp only [kernel,ite_true]
  split <;> linarith only [mul_nonneg hk hv]

theorem product_kernel [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype R] [DecidableEq R] (κ : ℝ) (v : R → ℝ) (y : R → Y) :
    (∑ t : R → Y, ∏ r,kernel κ (v r) (t r) (y r))=1 ∧
    (∑ t : R → Y, ∏ r,kernel κ (v r) (y r) (t r))=1 := by
  constructor
  · rw [← Fintype.prod_sum (κ:=fun _ : R => Y) (fun r u => kernel κ (v r) u (y r))]
    simp [(kernel_sums κ (v _) (y _)).1]
  · rw [← Fintype.prod_sum (κ:=fun _ : R => Y) (fun r u => kernel κ (v r) (y r) u)]
    simp [(kernel_sums κ (v _) (y _)).2]

theorem marginal [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype R] [DecidableEq R] (κ : ℝ) (v : R → ℝ) (y : R → Y) (i : R) (z : Y) :
    (∑ t : R → Y, if t i = z then ∏ r,kernel κ (v r) (t r) (y r) else 0) =
    kernel κ (v i) z (y i) := by
  let g := fun r (u : Y) => if r=i ∧ u≠z then (0:ℝ) else kernel κ (v r) u (y r)
  calc
    _ = ∑ t : R → Y, ∏ r,g r (t r) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases ht : t i=z
      · rw [ite_eq_left ht]
        refine Finset.prod_congr rfl (fun r _ => ?_)
        by_cases hr : r=i
        · simp [g,hr,ht]
        · simp [g,hr]
      · rw [ite_eq_right ht]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,ht])).symm
    _ = ∏ r,∑ t,g r t := (Fintype.prod_sum (κ:=fun _ : R => Y) g).symm
    _ = _ := by
      rw [Finset.prod_eq_single i]
      · rw [Finset.sum_eq_single z]
        · simp [g]
        · intro t _ h; simp [g,h]
        · simp
      · intro r _ h
        simpa only [g,h,false_and,ite_false] using (kernel_sums κ (v r) (y r)).1
      · simp

theorem avg_quality [Fintype X] (p u : X → ℝ) (κ : ℝ) (n : ℕ)
    (hp : ∑ x,p x=1) :
    eval p (fun x => quality n κ (u x)) = quality n κ (eval p u) := by
  let c := κ*(1-1/(n:ℝ))
  calc
    _ = (∑ x,p x)*(1/(n:ℝ)) + c * eval p u := by
      unfold eval
      rw [Finset.sum_mul, Finset.mul_sum,←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun _ _ => ?_)
      unfold quality c;ring
    _ = _ := by rw [hp,one_mul];rfl

theorem any_report [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (v : A → R → X → ℝ) (y : R → Y)
    {κ top : ℝ} (hk : 0≤κ) (hn : 1 ≤ (Fintype.card Y:ℝ))
    (hp : ∑ x,p x=1) (hp' : ∀ x,0≤p x)
    (hv : ∀ a r x,0≤v a r x) (ht : ∀ a r,eval p (v a r) ≤ top)
    (a : A) (r : R) (z : Y) :
    eval p (fun x => kernel κ (v a r x) z (y r)) ≤ quality (Fintype.card Y) κ top := by
  calc
    _ ≤ eval p (fun x => quality (Fintype.card Y) κ (v a r x)) := by
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (kernel_upper hk (hv a r x) z (y r)) (hp' x)
    _ = quality (Fintype.card Y) κ (eval p (v a r)) := avg_quality _ _ _ _ hp
    _ ≤ _ := by
      unfold quality
      exact add_le_add_right (mul_le_mul_of_nonneg_left (ht a r) (mul_nonneg hk
        (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hn |>.trans_eq
          (by norm_num))))) _

theorem matching_report [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (v : A → R → X → ℝ) (y : R → Y)
    (κ : ℝ) (hp : ∑ x,p x=1) (a : A) (r : R) :
    eval p (fun x => kernel κ (v a r x) (y r) (y r)) =
      quality (Fintype.card Y) κ (eval p (v a r)) := by
  simp_rw [kernel_match]
  exact avg_quality _ _ _ _ hp

theorem binary_probe (s t : ℝ) : quality 2 (1/2) s - quality 2 (1/2) t = (s-t)/4 := by
  norm_num [quality]
  ring

end Sensor



section Hull
variable {I : Type} [Fintype I]

theorem select_raw {D : Set (I → ℝ)} (p : I → ℝ) {q : I → ℝ}
    (hq : q ∈ convexHull ℝ D) :
    ∃ y ∈ D,eval q p ≤ eval y p := by
  by_contra! hn
  have h : Convex ℝ {y : I → ℝ|eval y p<eval q p} := by
    intro x hx z hz a b ha hb hab
    change eval x p<eval q p at hx
    change eval z p<eval q p at hz
    have he : eval (a • x+b • z) p = a*eval x p+b*eval z p := by
      unfold eval
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    change eval (a • x + b • z) p < eval q p
    rw [he]
    rcases lt_or_eq_of_le ha with ha'|rfl
    · linarith only [mul_lt_mul_of_pos_left hx ha',mul_le_mul_of_nonneg_left hz.le hb,
        congrArg (fun z => z*eval q p) hab]
    · simp only [zero_add] at hab
      simpa [hab]
  have he : eval q p<eval q p :=
    (convexHull_min (fun y hy => hn y hy) h) hq
  exact (lt_irrefl _ he)

theorem raw_score_iff [Nonempty I] [DecidableEq I]
    {S D : Set (I → ℝ)} {δ : ℝ} (hd : 0≤δ) (hne : D.Nonempty) (hf : D.Finite) :
    (∀ f,bounded f → ∀ p ∈ S,∃ q ∈ D,eval p f - eval q f ≤ δ) ↔
    (∀ p ∈ S,∃ q ∈ convexHull ℝ D,distPlus p q ≤ δ) := by
  rw [←all_scores_iff hd (hne.mono (subset_convexHull ℝ D))
    (convex_convexHull ℝ D) (hf.isCompact_convexHull ℝ)]
  constructor
  · intro h f hbf p hp
    obtain ⟨q,hq,he⟩ := h f hbf p hp
    exact ⟨q,subset_convexHull ℝ D hq,he⟩
  · intro h f hbf p hp
    obtain ⟨q,hq,he⟩ := h f hbf p hp
    obtain ⟨y,hy,hh⟩ := select_raw f hq
    exact ⟨y,hy,by linarith⟩

end Hull

section Experiment
variable {I H J X : Type}
def packet [Fintype I] [DecidableEq J] (E : I → X → ℝ) (f : I → J) :
    X × J → ℝ := fun k => ∑ i,if f i=k.2 then E i k.1 else 0

def bill [Fintype I] [Fintype X]
    (E : I → X → ℝ) (f : I → J) (U : J → X → ℝ) :=
  ∑ i,eval (E i) (U (f i))

theorem packet_eval [Fintype I] [Fintype X] [Fintype J] [DecidableEq J]
    (E : I → X → ℝ) (f : I → J) (g : X × J → ℝ) :
    eval (packet E f) g = bill E f (fun j x => g (x,j)) := by
  unfold bill eval packet
  rw [Fintype.sum_prod_type,Finset.sum_comm (f:=fun i x => E i x*g (x,f i))]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [ite_mul]

def decisions [Fintype I] (S : Set (I → X → ℝ)) (J : Type) [DecidableEq J] :=
  {v : X × J → ℝ|∃ E ∈ S,∃ f : I → J,packet E f=v}

def enough [Fintype I] [Fintype H] [Fintype X]
    (S : Set (I → X → ℝ)) (D : Set (H → X → ℝ)) (J : Type) (ε : ℝ) :=
  ∀ U : J → X → ℝ,(∀ j,bounded (U j)) →
    ∀ E ∈ S,∀ f : I → J,∃ F ∈ D,∃ g : H → J,bill E f U - bill F g U ≤ ε

theorem packets_iff [Fintype I] [Fintype H] [Fintype X]
    [Fintype J] [DecidableEq J] [DecidableEq X] [Nonempty J] [Nonempty X]
    (S : Set (I → X → ℝ)) {D : Set (H → X → ℝ)}
    (hd : (decisions D J).Nonempty) (hf : (decisions D J).Finite) {ε : ℝ} (he : 0≤ε) :
    enough S D J ε ↔
    (∀ p ∈ decisions S J,∃ q ∈ convexHull ℝ (decisions D J),distPlus p q ≤ ε) := by
  rw [←raw_score_iff he hd hf]
  constructor
  · rintro h v hv _ ⟨E,hE,f,rfl⟩
    obtain ⟨F,hF,g,hg⟩ := h (fun j x => v (x,j)) (fun j x => hv (x,j)) E hE f
    refine ⟨packet F g,⟨F,hF,g,rfl⟩,?_⟩
    rw [packet_eval,packet_eval]
    exact hg
  · intro h U hU E hE f
    obtain ⟨_,⟨F,hF,g,rfl⟩,hg⟩ := h (fun t => U t.2 t.1) (fun t => hU _ _) (packet E f)
      ⟨E,hE,f,rfl⟩
    rw [packet_eval,packet_eval] at hg
    exact ⟨F,hF,g,hg⟩

def chart [Fintype I] [Fintype X] (E : I → X → ℝ) (r : ℕ) : Prop :=
  ∃ (mass : I → ℝ) (x : I → Fin r → ℝ) (v : (X → ℝ) → Fin r → ℝ)
    (a : (X → ℝ) → ℝ),
    (∀ i,0≤mass i) ∧ (∑ i,mass i = 1) ∧
    (∀ i k,-1 ≤ x i k ∧ x i k ≤ 1) ∧
    (∀ u,bounded u → ∀ k,-1 ≤ v u k ∧ v u k ≤ 1) ∧
    ∀ i u,bounded u → eval (E i) u = mass i * line (x i) (v u) (a u)

theorem thin_one [Fintype I] [Nonempty I] [Fintype X] [Fintype J] [Nonempty J]
    {E : I → X → ℝ} {r b : ℕ} (hb : 0<b) (h : chart E r)
    (f : I → J) (U : J → X → ℝ) (hu : ∀ j,bounded (U j)) :
    ∃ (enc : I → (Fin r → Fin b)) (read : (Fin r → Fin b) → J),
    bill E f U ≤ bill E enc (U ∘ read) + 4*r/(b:ℝ)^2 := by
  obtain ⟨m,x,v,a,hm,hn,hx,hv,he⟩ := h
  let G i j := line (x i) (v (U j)) (a (U j))
  have hbest (i : I) : ∃ j,∀ k,G i k ≤ G i j := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (G i) Finset.univ_nonempty
    exact ⟨j,fun k => hj _ (Finset.mem_univ _)⟩
  choose best opt using hbest
  obtain ⟨enc,rep,hrep⟩ := compress_menu x (fun i => v (U (best i))) (fun i => a (U (best i))) hb
    (fun i k => by
      have h1 := hx i k
      have h2 := hv (U (best i)) (hu _) k
      exact ⟨by linarith,by linarith⟩) (fun i j => opt i (best j))
  refine ⟨enc,best ∘ rep,?_⟩
  have hs := averaged_error m (fun i => G i (f i)) (fun i => G i (best (rep (enc i))))
    (4*r/(b:ℝ)^2) hm hn (fun i => (opt i (f i)).trans (hrep i))
  unfold bill
  simp only [Function.comp_apply]
  simp_rw [he _ _ (hu _)]
  exact hs

theorem all_widths [Fintype I] [Nonempty I] [Fintype H] [Fintype X] [Fintype J] [Nonempty J]
    {S : Set (I → X → ℝ)} {D : Set (H → X → ℝ)}
    {r b : ℕ} {ε : ℝ} (hb : 0<b) (hc : ∀ E ∈ S,chart E r)
    (hs : enough S D (Fin r → Fin b) ε) :
    enough S D J (ε + 4*r/(b:ℝ)^2) := by
  intro U hu E hE f
  obtain ⟨enc,read,hv⟩ := thin_one hb (hc E hE) f U hu
  obtain ⟨F,hF,g,hg⟩ := hs (U ∘ read) (fun j => hu _) E hE enc
  exact ⟨F,hF,read ∘ g,by
    have he : bill F (read ∘ g) U = bill F g (U ∘ read) := rfl
    rw [he];linarith only [hv,hg]⟩

end Experiment



section Grid
variable {I X D : Type}

def rebin [Fintype I] [DecidableEq D] (E : I → X → ℝ) (f : I → D) (d : D) (x : X) :=
  ∑ i,if f i=d then E i x else 0

def all_bins [Fintype I] (E : I → X → ℝ) (D : Type) [DecidableEq D] :=
  Set.range (rebin (D:=D) E)

theorem rebin_bill [Fintype X] [Fintype I] [Fintype D] [DecidableEq D] {J : Type}
    (E : I → X → ℝ) (f : I → D) (read : D → J) (U : J → X → ℝ) :
    bill (rebin E f) read U = bill E (read ∘ f) U := by
  have h := packet_eval E f (fun t => U (read t.2) t.1)
  rw [←show bill E (fun j => read (f j)) U =
     bill E (read ∘ f) U from rfl]
  change eval (packet E f) (fun t => U (read t.2) t.1) = bill E (fun j => read (f j)) U at h
  rw [←h]
  unfold bill eval
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem small_exact [Fintype X] [Fintype I] [Fintype D] [DecidableEq D]
    (E : I → X → ℝ) :
    enough {E} (all_bins E D) D 0 := by
  rintro U _ E' hi f
  have he : E'=E := hi
  subst E'
  refine ⟨rebin E f,⟨f,rfl⟩,id,?_⟩
  rw [rebin_bill,show id ∘ f = f from rfl,sub_self]

def uniformE [Fintype I] (p : I → X → ℝ) (i : I) (x : X) :=
   p i x / Fintype.card I

theorem uniform_eval [Fintype X] [Fintype I] {J : Type} (p : I → X → ℝ)
    (f : I → J) (U : J → X → ℝ) :
    bill (uniformE p) f U = (∑ i,eval (p i) (U (f i))) / Fintype.card I := by
  simp [bill,eval,uniformE,div_mul_eq_mul_div,Finset.sum_div]

theorem large_fail [Fintype X] [Fintype I] [Nonempty I]
    [Fintype D] [DecidableEq D] [DecidableEq I]
    (p : I → X → ℝ) {δ ε : ℝ}
    (h₀ : ∀ i j,0≤p i j) (hs : ∀ i,∑ j,p i j=1)
    (hp : ∀ i j,i≠j → δ^2 ≤ sq (p i) (p j))
    (hn : 2*Fintype.card D ≤ Fintype.card I) (hε : ε < δ^2/4) :
    ¬ enough {uniformE p} (all_bins (uniformE p) D) I ε := by
  intro hf
  obtain ⟨_,⟨pred,rfl⟩,read,hr⟩ := hf (fun j => proper (p j))
    (fun j => proper_interval (h₀ j) (hs j)) (uniformE p) (by simp) id
  rw [rebin_bill,uniform_eval,uniform_eval,← sub_div,← Finset.sum_sub_distrib] at hr
  have hc : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have he := (div_le_iff₀ hc).mp hr
  have hh := grid_deficit p pred read δ hs hp hn
  simp only [id_eq,Function.comp_apply] at he
  linarith only [he,hh,mul_lt_mul_of_pos_left hε hc]

variable {r b : ℕ}
def stride (r b : ℕ) := 1 / (4*(r:ℝ)*b)
def coord (i : Fin r → Fin b) (k : Fin r) :=
  1 / (4*(r:ℝ)) + stride r b * (i k).val

def grid (i : Fin r → Fin b) : Option (Fin r) → ℝ
  | none => 1 - ∑ k,coord i k
  | some k => coord i k

theorem grid_norm (i : Fin r → Fin b) : ∑ j,grid i j=1 := by
  rw [Fintype.sum_option]
  simp [grid]

theorem grid_pos (hr : 0<r) (hb : 0<b) (i : Fin r → Fin b) (j : Option (Fin r)) :
    0 < grid i j := by
  cases j with
  | some k => unfold grid coord stride; positivity
  | none =>
    have hr' : (0:ℝ)<r := by exact_mod_cast hr
    have hb' : (0:ℝ)<b := by exact_mod_cast hb
    have h : ∑ k,coord i k ≤ 1/2 := by
      calc
        _ ≤ ∑ _ : Fin r,1 / (2*(r:ℝ)) := by
          apply Finset.sum_le_sum
          intro k _
          have hk : ((i k).val:ℝ) < b := by exact_mod_cast (i k).isLt
          unfold coord stride
          field_simp
          linarith
        _ = _ := by simp [hr'.ne']
    rw [grid]
    linarith

theorem grid_sep (i j : Fin r → Fin b) (h : i≠j) :
    (stride r b)^2 ≤ sq (grid i) (grid j) := by
  have h' : ∃ k,(i k).val ≠ (j k).val := by
    by_contra! hi
    exact h (funext (fun k => Fin.ext (hi k)))
  obtain ⟨k,hk⟩ := h'
  apply one_coord _ _ (some k)
  exact spacing _ _ _ _ hk

theorem lower_instance (hr : 0<r) (hb : 0<b)
    [Fintype D] [DecidableEq D]
    (hn : 2*Fintype.card D ≤ b^r) :
    let E := uniformE (grid (r:=r) (b:=b))
    enough {E} (all_bins E D) D 0 ∧ ∀ ε < (stride r b)^2/4,
      ¬ enough {E} (all_bins E D) (Fin r → Fin b) ε := by
  let _ : NeZero b := ⟨hb.ne'⟩
  refine ⟨small_exact _,fun ε hε =>
    large_fail grid (fun i j => (grid_pos hr hb i j).le) grid_norm grid_sep ?_ hε⟩
  rwa [menu_size]

end Grid



section Anchors
variable {I X H J : Type} {r b : ℕ}

theorem bounded_mean [Fintype X] {p : X → ℝ} (hp : ∀ x,0≤p x) (hn : ∑ x,p x=1)
    {u : X → ℝ} (hu : bounded u) : 0 ≤ eval p u ∧ eval p u ≤ 1 := by
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hu i).1,
    (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hp i) (hu i).2)).trans_eq hn⟩

theorem anchor_chart [Fintype I] [Fintype X] (E : I → X → ℝ)
    (p : Option (Fin r) → X → ℝ) (m : I → ℝ) (z : I → Fin r → ℝ)
    (hp : ∀ i j,0≤p i j) (hp' : ∀ i,∑ j,p i j=1)
    (hm : ∀ i,0≤m i) (hm' : ∑ i,m i=1) (hz : ∀ i k,-1≤z i k ∧ z i k≤1)
    (hs : ∀ i x,E i x=m i*(p none x + ∑ j,z i j*(p (some j) x-p none x))) :
    chart E r := by
  refine ⟨m,z,(fun u j => eval (p (some j)) u - eval (p none) u),
    eval (p none),hm,hm',hz,?_,?_⟩
  · intro u hu j
    have h₁ := bounded_mean (hp (some j)) (hp' _) hu
    have h₂ := bounded_mean (hp none) (hp' _) hu
    constructor <;> linarith
  · intro i u _
    unfold eval line
    simp_rw [hs, mul_assoc (m i)]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [add_mul, Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem audit_bridge [Fintype I] [Nonempty I] [Fintype H] [Fintype X] [Nonempty X]
    [DecidableEq X] [Fintype J] [Nonempty J]
    {S : Set (I → X → ℝ)} {D : Set (H → X → ℝ)}
    {ε : ℝ} (hb : 0<b) (he : 0≤ε) (hc : ∀ E ∈ S,chart E r)
    (hd : (decisions D (Fin r → Fin b)).Nonempty)
    (hf : (decisions D (Fin r → Fin b)).Finite)
    (h : ∀ p ∈ decisions S (Fin r → Fin b),
      ∃ q ∈ convexHull ℝ (decisions D (Fin r → Fin b)),distPlus p q ≤ ε) :
    enough S D J (ε + 4*r/(b:ℝ)^2) := by
  let _ : NeZero b := ⟨hb.ne'⟩
  exact all_widths hb hc ((packets_iff S hd hf he).mpr h)

end Anchors


section Ordered

def scoreLine (N i x : ℝ) := 1-i*(i+1)/(N*(N-1)) + (-1+2*i/(N-1))*x

theorem line_range {N i : ℝ} (hn : 1<N) (hi : 0≤ i) (hi' : i ≤ N-1) :
    0≤scoreLine N i 0 ∧ scoreLine N i 0≤1 ∧ 0≤scoreLine N i 1 ∧ scoreLine N i 1≤1 := by
  have h : 0 < N := by linarith
  have hh : 0 < N-1 := by linarith
  have h₁ := mul_nonneg (sub_nonneg.mpr hi') (show 0 ≤ N+i by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hi') (show 0 ≤ N-i by linarith)
  unfold scoreLine
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> nlinarith

theorem winner_formula {N : ℝ} (hn : 1<N) (i j : ℝ) :
    scoreLine N i ((i+1/2)/N) - scoreLine N j ((i+1/2)/N)
      = (i-j)^2/(N*(N-1)) := by
  have h : 0 < N := by linarith
  have h' : 0 < N-1 := by linarith
  unfold scoreLine
  field_simp
  ring

theorem mid_formula {N : ℝ} (hn : 1<N) (i j : ℝ) :
    scoreLine N i ((i+1)/N) - scoreLine N j ((i+1)/N)
      = (i-j)*(i-j+1)/(N*(N-1)) := by
  have h : 0 < N := by linarith
  have h' : 0 < N-1 := by linarith
  unfold scoreLine
  field_simp
  ring

theorem mid_best {N : ℝ} (hn : 1<N) (i j : ℕ) :
    scoreLine N j ((i+1)/N) ≤ scoreLine N i ((i+1)/N) := by
  have h : (0:ℝ) < N := by linarith
  have h' : 0 < N-1 := by linarith
  rw [←sub_nonneg,mid_formula hn]
  apply div_nonneg _ (by positivity)
  rcases le_or_gt j i with hj|hj
  · have hi : (j:ℝ)≤ i := by exact_mod_cast hj
    exact mul_nonneg (by linarith) (by linarith)
  · have hi : (i:ℝ)+1≤ j := by exact_mod_cast hj
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

theorem adjacent_bill {N : ℝ} (hn : 1<N) (i : ℝ) :
    (scoreLine N i ((i+1/2)/N) + scoreLine N (i+1) ((i+1+1/2)/N)
     - 2*scoreLine N i ((i+1)/N)) / N = 1/(N^2*(N-1)) := by
  have h : 0 < N := by linarith
  have h' : 0 < N-1 := by linarith
  unfold scoreLine
  field_simp
  ring

theorem gradient_gap {N x y z s t : ℝ} (hn : 0<N)
    (ha : x+s/(2*N)≤z) (hb : y-t/(2*N)≤z) :
    (x+y-2*z)/N ≤ (t-s)/(2*N^2) := by
  field_simp at ha hb ⊢
  linarith

theorem least_gap {m : ℕ} (hm : 1≤m)
    (s g : ℕ → ℝ) (h₀ : -1≤s 0) (h₁ : s m ≤1)
    (h : ∀ i<m,g i ≤ (s (i+1)-s i)/(2*((m:ℝ)+1)^2)) :
    ∃ i<m,g i ≤ 1/(((m:ℝ)+1)^2*m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  by_contra! ht
  have hh : ∀ i<m,(2:ℝ)/m < s (i+1)-s i := by
    intro i hi
    have he := (ht i hi).trans_le (h i hi)
    field_simp at he ⊢
    exact he
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega : m ≠ 0))
    (fun i hi => hh i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have : (m:ℝ)*(2/m) = 2 := by field_simp
  linarith

theorem nonzero_gap_needs_width {D : Type} [Fintype D] {n : ℕ}
    (s : D → ℝ) (j : Fin n → D)
    (h : ∀ i k : Fin n,i<k → s (j i) < s (j k)) :
    n ≤ Fintype.card D := by
  have hm : StrictMono (s ∘ j) := h
  have hi : Function.Injective j := fun _ _ h' => hm.injective (congrArg s h')
  simpa using Fintype.card_le_of_injective j hi

end Ordered


end Inspect
end
#print axioms Inspect.dist_half
#print axioms Inspect.dist_gain
#print axioms Inspect.dist_convex
#print axioms Inspect.dist_closed
#print axioms Inspect.dual_coords
#print axioms Inspect.dist_perturb
#print axioms Inspect.separator
#print axioms Inspect.all_scores_iff
#print axioms Inspect.box_exists
#print axioms Inspect.shared_box
#print axioms Inspect.regret_identity
#print axioms Inspect.co_located
#print axioms Inspect.compress_menu
#print axioms Inspect.menu_size
#print axioms Inspect.averaged_error
#print axioms Inspect.transfer
#print axioms Inspect.proper_interval
#print axioms Inspect.proper_regret
#print axioms Inspect.one_coord
#print axioms Inspect.spacing
#print axioms Inspect.too_few
#print axioms Inspect.grid_deficit
#print axioms Inspect.follow_decision
#print axioms Inspect.kernel_pos
#print axioms Inspect.kernel_sums
#print axioms Inspect.kernel_match
#print axioms Inspect.kernel_upper
#print axioms Inspect.product_kernel
#print axioms Inspect.marginal
#print axioms Inspect.avg_quality
#print axioms Inspect.any_report
#print axioms Inspect.matching_report
#print axioms Inspect.binary_probe
#print axioms Inspect.select_raw
#print axioms Inspect.raw_score_iff
#print axioms Inspect.packet_eval
#print axioms Inspect.packets_iff
#print axioms Inspect.thin_one
#print axioms Inspect.all_widths
#print axioms Inspect.rebin_bill
#print axioms Inspect.small_exact
#print axioms Inspect.uniform_eval
#print axioms Inspect.large_fail
#print axioms Inspect.grid_norm
#print axioms Inspect.grid_pos
#print axioms Inspect.grid_sep
#print axioms Inspect.lower_instance
#print axioms Inspect.bounded_mean
#print axioms Inspect.anchor_chart
#print axioms Inspect.audit_bridge
#print axioms Inspect.line_range
#print axioms Inspect.winner_formula
#print axioms Inspect.mid_formula
#print axioms Inspect.mid_best
#print axioms Inspect.adjacent_bill
#print axioms Inspect.gradient_gap
#print axioms Inspect.least_gap
#print axioms Inspect.nonzero_gap_needs_width

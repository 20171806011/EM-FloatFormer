import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Frozen
open Real Set


section Hinge
variable {I : Type} [Fintype I]

def pos (p t : ℝ) := max (p-t) 0
def phi (w p q : I → ℝ) (t : ℝ) :=
  ∑ i,w i*((pos (p i) t)^2-(pos (q i) t)^2)
def wedge (w p q : I → ℝ) (t : ℝ) :=
  ∑ i,w i*(pos (p i) t - pos (q i) t)

theorem outside {a b x : ℝ} (hab : a ≤ b) (h : ¬(a<x ∧ x<b)) :
    (pos x a)^2 - (pos x b)^2 = 2*(b-a)*pos x ((a+b)/2) := by
  unfold pos
  rcases le_or_gt x a with hx|hx
  · rw [max_eq_right (by linarith : x-a≤0),max_eq_right (by linarith : x-b≤0),
       max_eq_right (by linarith : x-(a+b)/2≤0)]
    ring
  · have hh : b≤x := le_of_not_gt (fun he => h ⟨hx,he⟩)
    rw [max_eq_left (by linarith : 0≤x-a),max_eq_left (by linarith : 0≤x-b),
       max_eq_left (by linarith : 0≤x-(a+b)/2)]
    ring

theorem midpoint_rule (w p q : I → ℝ) {a b : ℝ} (hab : a≤b)
    (hp : ∀ i,¬(a<p i ∧ p i<b)) (hq : ∀ i,¬(a<q i ∧ q i<b)) :
    phi w p q a-phi w p q b = 2*(b-a)*wedge w p q ((a+b)/2) := by
  unfold phi wedge
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := outside hab (hp i)
  have h' := outside hab (hq i)
  linear_combination w i * h - w i * h'

theorem piecewise (w p q : I → ℝ) (d : ℝ) (S : Finset ℝ) {a b : ℝ} (hab : a≤b)
    (hp : ∀ i,a<p i → p i<b → p i∈S) (hq : ∀ i,a<q i → q i<b → q i∈S)
    (h : ∀ t,a≤t → t≤b → wedge w p q t ≤ d) :
    phi w p q a-phi w p q b ≤ 2*(b-a)*d := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    rw [midpoint_rule w p q hab
      (fun i h₁ => Finset.notMem_empty _ (hp i h₁.1 h₁.2))
      (fun i h₁ => Finset.notMem_empty _ (hq i h₁.1 h₁.2))]
    exact mul_le_mul_of_nonneg_left (h _ (by linarith) (by linarith)) (by linarith)
  | @insert t S _ ih =>
    have dr (x : ℝ) (hs : x∈insert t S) (ht : x≠t) : x∈S :=
      (Finset.mem_insert.mp hs).resolve_left ht
    by_cases ht : a<t ∧ t<b
    · have h₁ := ih ht.1.le
        (fun i u v => dr _ (hp i u (v.trans ht.2)) v.ne)
        (fun i u v => dr _ (hq i u (v.trans ht.2)) v.ne)
        (fun x u v => h x u (v.trans ht.2.le))
      have h₂ := ih ht.2.le
        (fun i u v => dr _ (hp i (ht.1.trans u) v) u.ne')
        (fun i u v => dr _ (hq i (ht.1.trans u) v) u.ne')
        (fun x u v => h x (ht.1.le.trans u) v)
      linarith only [h₁,h₂]
    · exact ih hab
        (fun i u v => dr _ (hp i u v) (fun e => ht (e ▸ ⟨u,v⟩)))
        (fun i u v => dr _ (hq i u v) (fun e => ht (e ▸ ⟨u,v⟩))) h

theorem hinge_variance (w p q : I → ℝ) (d : ℝ)
    (hp : ∀ i,0≤p i ∧ p i≤1) (hq : ∀ i,0≤q i ∧ q i≤1)
    (hm : ∑ i,w i*(q i*(p i-q i)) = 0)
    (h : ∀ t,0≤t → t≤1 → wedge w p q t ≤ d) :
    ∑ i,w i*(p i-q i)^2 ≤ 2*d := by
  classical
  let S := Finset.univ.image p ∪ Finset.univ.image q
  have ht := piecewise w p q d S (by norm_num : (0:ℝ)≤1)
    (fun i _ _ => Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))
    (fun i _ _ => Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ i))) h
  have e : (∑ i,w i*(p i-q i)^2) + 2*(∑ i,w i*(q i*(p i-q i))) =
      phi w p q 0-phi w p q 1 := by
    unfold phi pos
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_zero,sub_zero,max_eq_left (hp i).1,max_eq_left (hq i).1,
        max_eq_right (sub_nonpos.mpr (hp i).2),max_eq_right (sub_nonpos.mpr (hq i).2)]
    ring
  linarith only [hm,ht,e]

end Hinge


section Leverage
variable {I : Type} [Fintype I]

theorem coord_decomp {V : Submodule ℝ (EuclideanSpace ℝ I)}
    {R : Type} [Fintype R] (b : OrthonormalBasis R ℝ V) (z : V) (i : I) :
    (∑ k,(b.repr z) k * ((b k : V) : EuclideanSpace ℝ I) i) =
       (z : EuclideanSpace ℝ I) i := by
  let f : V →ₗ[ℝ] ℝ := (EuclideanSpace.projₗ i).comp V.subtype
  have h := congrArg f (b.sum_repr z)
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  exact h

theorem norm_coords (z : EuclideanSpace ℝ I) :
    ∑ i,(z i)^2=‖z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [sq_abs]

theorem leverage (V : Submodule ℝ (EuclideanSpace ℝ I)) (z : I → V)
    {δ : ℝ} (h : ∀ i,‖z i‖^2 ≤ δ) :
    (∑ i,((z i : V) : EuclideanSpace ℝ I) i ^ 2) ≤ δ * Module.finrank ℝ V := by
  let b := stdOrthonormalBasis ℝ V
  let e (k : Fin (Module.finrank ℝ V)) := (b k : EuclideanSpace ℝ I)
  have hs (i : I) :
      ((z i : V) : EuclideanSpace ℝ I) i ^ 2 ≤ δ * ∑ k,(e k i)^2 := by
    rw [← coord_decomp b]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [norm_coords,LinearIsometryEquiv.norm_map]
    exact h i
  refine (Finset.sum_le_sum (fun i _ => hs i)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have he (k : Fin (Module.finrank ℝ V)) : ∑ i,(e k i)^2=1 := by
    rw [norm_coords,show ‖e k‖=1 from b.orthonormal.norm_eq_one k]
    norm_num
  simp [he]

def row (w p q : I → ℝ) : EuclideanSpace ℝ I :=
   WithLp.toLp 2 (fun i => √(w i)*(p i-q i))

theorem row_norm (w p q : I → ℝ) (hw : ∀ i,0≤w i) :
    ‖row w p q‖^2 = ∑ i,w i*(p i-q i)^2 := by
  rw [← norm_coords]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [row,mul_pow,Real.sq_sqrt (hw i)]

theorem universal_square {U : Type} (V : Submodule ℝ (EuclideanSpace ℝ I))
    (w : I → ℝ) (p q : U → I → ℝ) (choice : I → U) (δ : ℝ)
    (hw : ∀ i,0≤w i)
    (hp : ∀ u i,0≤p u i ∧ p u i≤1) (hq : ∀ u i,0≤q u i ∧ q u i≤1)
    (hm : ∀ u,∑ i,w i*(q u i*(p u i-q u i)) = 0)
    (hV : ∀ u,row w (p u) (q u) ∈ V)
    (h : ∀ u t,0≤t → t≤1 → wedge w (p u) (q u) t ≤ δ) :
    (∑ i,w i*(p (choice i) i-q (choice i) i)^2) ≤ 2*δ*Module.finrank ℝ V := by
  let z (i : I) : V := ⟨row w (p (choice i)) (q (choice i)),hV (choice i)⟩
  have hn (i : I) : ‖z i‖^2 ≤ 2*δ := by
    change ‖row w _ _‖^2 ≤ _
    rw [row_norm _ _ _ hw]
    exact hinge_variance _ _ _ _ (hp _) (hq _) (hm _) (h _)
  refine Eq.trans_le ?_ (leverage V z hn)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [z,row,mul_pow,Real.sq_sqrt (hw i)]

theorem mean_sq (w f : I → ℝ) (hw : ∀ i,0≤w i) (hn : ∑ i,w i=1) :
    (∑ i,w i*f i)^2 ≤ ∑ i,w i*(f i)^2 := by
  let m := ∑ i,w i*f i
  have hs : 0 ≤ ∑ i,w i*(f i-m)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw _) (sq_nonneg _)
  have he : (∑ i,w i*(f i-m)^2) = (∑ i,w i*(f i)^2)-2*m*m+(∑ i,w i)*m^2 := by
    conv_rhs => lhs; rhs; rhs; change ∑ i,w i*f i
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hn] at he
  change m^2 ≤ _
  linarith only [hs,he]

end Leverage


section Transfer
variable {I X : Type} [Fintype I] [Fintype X]

def bnd (u : X → ℝ) := ∀ x, 0 ≤ u x ∧ u x ≤ 1
def score (p u : X → ℝ) := ∑ x,p x*u x
def chooseSet (p q : X → ℝ) : X → ℝ := fun x => if q x < p x then 1 else 0
def TV (p q : X → ℝ) := ∑ x,max (p x-q x) 0

omit [Fintype X] in
theorem set_bounded (p q : X → ℝ) : bnd (chooseSet p q) := by
  intro x
  unfold chooseSet
  split <;> norm_num

theorem score_bound {p u : X → ℝ} (hp : ∀ x,0≤p x)
    (hn : ∑ x,p x=1) (hu : bnd u) :
    0≤score p u ∧ score p u≤1 :=
  ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hu i).1,
   (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hp i) (hu i).2)).trans_eq hn⟩

theorem TV_set (p q : X → ℝ) :
    score p (chooseSet p q) - score q (chooseSet p q) = TV p q := by
  unfold score TV chooseSet
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    ring
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    ring

theorem score_control (p q u : X → ℝ) (hu : bnd u) :
    score p u-score q u ≤ TV p q := by
  unfold score TV
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [←sub_mul]
  rcases le_total (p x-q x) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (hu x).1).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_right h (hu x).2).trans (le_max_left _ _)

def residualSpan (w : I → ℝ) (p q : I → X → ℝ) :=
  Submodule.span ℝ (Set.range fun x : X => row w (fun i => p i x) (fun i => q i x))

omit [Fintype I] in
theorem in_span (w : I → ℝ) (p q : I → X → ℝ) (u : X → ℝ) :
    row w (fun i => score (p i) u) (fun i => score (q i) u) ∈ residualSpan w p q := by
  let v (x : X) := row w (fun i => p i x) (fun i => q i x)
  have he : row w (fun i => score (p i) u) (fun i => score (q i) u)
      = ∑ x, u x • v x := by
    ext i
    change _ = (EuclideanSpace.projₗ (𝕜:=ℝ) i) (∑ x, u x • v x)
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    change √(w i)*(score (p i) u-score (q i) u) =
      ∑ x,u x*(√(w i)*(p i x-q i x))
    unfold score
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (f:=v) x))

def meanOK (w : I → ℝ) (p q : I → X → ℝ) :=
  ∀ u : X → ℝ,bnd u → ∑ i,w i*(score (q i) u*(score (p i) u-score (q i) u))=0

def hingesOK (w : I → ℝ) (p q : I → X → ℝ) (δ : ℝ) :=
  ∀ k : I,∀ t,0≤t → t≤1 →
    wedge w (fun i => score (p i) (chooseSet (p k) (q k)))
      (fun i => score (q i) (chooseSet (p k) (q k))) t ≤ δ

theorem residual_bound (w : I → ℝ) (p q : I → X → ℝ) (δ : ℝ)
    (hw : ∀ i,0≤w i)
    (hp : ∀ i x,0≤p i x) (hn : ∀ i,∑ x,p i x=1)
    (hq : ∀ i x,0≤q i x) (ht : ∀ i,∑ x,q i x=1)
    (hm : meanOK w p q) (hf : hingesOK w p q δ) :
    ∑ i,w i*(TV (p i) (q i))^2 ≤ 2*δ*Module.finrank ℝ (residualSpan w p q) := by
  let A (k : I) := chooseSet (p k) (q k)
  let P (k i : I) := score (p i) (A k)
  let Q (k i : I) := score (q i) (A k)
  have ha (k : I) : bnd (A k) := set_bounded _ _
  have he (i : I) : P (id i) i-Q (id i) i = TV (p i) (q i) := TV_set _ _
  have h := universal_square (residualSpan w p q) w P Q id δ hw
    (fun k i => score_bound (hp i) (hn i) (ha k)) (fun k i => score_bound (hq i) (ht i) (ha k))
    (fun k => hm _ (ha k)) (fun k => in_span w p q (A k)) hf
  simp_rw [he] at h
  exact h

theorem all_menus {J : Type} (w : I → ℝ) (p q : I → X → ℝ) (δ : ℝ)
    (hw : ∀ i,0≤w i) (hw' : ∑ i,w i=1)
    (hp : ∀ i x,0≤p i x) (hn : ∀ i,∑ x,p i x=1)
    (hq : ∀ i x,0≤q i x) (ht : ∀ i,∑ x,q i x=1)
    (hm : meanOK w p q) (hf : hingesOK w p q δ)
    (U : J → X → ℝ) (hu : ∀ j,bnd (U j))
    (a b : I → J) (hb : ∀ i j,score (q i) (U j) ≤ score (q i) (U (b i))) :
    (max (∑ i,w i*(score (p i) (U (a i))-score (q i) (U (b i)))) 0)^2 ≤
      2*δ*Module.finrank ℝ (residualSpan w p q) := by
  let t (i : I) := TV (p i) (q i)
  have ht₀ : 0 ≤ ∑ i,w i*t i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Finset.sum_nonneg fun x _ => le_max_right _ _)
  refine le_trans (b:= (∑ i,w i*t i)^2) ?_
    ((mean_sq w t hw hw').trans (residual_bound w p q δ hw hp hn hq ht hm hf))
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ht₀) _
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  exact (sub_le_sub_left (hb i (a i)) _).trans (score_control _ _ _ (hu _))



theorem conditional {Y : Type} [Fintype Y] (w : Y × I → ℝ)
    (p : Y × I → X → ℝ) (q : Y → X → ℝ)
    (hm : ∀ y x,∑ i,w (y,i)*(p (y,i) x-q y x)=0) :
    meanOK w p (fun a => q a.1) := by
  intro u _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun y _ => ?_
  calc
    _ = score (q y) u * ∑ x,(∑ i,w (y,i)*(p (y,i) x-q y x))*u x := by
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun x i =>
        score (q y) u*(w (y,i)*(p (y,i) x-q y x)*u x))]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rhs;rhs;unfold score
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = 0 := by simp [hm]

theorem hinge_options {x y t : ℝ} :
    pos x t-pos y t = max x t - max y t := by
  unfold pos
  have h (v : ℝ) : max (v-t) 0 = max v t-t := by
    rcases le_total v t with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right h,sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left h]
  rw [h,h]
  ring

end Transfer

structure Five where
  a : ℝ
  b : ℝ
  g : ℝ
  j : ℝ
  k : ℝ

def ok01 (x : ℝ) := 0≤x ∧ x≤1
def valid (z : Five) := ok01 z.a ∧ ok01 z.b ∧ ok01 z.g ∧ ok01 z.j ∧ ok01 z.k
def lift5 (x y t : ℝ) : Five :=
  let A := (1+x)/8
  let B := (1+y)/8
  let C := 3/4-A-B
  let D := (x^2+y^2+t)/64
  ⟨A,B,(C+D)/2,(C-D)/2,1/4⟩
def inner5 (p u : Five) := p.a*u.a+p.b*u.b+p.g*u.g+p.j*u.j+p.k*u.k
def val5 (u : Five) (x y t : ℝ) := 128*(inner5 (lift5 x y t) u-1/2)
def sq2 (x y : ℝ) := x^2+y^2
def sqDist (x y u v : ℝ) := sq2 (x-u) (y-v)
def base : Five := ⟨1/2,1/2,1,0,1/2⟩
def tangent (u v s : ℝ) : Five :=
  ⟨1/2+u/4,1/2+v/4,0,1,1/2-(2*(u+v)+u^2+v^2-s)/16⟩

theorem positive5 {x y t : ℝ} (hx : ok01 x) (hy : ok01 y) (ht : -1≤t ∧ t≤1) :
    let p := lift5 x y t
    1/16 ≤ p.a ∧ 1/16 ≤ p.b ∧ 1/16 ≤ p.g ∧ 1/16 ≤ p.j ∧ 1/16 ≤ p.k ∧
    p.a+p.b+p.g+p.j+p.k=1 := by
  rcases hx with ⟨hx,hx'⟩
  rcases hy with ⟨hy,hy'⟩
  rcases ht with ⟨ht,ht'⟩
  dsimp [lift5]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem two_shells (z : Five) (x y t : ℝ) :
    val5 z x y t = val5 z x y 0+(z.g-z.j)*t := by
  unfold val5 inner5 lift5
  dsimp;ring

theorem residual_dir (z : Five) (x y t : ℝ) :
    inner5 (lift5 x y t) z - inner5 (lift5 x y 0) z = (z.g-z.j)*t/128 := by
  unfold inner5 lift5
  dsimp;ring

theorem base_ok : valid base := by norm_num [base,valid,ok01]

theorem tangent_ok {u v s : ℝ} (hu : ok01 u) (hv : ok01 v) (hs : ok01 s) :
    valid (tangent u v s) := by
  rcases hu with ⟨hu,hu'⟩
  rcases hv with ⟨hv,hv'⟩
  rcases hs with ⟨hs,hs'⟩
  simp [tangent,valid,ok01]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by nlinarith,by nlinarith⟩

theorem base_value (x y t : ℝ) : val5 base x y t = sq2 x y+t := by
  unfold base val5 inner5 lift5 sq2
  dsimp;ring

theorem tangent_margin (x y t u v s : ℝ) :
    val5 (tangent u v s) x y t-val5 base x y t = 2*(s-sqDist x y u v-t) := by
  unfold base tangent val5 inner5 lift5 sqDist sq2
  dsimp;ring

structure Plane where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def par (L : Plane) (x y t : ℝ) := L.a+L.b*x+L.c*y+L.d*(sq2 x y+t)
def chart (z : Five) : Plane :=
  ⟨val5 z 0 0 0,16*z.a-8*(z.g+z.j),16*z.b-8*(z.g+z.j),z.g-z.j⟩
def rangeOk (L : Plane) := -1≤L.d ∧ L.d≤1 ∧ |L.b|≤16 ∧ |L.c|≤16

theorem par_chart (z : Five) (x y t : ℝ) : par (chart z) x y t = val5 z x y t := by
  unfold par chart val5 inner5 lift5 sq2
  dsimp;ring

theorem chart_ok {z : Five} (h : valid z) : rangeOk (chart z) := by
  rcases h with ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hg,hg'⟩,⟨hj,hj'⟩,_⟩
  simp only [rangeOk,chart,abs_le]
  exact ⟨by linarith,by linarith,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem physical (d : ℝ) (h : ok01 d) :
    0 < 1/2+d/4 ∧ 0 < 1/2-d/4 ∧ 1/2-d/4 ≤ 1/2+d/4 ∧ (1/2-d/4)+(1/2+d/4) = 1 := by
  rcases h with ⟨h,h'⟩
  refine ⟨?_,?_,?_,?_⟩ <;> linarith


section Radius
theorem par_step (L : Plane) (x y t : ℝ) :
    par L x y t = par L x y 0+L.d*t := by unfold par; ring

theorem par_lip {L : Plane} (h : rangeOk L)
    {x y x' y' : ℝ} (hx : ok01 x) (hy : ok01 y) (hx' : ok01 x') (hy' : ok01 y')
    (t : ℝ) :
    |par L x y t - par L x' y' t| ≤ 18*(|x-x'|+|y-y'|) := by
  have coeff (a u v : ℝ) (ha : |a|≤16) (hu : ok01 u) (hv : ok01 v) :
      |a+L.d*(u+v)| ≤ 18 := by
    rcases hu with ⟨hu,hu'⟩
    rcases hv with ⟨hv,hv'⟩
    have hd : |L.d|≤1 := abs_le.mpr ⟨h.1,h.2.1⟩
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤u+v)]
    linarith only [ha,hu',hv',mul_le_mul_of_nonneg_right hd (by linarith : 0≤u+v)]
  have he : par L x y t - par L x' y' t =
      (L.b+L.d*(x+x'))*(x-x')+(L.c+L.d*(y+y'))*(y-y') := by unfold par sq2; ring
  rw [he,mul_add (18:ℝ)]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (coeff _ _ _ h.2.2.1 hx hx') (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (coeff _ _ _ h.2.2.2 hy hy') (abs_nonneg _))

def pairBill (l m r : ℝ) := (l+r)/2-m

theorem bill_upper {A B : Plane} {x y m h : ℝ} (hh : 0 ≤ h) (ha : rangeOk A)
    (hb : rangeOk B) (hl : par A x y 0≤m) (hr : par B x y 0≤m) :
    pairBill (par A x y (-h)) m (par B x y h) ≤ h := by
  unfold pairBill
  rw [par_step A,par_step B]
  linarith only [hl,hr,mul_le_mul_of_nonneg_right ha.1 hh,mul_le_mul_of_nonneg_right hb.2.1 hh]

theorem bill_nonneg {C : Plane} {x y l r h : ℝ}
    (hl : par C x y (-h)≤l) (hr : par C x y h≤r) :
    0 ≤ pairBill l (par C x y 0) r := by
  rw [par_step C] at hl hr
  unfold pairBill
  linarith

theorem rises {A B : Plane} {x y m h : ℝ} (hh : 0≤h)
    (hl : par A x y 0≤m) (hr : par B x y 0≤m)
    (hp : 0<pairBill (par A x y (-h)) m (par B x y h)) :
    A.d < B.d ∧ par A x y h < par B x y h := by
  unfold pairBill at hp
  rw [par_step A,par_step B] at hp
  rw [par_step A,par_step B]
  constructor
  · by_contra! hn
    linarith only [hl,hr,hp,mul_le_mul_of_nonneg_right hn hh]
  · linarith

def radial (A B : Plane) (x y : ℝ) :=
  sq2 x y + ((B.a-A.a)+(B.b-A.b)*x+(B.c-A.c)*y)/(B.d-A.d)

theorem switch_compare {A B : Plane} (hd : A.d < B.d) (x y t : ℝ) :
    par B x y t ≤ par A x y t ↔ radial A B x y ≤ -t := by
  unfold par radial
  conv_rhs => rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0<B.d-A.d)]
  constructor <;> intro h <;> linarith

theorem radial_segment {A B : Plane} (x y u v s : ℝ) :
    radial A B ((1-s)*x+s*u) ((1-s)*y+s*v) =
      (1-s)*radial A B x y+s*radial A B u v-s*(1-s)*sqDist x y u v := by
  unfold radial sqDist sq2
  ring

theorem radius_limit {D f m : ℝ} (hm : ∀ t : ℝ,0<t → t≤1 →
    m ≤ (1-t)*m+t*f-t*(1-t)*D)  : D ≤ f-m := by
  by_contra! hh
  have h₁ := hm 1 (by norm_num) le_rfl
  simp only [sub_self,zero_mul,one_mul,zero_add,sub_zero] at h₁
  have hD : 0<D := by linarith
  let t := (D-(f-m))/(2*D)
  have ht : 0<t := div_pos (by linarith) (by linarith)
  have ht' : t≤1 := (div_le_one (by linarith : 0<2*D)).mpr (by linarith)
  have he' : t*(2*D)=D-(f-m) := div_mul_cancel₀ _ (by linarith)
  have he := hm t ht ht'
  linarith only [he,congrArg (fun x => t*x) he',mul_pos ht (sub_pos.mpr hh)]

theorem shell_area {A B h m : ℝ} (hh : 0<h) (ha : A≤4*(h-m)) (hb : 0≤B)
    (hs : m < -h → ((-h-m)/(h-m))^2*A≤B) :
    A-B ≤ 16*h := by
  by_cases hm : m < -h
  · have ht := hs hm
    have hd : 0<h-m := by linarith
    have h' : (1-((-h-m)/(h-m))^2)*A ≤ (1-((-h-m)/(h-m))^2)*(4*(h-m)) :=
      mul_le_mul_of_nonneg_left ha (by field_simp; nlinarith)
    have he : (1-((-h-m)/(h-m))^2)*(4*(h-m)) ≤ 16*h := by
      field_simp
      nlinarith [sq_nonneg h]
    linarith only [ht,h',he]
  · linarith

theorem mean_upper {d h a q : ℝ} (hd : 2≤d)
    (ha : a ≤ (d-1)*16*h*h) (he : q-a≤36*h^2) :
    q ≤ 52*(d-1)*h^2 := by
  linarith only [ha,he,mul_le_mul_of_nonneg_right hd (sq_nonneg h),sq_nonneg h]

theorem target_gain {x y u v h s : ℝ} :
    pairBill (max (val5 base x y (-h)) (val5 (tangent u v s) x y (-h)))
      (val5 base x y 0) (val5 base x y h) = max (h+s-sqDist x y u v) 0 := by
  have hv := tangent_margin x y (-h) u v s
  rw [base_value] at hv
  unfold pairBill
  simp only [base_value]
  simp only [max_def]

  split_ifs <;> linarith

end Radius


section Sharp

theorem deficit {A B : Plane} {x y m h D : ℝ} (hh : 0≤h) (ha : rangeOk A)
    (hb : rangeOk B) (hl : par A x y 0≤m) (hr : par B x y 0≤m)
    (hp : h-pairBill (par A x y (-h)) m (par B x y h) ≤ D) :
    m - par A x y 0 ≤ 2*D ∧ m - par B x y 0 ≤ 2*D ∧
    (1+A.d)*h ≤ 2*D ∧ (1-B.d)*h ≤ 2*D := by
  unfold pairBill at hp
  rw [par_step A,par_step B] at hp
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [hl,hr,hp,mul_le_mul_of_nonneg_right ha.1 hh,
      mul_le_mul_of_nonneg_right hb.2.1 hh]

theorem perfect {A B : Plane} {x y m h : ℝ} (hh : 0<h) (ha : rangeOk A)
    (hb : rangeOk B) (hl : par A x y 0≤m) (hr : par B x y 0≤m)
    (hp : pairBill (par A x y (-h)) m (par B x y h)=h) :
    A.d = -1 ∧ B.d = 1 ∧ par A x y 0=m ∧ par B x y 0=m := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := deficit (D:=0) hh.le ha hb hl hr (by linarith)
  refine ⟨?_,?_,by linarith,by linarith⟩
  · exact le_antisymm (by nlinarith) ha.1
  · exact le_antisymm hb.2.1 (by nlinarith)

theorem near_perfect {A B : Plane} {x y m h e : ℝ} (he : 0≤e) (hh : 256*e<h)
    (ha : rangeOk A) (hb : rangeOk B) (hl : par A x y 0≤m) (hr : par B x y 0≤m)
    (hp : h-pairBill (par A x y (-h)) m (par B x y h) ≤ 32*e) :
    A.d ≤ -1/2 ∧ 1/2 ≤ B.d ∧ m-par A x y 0 ≤ 64*e ∧ m-par B x y 0 ≤ 64*e := by
  have h₀ : 0≤h := by linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := deficit h₀ ha hb hl hr hp
  exact ⟨by nlinarith,by nlinarith,by linarith,by linarith⟩

theorem midpoint_identity (L : Plane) (x y u v : ℝ) :
    2*par L ((x+u)/2) ((y+v)/2) 0 =
      par L x y 0 + par L u v 0 - L.d * sqDist x y u v/2 := by
  unfold par sqDist sq2; ring

theorem shared_forbidden {A B : Plane} {x y u v : ℝ}
    (ha : A.d = -1) (hb : B.d = 1) (hl : par B x y 0 ≤ par A x y 0)
    (hr : par B u v 0 ≤ par A u v 0)
    (hm : par A ((x+u)/2) ((y+v)/2) 0 ≤ par B ((x+u)/2) ((y+v)/2) 0) :
    x=u ∧ y=v := by
  have hA := midpoint_identity A x y u v
  have hB := midpoint_identity B x y u v
  rw [ha] at hA
  rw [hb] at hB
  have hd : sqDist x y u v≤0 := by linarith
  unfold sqDist sq2 at hd
  constructor <;> nlinarith only [hd,sq_nonneg (x-u),sq_nonneg (y-v)]

def tick (n i : ℕ) := ((i:ℝ)+1/2)/n

theorem tick_mid (n i j : ℕ) : tick n (i+j) = (tick n (2*i)+tick n (2*j))/2 := by
  unfold tick
  push_cast
  ring

theorem tick_eq {n i j : ℕ} (hn : 0<n) (he : tick n i=tick n j) : i=j := by
  unfold tick at he
  have hh : 0<(n:ℝ) := by exact_mod_cast hn
  field_simp at he
  have ei : (i:ℝ)=j := by linarith
  exact_mod_cast ei

theorem perfect_width {n : ℕ} {J : Type} [Fintype J] (hn : 0<n) (L : J → Plane)
    (f g : ℕ → ℕ → J)
    (h : ∀ i<n,∀ j<n,(L (f i j)).d = -1 ∧ (L (g i j)).d=1 ∧
      ∀ a,par (L a) (tick n i) (tick n j) 0 ≤ par (L (f i j)) (tick n i) (tick n j) 0 ∧
        par (L a) (tick n i) (tick n j) 0 ≤ par (L (g i j)) (tick n i) (tick n j) 0) :
    ((n+1)/2)^2 + 1 ≤ Fintype.card J := by
  let P := Fin ((n+1)/2) × Fin ((n+1)/2)
  let z : Option P → J := fun t => match t with
    | none => g 0 0
    | some p => f (2*p.1.val) (2*p.2.val)
  have hg : (L (g 0 0)).d=1 := (h 0 hn 0 hn).2.1
  have bound (i : Fin ((n+1)/2)) : 2*i.val<n := by omega
  have hf (p : P) : (L (f (2*p.1.val) (2*p.2.val))).d= -1 :=
    (h _ (bound _) _ (bound _)).1
  have hi : Function.Injective z := by
    intro a b he
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some q =>
        change g 0 0=f _ _ at he
        have hh := hf q
        rw [←he] at hh
        linarith
    | some p =>
      cases b with
      | none =>
        change f _ _=g 0 0 at he
        have hh := hf p
        rw [he] at hh
        linarith
      | some q =>
        change f (2*p.1.val) (2*p.2.val)=f (2*q.1.val) (2*q.2.val) at he
        have hm := h (p.1.val+q.1.val) (by have := bound p.1;have := bound q.1;omega)
          (p.2.val+q.2.val) (by have := bound p.2;have := bound q.2;omega)
        have hu := (hm.2.2 (f (2*p.1.val) (2*p.2.val))).2
        rw [tick_mid,tick_mid] at hu
        have hl := (h _ (bound p.1) _ (bound p.2) |>.2.2
          (g (p.1.val+q.1.val) (p.2.val+q.2.val))).1
        have hr := (h _ (bound q.1) _ (bound q.2) |>.2.2
          (g (p.1.val+q.1.val) (p.2.val+q.2.val))).1
        rw [←he] at hr
        obtain ⟨h₁,h₂⟩ := shared_forbidden (hf p) hm.2.1 hl hr hu
        have e₁ := tick_eq hn h₁
        have e₂ := tick_eq hn h₂
        exact congrArg some (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  simpa [P,pow_two] using Fintype.card_le_of_injective _ hi

def center (n j : ℕ) := if 2*j+1<n then (2*(j:ℝ)+1)/n else tick n (2*j)
def offset (n j : ℕ) := if 2*j+1<n then (1/(2*(n:ℝ)))^2 else 0

theorem cell_floor {n : ℕ} (hn : 0<n) (i j : ℕ) :
    offset n j ≤ (tick n i-center n j)^2 := by
  unfold offset center tick
  split
  · have ht : 0<(n:ℝ) := by exact_mod_cast hn
    field_simp
    rcases le_or_gt i (2*j) with h|h
    · have hi : (i:ℝ) ≤ 2*j := by exact_mod_cast h
      nlinarith [sq_nonneg (i-2*(j:ℝ))]
    · have hi : 2*(j:ℝ)+1 ≤ i := by exact_mod_cast h
      nlinarith [sq_nonneg (i-2*(j:ℝ)-1)]
  · exact sq_nonneg _

theorem cell_equal {n i : ℕ} (hi : i<n) :
    (tick n i-center n (i/2))^2 = offset n (i/2) := by
  have ht : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  unfold offset center tick
  split
  · rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with h|h
    · have he : (i:ℝ)=2*↑(i/2) := by exact_mod_cast h
      rw [he]
      field_simp
      ring
    · have he : (i:ℝ)=2*↑(i/2)+1 := by exact_mod_cast h
      rw [he]
      field_simp
      ring
  · rw [show 2*(i/2)=i by omega]
    ring

end Sharp


section Near
theorem telescope (n m : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range n,(g (m+i)-g i) =
      ∑ i ∈ Finset.range m,(g (n+i)-g i) := by
  have he := Finset.sum_range_add g m n
  rw [Nat.add_comm m n] at he
  have he' := Finset.sum_range_add g n m
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  linarith only [he,he']

theorem line_count {n m : ℕ} (g : ℕ → ℝ) {δ : ℝ}
    (h : ∀ i<n+m, |g (m+i)-g i| ≤ 18*δ) :
    ∑ i ∈ Finset.range n, ((g (m+(m+i))-g (m+i))-(g (m+i)-g i)) ≤ 36*δ*m := by
  rw [telescope n m (fun i => g (m+i)-g i)]
  calc
    _ ≤ ∑ _ ∈ Finset.range m,36*δ := by
      apply Finset.sum_le_sum
      intro i hi
      have ht := Finset.mem_range.mp hi
      have h₀ := (abs_le.mp (h i (by omega))).1
      have h₁ := (abs_le.mp (h (n+i) (by omega))).2
      linarith
    _ = _ := by simp;ring

theorem shifted_second (A : Plane) (x y δ : ℝ) :
    par A (x+δ) y 0 + par A (x-δ) y 0 - 2*par A x y 0 = 2*A.d*δ^2 ∧
    par A x (y+δ) 0 + par A x (y-δ) 0 - 2*par A x y 0 = 2*A.d*δ^2 := by
  unfold par sq2
  constructor <;> ring

theorem local_spread {δ a b c l m r t : ℝ}
    (h : a+c-2*b ≤ 576*δ^2) (hq : l+r-2*m = 2*t*δ^2) (ht : -1≤t)
    (ha : -64*δ^2 ≤ a-l) (hb : b-m ≤ 64*δ^2) (hc : -64*δ^2 ≤ c-r) :
    a-l ≤ 770*δ^2 ∧ c-r ≤ 770*δ^2 := by
  constructor <;> linarith only [h,hq,ha,hb,hc,mul_le_mul_of_nonneg_right ht (sq_nonneg δ)]

theorem slope_cost {G C b δ : ℝ} (hd : 0<δ) (hc : 1≤C) (h : -64*δ^2≤G)
    (hu : G+b*δ+C*δ^2 ≤ 770*δ^2) (hl : G-b*δ+C*δ^2 ≤ 770*δ^2) :
    |b| ≤ 834*δ := by
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hd <;>
    linarith only [h,hu,hl,mul_le_mul_of_nonneg_right hc (sq_nonneg δ),sq_nonneg δ]

theorem diff_expansion (A B : Plane) (x y u v : ℝ) :
    par B u v 0-par A u v 0 = (par B x y 0-par A x y 0)+
    (B.b-A.b+2*(B.d-A.d)*x)*(u-x)+(B.c-A.c+2*(B.d-A.d)*y)*(v-y)+
    (B.d-A.d)*sqDist u v x y := by unfold par sqDist sq2;ring

theorem mixed_cost {b δ : ℝ} (hb : |b|≤834*δ) (x : ℝ) :
    -(x^2)/2 - (834*δ)^2/2 ≤ b*x := by
  have hh : b^2 ≤ (834*δ)^2 := by
    rw [←sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  linarith only [sq_nonneg (b+x),hh]

theorem local_cluster {G C b c δ x y : ℝ} (hc : 1≤C) (h : -64*δ^2 ≤ G)
    (hb : |b|≤834*δ) (hc' : |c|≤834*δ)
    (hv : G+b*x+c*y+C*sq2 x y ≤ 64*δ^2) :
    |x| ≤ 1200*|δ| ∧ |y| ≤ 1200*|δ| := by
  have hd : sq2 x y ≤ (1200*|δ|)^2 := by
    have hm := mul_le_mul_of_nonneg_right hc (show 0≤sq2 x y from
      add_nonneg (sq_nonneg _) (sq_nonneg _))
    unfold sq2 at hm hv ⊢
    rw [mul_pow,sq_abs]
    linarith only [h,hv,hm,mixed_cost hb x,mixed_cost hc' y,sq_nonneg δ]
  unfold sq2 at hd
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hd,sq_nonneg y]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hd,sq_nonneg x]

theorem cluster {A B : Plane} {δ x y u v : ℝ}
    (hd : 0<δ) (hc : 1 ≤ B.d-A.d) (h : -64*δ^2 ≤ par B x y 0-par A x y 0)
    (hp : par B (x+δ) y 0 - par A (x+δ) y 0 ≤ 770*δ^2)
    (hm : par B (x-δ) y 0 - par A (x-δ) y 0 ≤ 770*δ^2)
    (hp' : par B x (y+δ) 0 - par A x (y+δ) 0 ≤ 770*δ^2)
    (hm' : par B x (y-δ) 0 - par A x (y-δ) 0 ≤ 770*δ^2)
    (hv : par B u v 0 - par A u v 0 ≤ 64*δ^2) :
    |u-x| ≤ 1200*δ ∧ |v-y| ≤ 1200*δ := by
  rw [diff_expansion A B x y u v] at hv
  simpa only [abs_of_pos hd] using local_cluster hc h (slope_cost hd hc h
    (by unfold par sq2 at hp ⊢;linarith only [hp])
    (by unfold par sq2 at hm ⊢;linarith only [hm]))
    (slope_cost hd hc h
     (by unfold par sq2 at hp' ⊢;linarith only [hp'])
     (by unfold par sq2 at hm' ⊢;linarith only [hm'])) hv

theorem survivors {n edge bad curved regular : ℝ}
    (hn : 0≤n) (he : edge ≤ n/4) (hb : bad ≤ n/32)
    (hc : curved ≤ n/8) (hr : n ≤ regular+edge+5*bad+curved) : n/4 ≤ regular := by
  linarith

theorem density_floor {d n m e : ℝ} (hn : 0<n) (hm : 1≤m) (he : m^2≤4*e*n^2)
    (hd : 1≤d) (hc : n^2/4 ≤ (d-1)*(2400*m+1)^2) :
    1 ≤ 100000000*(d-1)*e := by
  have h : (2400*m+1)^2 ≤ 2401^2*m^2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hd)
  have h₂ := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hd)
  apply le_of_mul_le_mul_right _ (show 0<n^2 by positivity)
  linarith only [hc,h₁,h₂,sq_nonneg n]

theorem wide_floor {d h e : ℝ} (hd : 1≤d) (hh : 0<h) (he : h≤256*e)
    (hg : h/2 ≤ 52*(d-1)*h^2) : 1 ≤ 100000000*(d-1)*e := by
  have ha := le_of_mul_le_mul_right (show 1*h≤104*(d-1)*h*h by linarith) hh
  linarith only [ha,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hd)]

end Near

end Frozen
end
#print axioms Frozen.outside
#print axioms Frozen.midpoint_rule
#print axioms Frozen.piecewise
#print axioms Frozen.hinge_variance
#print axioms Frozen.coord_decomp
#print axioms Frozen.norm_coords
#print axioms Frozen.leverage
#print axioms Frozen.row_norm
#print axioms Frozen.universal_square
#print axioms Frozen.mean_sq
#print axioms Frozen.set_bounded
#print axioms Frozen.score_bound
#print axioms Frozen.TV_set
#print axioms Frozen.score_control
#print axioms Frozen.in_span
#print axioms Frozen.residual_bound
#print axioms Frozen.all_menus
#print axioms Frozen.conditional
#print axioms Frozen.hinge_options
#print axioms Frozen.positive5
#print axioms Frozen.two_shells
#print axioms Frozen.residual_dir
#print axioms Frozen.base_ok
#print axioms Frozen.tangent_ok
#print axioms Frozen.base_value
#print axioms Frozen.tangent_margin
#print axioms Frozen.par_chart
#print axioms Frozen.chart_ok
#print axioms Frozen.physical
#print axioms Frozen.par_step
#print axioms Frozen.par_lip
#print axioms Frozen.bill_upper
#print axioms Frozen.bill_nonneg
#print axioms Frozen.rises
#print axioms Frozen.switch_compare
#print axioms Frozen.radial_segment
#print axioms Frozen.radius_limit
#print axioms Frozen.shell_area
#print axioms Frozen.mean_upper
#print axioms Frozen.target_gain
#print axioms Frozen.deficit
#print axioms Frozen.perfect
#print axioms Frozen.near_perfect
#print axioms Frozen.midpoint_identity
#print axioms Frozen.shared_forbidden
#print axioms Frozen.tick_mid
#print axioms Frozen.tick_eq
#print axioms Frozen.perfect_width
#print axioms Frozen.cell_floor
#print axioms Frozen.cell_equal
#print axioms Frozen.telescope
#print axioms Frozen.line_count
#print axioms Frozen.shifted_second
#print axioms Frozen.local_spread
#print axioms Frozen.slope_cost
#print axioms Frozen.diff_expansion
#print axioms Frozen.mixed_cost
#print axioms Frozen.local_cluster
#print axioms Frozen.cluster
#print axioms Frozen.survivors
#print axioms Frozen.density_floor
#print axioms Frozen.wide_floor

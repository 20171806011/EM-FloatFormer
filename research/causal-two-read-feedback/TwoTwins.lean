import TwoContact

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section TwinNorm

variable {x y u v : ℝ} {n q i j m : ℕ}

def twinNorm {R : Type} [CommRing R] (d a b : R) :=
  ((a+b-52*d)^2+2560*d^2-4*a*b)^2-10*(32*d*(a+b-52*d))^2

theorem ten_vanish (a b : ℤ) (h : a^2=10*b^2) : b=0 := by
  by_contra hb
  apply ten_nonsquare b.natAbs (Int.natAbs_pos.mpr hb) a
  rw [Int.natCast_natAbs,sq_abs]
  exact h

theorem twin_nonzero (d a b : ℤ) (hd : 0<d) (hl : 20*d<a) (hr : a<32*d) :
    twinNorm d a b≠0 := by
  intro h
  unfold twinNorm at h
  have he := ten_vanish _ _ (sub_eq_zero.mp h)
  have hu := (mul_eq_zero.mp he).resolve_left (by positivity)
  rw [hu] at h
  have hf : 2560*d^2-4*a*b=0 := by
    simpa only [zero_pow (by decide : 2≠0),zero_add,mul_zero,sub_zero,
      sq_eq_zero_iff] using h
  have ht := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)
  linarith only [ht,hf,congrArg (fun z : ℤ => 4*a*z) hu]

theorem twin_scale (x y d : ℝ) :
    twinNorm d (d*x) (d*y)=d^4*twinNorm 1 x y := by
  unfold twinNorm
  ring

def radialNumer (n : ℕ) (p : ℤ) := 16*(n:ℤ)^2+(2*(n:ℤ)+2*p)^2

theorem radial_ratio (hn : 0<n) (p : ℤ) :
    (n:ℝ)^2*intensity ((p:ℝ)/n)^2=(radialNumer n p:ℝ) := by
  rw [intensity_sq,scale_line,radialNumer]
  push_cast
  field_simp

theorem radial_strict (hx : 0<x) (hy : x<1) :
    20< intensity x^2 ∧ intensity x^2<32 := by
  rw [intensity_sq,scale_line]
  constructor <;> nlinarith only [hx,hy]

theorem twin_floor (hn : 0<n) (hq : 0<q) (p r : ℤ)
    (hx : 0<(p:ℝ)/n) (hy : (p:ℝ)/n<1) :
    1≤((n:ℝ)^2*(q:ℝ)^2)^4 * |twinNorm 1 (intensity ((p:ℝ)/n)^2)
      (intensity ((r:ℝ)/q)^2)| := by
  let d := (n:ℤ)^2*(q:ℤ)^2
  let a := radialNumer n p*(q:ℤ)^2
  let b := radialNumer q r*(n:ℤ)^2
  have hd : 0<d := by unfold d; positivity
  have ha : (d:ℝ)*intensity ((p:ℝ)/n)^2=(a:ℝ) := by
    unfold d a
    push_cast
    rw [←radial_ratio hn]
    ring
  have hb : (d:ℝ)*intensity ((r:ℝ)/q)^2=(b:ℝ) := by
    unfold d b
    push_cast
    rw [←radial_ratio hq]
    ring
  have hs := radial_strict hx hy
  have hv : 0<(d:ℝ) := by exact_mod_cast hd
  have h₁ : 20*d<a := by
    have he : 20*(d:ℝ)<a := by linarith only [ha,mul_lt_mul_of_pos_left hs.1 hv]
    exact_mod_cast he
  have h₂ : a<32*d := by
    have he : (a:ℝ)<32*d := by linarith only [ha,mul_lt_mul_of_pos_left hs.2 hv]
    exact_mod_cast he
  have hz : (1:ℝ)≤ |(twinNorm d a b:ℤ)| := by
    exact_mod_cast Int.one_le_abs (twin_nonzero _ _ _ hd h₁ h₂)
  have ht : (1:ℝ)≤ |twinNorm (d:ℝ) a b| := by
    unfold twinNorm at hz ⊢
    push_cast at hz
    exact hz
  rw [←ha,←hb,twin_scale,abs_mul,abs_of_nonneg (by positivity : 0≤(d:ℝ)^4)] at ht
  unfold d at ht
  push_cast at ht
  exact ht

end TwinNorm

section TwinFactor

variable {x y u v : ℝ} {n q i j m : ℕ}

theorem twin_factor (x y : ℝ) :
    twinNorm 1 (x^2) (y^2) =
    ((x+y)^2-(weak+strong)^2)*((x-y)^2-(weak+strong)^2)*
    ((x+y)^2-(weak-strong)^2)*((x-y)^2-(weak-strong)^2) := by
  calc
    _=((x^2+y^2-(weak^2+strong^2))^2+4*weak^2*strong^2-4*x^2*y^2)^2-
        16*weak^2*strong^2*(x^2+y^2-(weak^2+strong^2))^2 := by
          rw [weak_sq,strong_sq,twinNorm]
          ring
    _=_ := by ring

theorem twin_square {a b : ℝ} (ha : a∈Set.Icc (-16:ℝ) 16)
    (hb : b∈Set.Icc (-16:ℝ) 16) : |a^2-b^2|≤256 := by
  apply abs_le.mpr
  constructor
  · nlinarith only [hb.1,hb.2,sq_nonneg a]
  nlinarith only [ha.1,ha.2,sq_nonneg b]

theorem twin_bound (hx : unitPt x) (hy : unitPt y) :
    |twinNorm 1 (intensity x^2) (intensity y^2)| ≤
    2^29 * |intensity x+intensity y-(weak+strong)| := by
  have h₁ := intensity_range hx
  have h₂ := intensity_range hy
  have ha : weak+strong ∈ Set.Icc (-16:ℝ) 16 := by
    constructor <;> linarith only [window_bounds]
  have hb : weak-strong ∈ Set.Icc (-16:ℝ) 16 := by
    constructor <;> linarith only [window_bounds]
  have hc : intensity x+intensity y∈Set.Icc (-16:ℝ) 16 := by
    constructor <;> linarith only [h₁,h₂]
  have hd : intensity x-intensity y∈Set.Icc (-16:ℝ) 16 := by
    constructor <;> linarith only [h₁,h₂]
  have hr : |intensity x+intensity y+(weak+strong)|≤32 := by
    apply abs_le.mpr
    constructor <;> linarith only [hc.1,hc.2,ha.1,ha.2]
  rw [twin_factor,sq_sub_sq (intensity x+intensity y) (weak+strong)]
  simp only [abs_mul]
  have hw := mul_le_mul_of_nonneg_right hr (abs_nonneg (intensity x+intensity y-(weak+strong)))
  have h₃ := mul_le_mul hw (twin_square hd ha) (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul h₃ (twin_square hc hb) (abs_nonneg _) (by positivity)
  have h₅ := mul_le_mul h₄ (twin_square hd hb) (abs_nonneg _) (by positivity)
  linarith only [h₅]

end TwinFactor

section TwinGuard

variable {A : OrderedLoud} {k i j m n : ℕ} {g x y : ℝ}

def twinGuard (k m : ℕ) := 1/(2^36*((2:ℝ)^m)^16*((k:ℝ)+4)^3)

def twinDepth (k m : ℕ) := 32*m+73+8*Nat.clog 2 (k+4)

theorem guard_pos (k m : ℕ) : 0<twinGuard k m := by unfold twinGuard; positivity

theorem guard_lower (k : ℕ) : 1≤((k:ℝ)+4)^2*leastLoud k := by
  nlinarith only [(rate_pinch k).1,span_range]

theorem guard_le (k m : ℕ) : 128*twinGuard k m≤leastLoud k := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<((k:ℝ)+4)^2 by positivity)
  refine le_trans ?_ (guard_lower k)
  have h₁ : (1:ℝ)≤((2:ℝ)^m)^16 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h₂ : (1:ℝ)≤(k:ℝ)+4 := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have h₃ := one_le_mul_of_one_le_of_one_le h₁ h₂
  unfold twinGuard
  field_simp
  linarith only [h₃]

theorem guard_limits (k m : ℕ) :
    twinGuard k m ^ 2≤1 ∧ 22*twinGuard k m ^ 2≤leastLoud k := by
  have hh : twinGuard k m≤1 := by linarith only [guard_le k m,(loud_band k).2]
  have hs := mul_le_mul_of_nonneg_left hh (guard_pos k m).le
  constructor <;> linarith only [hh,hs,guard_pos k m,guard_le k m]

theorem guard_price (k m : ℕ) :
    leastLoud k+pix (twinDepth k m)≤nearPrice k (twinGuard k m) := by
  unfold nearPrice
  apply add_le_add_right
  have h : (k:ℝ)+4≤2^Nat.clog 2 (k+4) := by
    exact_mod_cast Nat.le_pow_clog (show 1<2 by decide) (k+4)
  have h₁ := pow_le_pow_left₀ (by positivity) h 8
  have h₂ := mul_le_mul_of_nonneg_left h₁ (loud_band k).1.le
  have h₃ := mul_le_mul_of_nonneg_left (guard_lower k) (show 0≤((k:ℝ)+4)^6 by positivity)
  have h₄ : ((k:ℝ)+4)^6 ≤ (2^Nat.clog 2 (k+4))^8*leastLoud k := by
    linarith only [h₂,h₃]
  rw [pix,twinDepth,show 32*m+73+8*Nat.clog 2 (k+4)=
    m*32+73+Nat.clog 2 (k+4)*8 by omega,pow_add,pow_add,pow_mul,pow_mul,twinGuard]
  field_simp
  linarith only [h₄]

theorem guard_scale (k m : ℕ) :
    ((2:ℝ)^m)^16*(2^29*((20*((k:ℝ)+4)+32)*twinGuard k m))<1 := by
  have hh : 1≤(k:ℝ)+4 := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hs := pow_le_pow_right₀ hh (show 1≤3 by decide)
  rw [pow_one] at hs
  unfold twinGuard
  field_simp
  linarith only [hh,hs]

end TwinGuard

section TwinFree

variable {A : OrderedLoud} {k i j m n : ℕ} {g x y : ℝ}

def freeOrbit (x : ℝ) (m : ℕ) (g : ℝ) :=
  ∀ n : ℕ,0<n → n≤2^m → ∀ p : ℤ,8*(n:ℝ)*g≤ |(n:ℝ)*x-p|

theorem hot_approx (h : hotEdge A k j (twinGuard k m))
    (hn : ¬freeOrbit (cutAt A k j) m (twinGuard k m)) :
    ∃ (n : ℕ) (p : ℤ),0<n ∧ n≤2^m ∧ 0<(p:ℝ)/n ∧ (p:ℝ)/n<1 ∧
      |intensity ((p:ℝ)/n)-edgeAt A k j|≤16*twinGuard k m := by
  unfold freeOrbit at hn
  push Not at hn
  obtain ⟨n,h₁,h₂,p,hp⟩ := hn
  have h₃ : 0<(n:ℝ) := by exact_mod_cast h₁
  have h₄ : |(p:ℝ)/n-cutAt A k j|<8*twinGuard k m := by
    rw [abs_sub_comm,←mul_lt_mul_iff_right₀ h₃]
    nth_rw 1 [←abs_of_pos h₃]
    rw [←abs_mul,mul_sub,mul_div_cancel₀ _ h₃.ne']
    linarith only [hp]
  have hi := hot_inside h (guard_limits k m).2
  have hh := guard_le k m
  have hw := guard_pos k m
  have h₅ : 0<(p:ℝ)/n := by linarith only [abs_lt.mp h₄,hi,hh,hw]
  have h₆ : (p:ℝ)/n<1 := by linarith only [abs_lt.mp h₄,hi,hh,hw]
  refine ⟨n,p,h₁,h₂,h₅,h₆,?_⟩
  have ha : unitPt ((p:ℝ)/n) := ⟨h₅.le,h₆.le⟩
  have hb := cut_unit A k j
  have he : intensity (cutAt A k j)=edgeAt A k j := intensity_peel (edge_inside _ _ _)
  rw [←he]
  rcases le_total ((p:ℝ)/n) (cutAt A k j) with hl|hl
  · rw [abs_of_nonpos (sub_nonpos.mpr (intensity_asc ha hb hl))]
    linarith only [abs_lt.mp h₄,(intensity_diff hb ha hl).2]
  rw [abs_of_nonneg (sub_nonneg.mpr (intensity_asc hb ha hl))]
  linarith only [abs_lt.mp h₄,(intensity_diff ha hb hl).2]

theorem twin_upper {q : ℕ} (hn : n≤2^m) (hq : q≤2^m) (hx : unitPt x) (hy : unitPt y)
    (he : |intensity x+intensity y-(weak+strong)|≤(20*((k:ℝ)+4)+32)*twinGuard k m) :
    ((n:ℝ)^2*(q:ℝ)^2)^4 * |twinNorm 1 (intensity x^2) (intensity y^2)|<1 := by
  have h₁ : ((n:ℝ)^2*(q:ℝ)^2)^4≤((2:ℝ)^m)^16 := by
    have h₂ : (n:ℝ)≤2^m := by exact_mod_cast hn
    have h₃ : (q:ℝ)≤2^m := by exact_mod_cast hq
    have ht := mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 2)
      (pow_le_pow_left₀ (by positivity) h₃ 2) (sq_nonneg _) (sq_nonneg _)
    exact (pow_le_pow_left₀ (by positivity) ht 4).trans_eq (by ring)
  refine lt_of_le_of_lt ?_ (guard_scale k m)
  exact mul_le_mul h₁ ((twin_bound hx hy).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))) (abs_nonneg _) (by positivity)

theorem free_hot (h : pricedWindows A k (nearPrice k (twinGuard k m))) (hk : 4≤k) :
    ∃ j,hotEdge A k j (twinGuard k m) ∧ freeOrbit (cutAt A k j) m (twinGuard k m) := by
  have hg := guard_pos k m
  have hu := (guard_limits k m).1
  obtain ⟨j,hj,hr⟩ := hot_pair h hg hu hk
  by_contra! hn
  obtain ⟨n,p,ha,hb,hc,hd,he⟩ := hot_approx hj (hn j hj)
  obtain ⟨q,r,hu₁,hu₂,hu₃,hu₄,hu₅⟩ := hot_approx hr (hn _ hr)
  have hw := near_symmetry h hg hu (show j≤k+1 by have := hj.2.1;omega)
  have hy : |intensity ((p:ℝ)/n)+intensity ((r:ℝ)/q)-(weak+strong)|≤
      (20*((k:ℝ)+4)+32)*twinGuard k m := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp he,abs_le.mp hu₅,abs_le.mp hw]
  exact (not_lt.mpr (twin_floor ha hu₁ p r hc hd))
    (twin_upper hb hu₂ ⟨hc.le,hd.le⟩ ⟨hu₃.le,hu₄.le⟩ hy)

end TwinFree

section FreeOrbit

variable {A : OrderedLoud} {k i j m n : ℕ} {g x y : ℝ}

theorem orbit_sides (h : freeOrbit x m g) (hi : i≤m) :
    8*(2:ℝ)^i*g≤stripDigit x i ∧ stripDigit x i≤1-8*(2:ℝ)^i*g := by
  let f := ⌊(2:ℝ)^i*x⌋
  have ha := h (2^i) (by positivity) (pow_le_pow_right₀ (by norm_num) hi) f
  have hb := h (2^i) (by positivity) (pow_le_pow_right₀ (by norm_num) hi) (f+1)
  have hl := digit_bounds x i
  push_cast at ha hb
  change _≤ |stripDigit x i| at ha
  rw [abs_of_nonneg hl.1] at ha
  rw [←sub_sub] at hb
  change _≤ |stripDigit x i-1| at hb
  rw [abs_of_neg (sub_neg.mpr hl.2)] at hb
  exact ⟨ha,by linarith only [hb]⟩

theorem orbit_far (h : freeOrbit x m g) (hg : 0<g) (hi : i≤m) (hj : j< i) :
    (2:ℝ)^i*(2*g)+2^j*(2*g)< |stripDigit x i-stripDigit x j| := by
  have hf : 2^j<(2:ℕ)^i := pow_lt_pow_right₀ (by norm_num) hj
  have he : 2^i-2^j≤(2:ℕ)^m :=
    (Nat.sub_le _ _).trans (pow_le_pow_right₀ (by norm_num) hi)
  have hh := h _ (Nat.sub_pos_of_lt hf) he
    (⌊(2:ℝ)^i*x⌋-⌊(2:ℝ)^j*x⌋)
  rw [Nat.cast_sub hf.le,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sub] at hh
  have hz : stripDigit x i-stripDigit x j=
      ((2:ℝ)^i-2^j)*x-(↑⌊(2:ℝ)^i*x⌋-↑⌊(2:ℝ)^j*x⌋) := by
    unfold stripDigit
    ring
  rw [hz]
  have hp : (2:ℝ)^j*2≤2^i := by
    rw [←pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hj
  have hs : 0<(2:ℝ)^j*g := by positivity
  linarith only [hh,hs,mul_le_mul_of_nonneg_right hp hg.le]

theorem orbit_move (h : freeOrbit x m g) (hg : 0<g) (hi : i≤m) (hj : j≤m)
    (hn : i≠j) :
    (2:ℝ)^i*(2*g)+2^j*(2*g)< |stripDigit x i-stripDigit x j| := by
  rcases lt_or_gt_of_ne hn with hu|hu
  · rw [abs_sub_comm,add_comm]
    exact orbit_far h hg hj hu
  exact orbit_far h hg hi hu

end FreeOrbit

section FreeCount

variable {A : OrderedLoud} {k i j m n : ℕ} {g x y : ℝ}

variable {M K L : Type} [Fintype M] [Fintype L] {D : SDevice M K L}
    {I : Panel M} {s e : Bool}

theorem point_payment (h : spans I s) (hb : blocked I e x (2*g))
    (he : enabled s e) (hs : stable I s) (hx : unitPt x)
    (hf : freeOrbit x m g) (hg : 0<g) (i : Fin (m+1)) :
    ∃ y∈ends I e,y≠1 ∧ |y-stripDigit x i.val|≤2^i.val*(2*g) := by
  have hi : i.val≤m := Nat.le_of_lt_succ i.isLt
  have hu : x<1 := by
    rcases hx.2.eq_or_lt with hh|hh
    · have ht := hf 1 Nat.one_pos (one_le_pow₀ (by decide)) 1
      rw [hh] at ht
      norm_num at ht
      linarith only [ht,hg]
    exact hh
  have hh := blocked_self hs he hb hx.1 hu i.val
  have hv := orbit_sides hf hi
  have hw : 0<(2:ℝ)^i.val*g := by positivity
  obtain ⟨y,hy,ht⟩ := pays_cut h he hh (by linarith only [hv,hw])
    (by linarith only [hv,hw])
  refine ⟨y,hy,?_,ht⟩
  intro h₁
  subst y
  linarith only [abs_le.mp ht,hv,hw]

theorem point_count (h : spans I s) (hb : blocked I e x (2*g))
    (he : enabled s e) (hs : stable I s) (hx : unitPt x)
    (hf : freeOrbit x m g) (hg : 0<g) (hw : 1∈ends I e) :
    m+2≤(rows I e).card := by
  choose y hy hu ht using point_payment h hb he hs hx hf hg
  let f : Fin (m+1) → ↥((ends I e).erase 1) := fun i =>
    ⟨y i,Finset.mem_erase.mpr ⟨hu i,hy i⟩⟩
  have hi : Function.Injective f := by
    intro i j hij
    have he' : y i=y j := congrArg Subtype.val hij
    have hh := ht i
    rw [he',abs_sub_comm] at hh
    apply Fin.ext
    by_contra hn
    have hp := orbit_move hf hg (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hn
    exact (not_le.mpr hp) ((abs_sub_le _ (y j) _).trans (add_le_add hh (ht j)))
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Finset.card_erase_of_mem hw,Fintype.card_fin] at hh
  have hc := ends_cap I e
  omega

theorem hot_count (hk : 4≤k) (hl : Fintype.card L≤k+4) (h : spans I s)
    (hp : rawPriced I D (nearPrice k (twinGuard k m))) (he : enabled s e) (hs : stable I s) :
    m+2≤(rows I e).card := by
  obtain ⟨A,⟨H⟩⟩ := sorted_loud D hl
  have hg := guard_pos k m
  have hu := (guard_limits k m).1
  have hc := near_one k hu
  obtain ⟨j,hj,hf⟩ := free_hot (necessary_windows H h hp hc) hk
  exact point_count h (hot_blocked H hj hg hu hp e) he hs (cut_unit A k j)
    hf hg (last_cut h (raw_chart hp (by linarith only [hc])) he)

end FreeCount

section LateLaw

variable {s online : Bool} {a b l k m n : ℕ} {C : ℝ}

theorem hot_necessary (hk : 4≤k) (hl : l≤k+4) (h : affordable true s a b l C)
    (hc : C≤leastLoud k+pix (twinDepth k m)) : copies s (m+2)≤a := by
  obtain ⟨M,K,L,_,_,_,D,ha,_,hl',hd⟩ := lift_cost h le_rfl le_rfl le_rfl
    (hc.trans (guard_price k m))
  obtain ⟨I,hi,hs,hp⟩ := raw_envelope hd
  have hu := hot_count hk (hl'.trans hl) hi hp (e:=true) (Or.inr rfl) (hs rfl)
  cases s
  · exact hu.trans ((Finset.card_le_univ _).trans ha)
  have hv := hot_count hk (hl'.trans hl) hi hp (e:=false) (Or.inl rfl) (hs rfl)
  have hh := near_one k (guard_limits k m).1
  have he := (rows_exclusive (raw_chart hp (by linarith only [hh]))).trans ha
  simp only [copies,ite_true]
  omega

theorem late_necessary (hk : 2≤k) (hl : l≤k+4) (h : affordable true s a b l C)
    (hc : C≤leastLoud k+pix (twinDepth k m)) : copies s (m+2)≤a := by
  rcases show k=2 ∨ k=3 ∨ 4≤k by omega with rfl|rfl|hk
  · apply six_necessary hl h
    rw [six_exact] at hc
    rw [six_tolerance]
    exact hc.trans (add_le_add_right (pix_le (by unfold twinDepth;omega)) _)
  · apply seven_necessary hl h
    rw [seven_exact] at hc
    rw [seven_tolerance]
    exact hc.trans (add_le_add_right (pix_le (by unfold twinDepth;omega)) _)
  exact hot_necessary hk hl h hc

theorem late_strict (hk : 2≤k) (hl : l≤k+4) (h : affordable true s a b l C) :
    leastLoud k<C := by
  by_contra! hc
  have hh := late_necessary hk hl h (hc.trans (le_add_of_nonneg_right (pix_pos (twinDepth k a)).le))
  unfold copies at hh
  split at hh <;> omega

theorem late_required (hk : 2≤k) (hl : l≤k+4) (h : affordable true s a b l C)
    (hc : C≤leastLoud k+pix n) (hn : 73+8*Nat.clog 2 (k+4)≤n) :
    copies s ((n-(73+8*Nat.clog 2 (k+4)))/32+2)≤a := by
  refine late_necessary hk hl h (hc.trans (add_le_add_right (pix_le ?_) _))
  unfold twinDepth
  omega

theorem late_sufficient (s : Bool) (k n : ℕ) :
    affordable true s (copies s ((k+1)*16*(n+5)+1)) (2*sliceSize s k) (k+4)
      (leastLoud k+pix n) := by
  refine lift_cost (late_online k (n+5) s) le_rfl le_rfl le_rfl ?_
  rw [show pix (n+5)=pix n/32 by unfold pix;rw [pow_add];ring]
  linarith only [pix_pos n]

theorem late_iff (online s : Bool) (k : ℕ) (C : ℝ) :
    (∃ a b,affordable online s a b (k+4) C) ↔
    leastLoud k≤C ∧ (online=false ∨ k≤1 ∨ leastLoud k<C) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨price_required h,?_⟩
    cases online
    · exact Or.inl rfl
    by_cases hk : k≤1
    · exact Or.inr (Or.inl hk)
    exact Or.inr (Or.inr (late_strict (by omega) le_rfl h))
  rintro ⟨hc,hh⟩
  cases online
  · exact ⟨_,_,lift_cost (late_end k s) le_rfl le_rfl le_rfl hc⟩
  rcases hh with h|hk|ht
  · contradiction
  · interval_cases k
    · obtain ⟨m,hm⟩ := four_running s
      exact ⟨m,_,lift_cost hm le_rfl le_rfl le_rfl hc⟩
    obtain ⟨m,hm⟩ := five_running s
    exact ⟨m,_,lift_cost hm le_rfl le_rfl le_rfl hc⟩
  obtain ⟨m,hm⟩ := late_slack s ht
  exact ⟨m,_,hm⟩

theorem exact_endpoints (k : ℕ) :
    (∃ A,pricedWindows A k (leastLoud k) ∧ registeredEnds A k (leastLoud k)) ↔ k≤1 := by
  rw [←late_exact false,late_iff]
  simp

end LateLaw

end Feedback

#print axioms Feedback.ten_vanish
#print axioms Feedback.twin_nonzero
#print axioms Feedback.twin_scale
#print axioms Feedback.radial_ratio
#print axioms Feedback.radial_strict
#print axioms Feedback.twin_floor
#print axioms Feedback.twin_factor
#print axioms Feedback.twin_square
#print axioms Feedback.twin_bound
#print axioms Feedback.guard_pos
#print axioms Feedback.guard_lower
#print axioms Feedback.guard_le
#print axioms Feedback.guard_limits
#print axioms Feedback.guard_price
#print axioms Feedback.guard_scale
#print axioms Feedback.hot_approx
#print axioms Feedback.twin_upper
#print axioms Feedback.free_hot
#print axioms Feedback.orbit_sides
#print axioms Feedback.orbit_far
#print axioms Feedback.orbit_move
#print axioms Feedback.point_payment
#print axioms Feedback.point_count
#print axioms Feedback.hot_count
#print axioms Feedback.hot_necessary
#print axioms Feedback.late_necessary
#print axioms Feedback.late_strict
#print axioms Feedback.late_required
#print axioms Feedback.late_sufficient
#print axioms Feedback.late_iff
#print axioms Feedback.exact_endpoints

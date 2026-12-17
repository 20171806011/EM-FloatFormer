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
namespace AutonomousGauge
open Real MeasureTheory Set


section Commitment
variable {S L : Type*} (f : S → Bool → S) (g : S → L)

def run (x : S) : List Bool → S
  | [] => x
  | b :: w => run (f x b) w

def sealedAt (x : S) := ∀ t : List Bool, g (run f x t)=g x

theorem run_append (x : S) (u v : List Bool) :
    run f x (u++v)=run f (run f x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons b t ih => exact ih _

theorem irrevocable {x : S} (h : sealedAt f g x) (t : List Bool) :
    sealedAt f g (run f x t) ∧ g (run f x t)=g x := by
  refine ⟨?_,h t⟩
  intro v
  rw [←run_append,h (t++v),h t]

theorem seal_of_closed {A : Set S} {l : L}
    (hc : ∀ x ∈ A, ∀ b, f x b ∈ A) (hc' : ∀ x ∈ A, g x=l)
    {x : S} (hx : x∈A) : sealedAt f g x := by
  intro t
  suffices h : run f x t∈A by rw [hc' _ h,hc' x hx]
  induction t generalizing x with
  | nil => exact hx
  | cons b t ih => exact ih (hc _ hx b)
end Commitment

theorem overlap_paid {a m s q : ℝ} (hm : a≤m) (hq : s*a≤q)
    (ht : s≤1) (ha : 0≤a) : s*a≤min m q :=
  le_min ((mul_le_of_le_one_left ha ht).trans hm) hq


/- Discrete path length of a positive family of weighted labelled forests.
   No passage to derivatives or integrating Fisher information is needed. -/
theorem log_gap {x y : ℝ} (hx : 0<x) (hy : 0<y) (hle : x≤y) :
    (y-x)^2 ≤ (x+y)*((y-x)*(log y-log x)) := by
  have hh := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hh
  have hr : y-x≤y*(log y-log x) := by
    have h : log x-log y + 1≤x/y := by linarith
    rw [le_div_iff₀ hy] at h
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hle)
  have h₂ := mul_nonneg hx.le (mul_nonneg (sub_nonneg.mpr hle)
    (sub_nonneg.mpr (Real.log_le_log hx hle)))
  linarith only [h₁,h₂]

theorem log_move {x y a t : ℝ} (hx : 0<x) (hy : 0<y) :
    2*a*t*|y-x| ≤ a^2*t^2*(x+y)+(y-x)*(log y-log x) := by
  have hg : (y-x)^2≤(x+y)*((y-x)*(log y-log x)) := by
    rcases le_total x y with h|h
    · exact log_gap hx hy h
    · linarith only [log_gap hy hx h]
  have hh := sq_nonneg (a*t*(x+y)-|y-x|)
  rw [sub_sq,sq_abs] at hh
  apply le_of_mul_le_mul_left _ (add_pos hx hy)
  linarith only [hh,hg]

structure Family (ι : Type*) [Fintype ι] (W : ℝ) where
  k : ι → ℝ
  wt : ℝ → ι → ℝ
  z : ℝ → ℝ
  lo : ∀ i, 0≤k i
  hi : ∀ i, k i≤W
  positive : ∀ t i, 0<wt t i
  norm : ∀ t, ∑ i, wt t i=1
  odds : ∀ x y i, log (wt y i)-log (wt x i)=(y-x)*k i+(z y-z x)

section Length
variable {ι : Type*} [Fintype ι] {W : ℝ} (G : Family ι W)
def avg (x : ℝ) := ∑ i, G.wt x i*G.k i

theorem range_avg (x : ℝ) : 0≤avg G x ∧ avg G x≤W := by
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (G.positive x i).le (G.lo i)),?_⟩
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (G.hi i) (G.positive x i).le)
  rwa [←Finset.sum_mul,G.norm,one_mul] at h

theorem move_sum {x y a : ℝ} (hxy : x<y) (ha : a^2=W) :
    2*a*(∑ i, |G.wt y i-G.wt x i|)≤2*W*(y-x)+(avg G y-avg G x) := by
  let d := y-x
  have h (i : ι) :
      2*a*d*|G.wt y i-G.wt x i| ≤ W*d^2*(G.wt x i+G.wt y i) +
        (d*(G.wt y i*G.k i-G.wt x i*G.k i) + (G.z y-G.z x)*(G.wt y i-G.wt x i)) := by
    have h₀ := log_move (a:=a) (t:=d) (G.positive x i) (G.positive y i)
    rw [ha,G.odds] at h₀
    unfold d at *
    linarith only [h₀]
  have h₀ := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,G.norm] at h₀
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hxy)
  unfold d at h₀
  unfold avg
  linarith only [h₀]

theorem positive_sum {x y a : ℝ} (hxy : x<y) (ha : a^2=W) :
    4*a*(∑ i, max (G.wt y i-G.wt x i) 0)≤2*W*(y-x)+(avg G y-avg G x) := by
  have hd (i : ι) :
      2*max (G.wt y i-G.wt x i) 0=|G.wt y i-G.wt x i|+(G.wt y i-G.wt x i) := by
    rcases le_total 0 (G.wt y i-G.wt x i) with h|h
    · rw [max_eq_left h,abs_of_nonneg h,two_mul]
    · rw [max_eq_right h,abs_of_nonpos h];ring
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hd i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,G.norm,G.norm] at hh
  linarith only [congrArg (fun (x : ℝ)=>a*x) hh,move_sum G hxy ha]

theorem abs_peak (x : ℕ → ℝ) {i n : ℕ} (hi : i≤n) :
    x i ≤ x 0+∑ j ∈ Finset.range n, max (x (j+1)-x j) 0 := by
  have hh := Finset.sum_le_sum (s:=Finset.range i)
    (fun j _ => le_max_left (x (j+1)-x j) (0:ℝ))
  rw [Finset.sum_range_sub] at hh
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j=>max (x (j+1)-x j) 0)
    (Finset.range_mono hi) (fun j _ _ => le_max_right _ _)
  linarith

theorem budget {a : ℝ} (z : ℕ → ℝ) (n : ℕ)
    (hz : ∀ j<n, z j<z (j+1))
    (hd : z n-z 0≤1) (ha : 1≤a) (hs : a^2=W)
    (idx : ι → ℕ) (hi : ∀ i,idx i≤n) :
    ∑ i, G.wt (z (idx i)) i ≤ 2*a := by
  have hp : 0<a := by linarith
  have hw : 0≤W := hs ▸ sq_nonneg _
  let d (j : ℕ) (i : ι) := max (G.wt (z (j+1)) i-G.wt (z j) i) 0
  have h₁ := Finset.sum_le_sum (s:=Finset.range n)
    (fun j hj => positive_sum G (hz j (Finset.mem_range.mp hj)) hs)
  change (∑ j ∈ Finset.range n, 4*a*(∑ i, d j i))≤
    ∑ j ∈ Finset.range n, (2*W*(z (j+1)-z j)+(avg G (z (j+1))-avg G (z j))) at h₁
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_range_sub,
    Finset.sum_range_sub (fun j=>avg G (z j))] at h₁
  have h₂ := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>abs_peak (fun j=>G.wt (z j) i) (hi i))
  change (∑ i, G.wt (z (idx i)) i) ≤
    ∑ i, (G.wt (z 0) i + ∑ j ∈ Finset.range n, d j i) at h₂
  rw [Finset.sum_add_distrib,G.norm,Finset.sum_comm] at h₂
  apply le_of_mul_le_mul_left _ (show 0<4*a by positivity)
  have hw' : a≤W := by nlinarith
  linarith only [hs,hw',hw,h₁,mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_le_mul_of_nonneg_left hd hw,(range_avg G (z n)).2,(range_avg G (z 0)).1]
end Length


/- Construct the family directly, using any positive multiplicities. -/
section Build
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def raw (k c : ι → ℝ) (x : ℝ) (i : ι) := c i*exp (k i*x)

theorem normalized {W : ℝ} (k c : ι → ℝ) (hc : ∀ i, 0<c i)
    (hk : ∀ i, 0≤k i) (hb : ∀ i,k i≤W) :
    ∃ G : Family ι W, ∀ x i, G.wt x i=raw k c x i/(∑ j, raw k c x j) := by
  let z (x : ℝ) := ∑ j, raw k c x j
  have hp (x : ℝ) (i : ι) : 0<raw k c x i := mul_pos (hc _) (exp_pos _)
  have hz (x : ℝ) : 0<z x := Finset.sum_pos (fun i _=>hp x i) Finset.univ_nonempty
  refine ⟨⟨k,fun x i=>raw k c x i/z x,fun x=>-log (z x),hk,hb,
    fun x i=>div_pos (hp x i) (hz x),?_,?_⟩,fun _ _=>rfl⟩
  · intro x
    rw [←Finset.sum_div]
    exact div_self (hz x).ne'
  · intro x y i
    rw [log_div (hp _ _).ne' (hz y).ne',log_div (hp _ _).ne' (hz x).ne']
    unfold raw
    rw [log_mul (hc i).ne' (exp_pos _).ne',log_mul (hc i).ne' (exp_pos _).ne',
      log_exp,log_exp]
    ring
end Build

theorem logit_span {x y : ℝ} (hx : 7/16≤x) (hy : y≤9/16)
    (h : x≤y) :
    log (y/(1-y))-log (x/(1-x)) ≤ 1 := by
  have h₀ : 0<x := by linarith
  have h₁ : 0<1-y := by linarith
  have h₂ : 0<1-x := by linarith
  have h₃ := log_le_sub_one_of_pos (div_pos (h₀.trans_le h) h₀)
  have h₄ := log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [log_div (h₀.trans_le h).ne' h₀.ne'] at h₃
  rw [log_div h₂.ne' h₁.ne'] at h₄
  rw [log_div (h₀.trans_le h).ne' h₁.ne',log_div h₀.ne' h₂.ne']
  have h₅ : y/x≤3/2 := by rw [div_le_iff₀ h₀]; linarith
  have h₆ : (1-x)/(1-y)≤3/2 := by rw [div_le_iff₀ h₁]; linarith
  linarith only [h₃,h₄,h₅,h₆]


/- Commit or disagree with a smoothed horizon: terminals at m alone are
   never replaced by a limit or time average. -/
theorem good_mass {μ ν E r p a : ℝ} (hr : 0<r) (hm : 0≤μ)
    (he : μ*(a-p)^2≤E) :
    min μ ν ≤ (if |a-p|≤r then ν else 0)+E/r^2 := by
  have h : 0≤E := (mul_nonneg hm (sq_nonneg _)).trans he
  split
  · exact (min_le_right μ ν).trans (le_add_of_nonneg_right (by positivity))
  · rename_i h'
    rw [zero_add]
    refine (min_le_left μ ν).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have hh := pow_le_pow_left₀ hr.le (not_le.mp h').le 2
    rw [sq_abs] at hh
    exact (mul_le_mul_of_nonneg_left hh hm).trans he

theorem threshold {E a b W : ℝ} (ha : 1≤a) (hs : a^2=W) (he : 0≤E)
    (hb : 0≤b) (hm : ∀ r : ℝ, 0<r → b≤32*r*a+E/r^2) :
    b^3 ≤ 8192*W*E := by
  have hp : 0<a := by linarith
  have hw : 0≤W := by rw [←hs]; positivity
  rcases hb.eq_or_lt with h|h
  · rw [←h,zero_pow (by decide : (3:ℕ)≠0)]; positivity
  have hx := hm (b/(64*a)) (by positivity)
  rw [show 32*(b/(64*a))*a=b/2 by field_simp;ring,
    ←sub_le_iff_le_add',le_div_iff₀ (by positivity)] at hx
  rw [←hs]
  field_simp at hx
  linarith only [hx]

theorem committed {a b W E : ℝ} (ha : 1/2≤a) (hb : a≤b) (h : b^3≤8192*W*E) :
    1≤65536*W*E := by
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (ha.trans hb) 3
  linarith only [h,hh]


/- Each comparison uses two paid bits per block.  A position has one
   address waiting for the first bit, and two waiting for the second. -/
def jump (d : ℤ) (x y : Bool) : ℤ :=
  if x then (if d=1 ∧ ¬y then 0 else 1)
  else (if d=-1 ∧ ¬y then 0 else -1)

def bit (p : ℝ) (x : Bool) := if x then p else 1-p

def pairMass (p : ℝ) (d z : ℤ) :=
  ∑ x : Bool, ∑ y : Bool, if jump d x y=z then bit p x*bit p y else (0:ℝ)

def up (p : ℝ) (d : ℤ) := if d=1 then p*p else p
def dn (p : ℝ) (d : ℤ) := if d=-1 then (1-p)*p else 1-p

theorem pair_law {d : ℤ} (hd : -1≤d) (hd' : d≤1) (p : ℝ) :
    pairMass p d 1=up p d ∧ pairMass p d (-1)=dn p d ∧
      pairMass p d 0=1-up p d-dn p d := by
  have h : d= -1 ∨ d=0 ∨ d=1 := by omega
  rcases h with rfl|rfl|rfl <;>
    simp [pairMass,jump,bit,up,dn] <;> constructor <;>
      ring

theorem elliptic {p : ℝ} (hp : 7/16≤p) (hp' : p≤9/16) (d : ℤ) :
    1/8≤up p d ∧ 1/8≤dn p d := by
  have h₁ := mul_le_mul hp hp (by norm_num) (by linarith)
  have h₂ := mul_le_mul (show 7/16≤1-p by linarith) hp (by norm_num) (by linarith)
  constructor
  · unfold up; split <;>linarith
  · unfold dn; split <;>linarith

def tilt (t : ℝ) := (log t-log (1-t))/(-log t)
def phi (p a : ℝ) := log (1-p)-(1+a)*log p

theorem tilt_range {t : ℝ} (ht : 7/16≤t) (ht' : t≤9/16) :
    -1≤tilt t ∧ tilt t≤1 ∧ phi t (tilt t)=0 := by
  have hp : 0<t := by linarith
  have hu : t<1 := by linarith
  have hn := Real.log_neg hp hu
  have hx : 0 < -log t := by linarith
  have hm := Real.log_nonpos (by linarith : 0≤1-t) (by linarith)
  have hq : t*t ≤ 1-t := by nlinarith
  have h₂ := Real.log_le_log (mul_pos hp hp) hq
  rw [log_mul hp.ne' hp.ne'] at h₂
  unfold phi tilt
  refine ⟨(le_div_iff₀ hx).mpr (by linarith),(div_le_iff₀ hx).mpr (by linarith),?_⟩
  have he : log t ≠ 0 := hn.ne
  field_simp [he]
  ring

theorem monotone_phi {p t a : ℝ} (ht : 0<t) (hp : p<1)
    (hle : t≤p) (ha : -1≤a) :
    phi p a - phi t a ≤ -(p-t) := by
  have h₁ : 0<1-t := by linarith
  have h₂ := log_le_sub_one_of_pos (div_pos (show 0<1-p by linarith) h₁)
  rw [log_div (by linarith) h₁.ne'] at h₂
  have hh : (1-p)/(1-t) ≤ 1-(p-t) := by
    rw [div_le_iff₀ h₁]
    linarith only [mul_nonneg ht.le (sub_nonneg.mpr hle)]
  unfold phi
  linarith only [h₂,hh,mul_le_mul_of_nonneg_left (log_le_log ht hle)
    (show 0≤1+a by linarith)]

def digit (a : ℝ) (j : ℕ) : ℤ := ⌊((j:ℝ)+1)*a⌋-⌊(j:ℝ)*a⌋

theorem digit_ok {a : ℝ} (ha : -1≤a) (ha' : a≤1) (j : ℕ) :
    -1≤digit a j ∧ digit a j≤1 := by
  unfold digit
  have h₁ := Int.floor_mono (show (j:ℝ)*a+(-1:ℤ)≤((j:ℝ)+1)*a by norm_num;linarith)
  have h₂ := Int.floor_mono (show ((j:ℝ)+1)*a≤(j:ℝ)*a+(1:ℤ) by norm_num;linarith)
  rw [Int.floor_add_intCast] at h₁ h₂
  omega

def pot (p a : ℝ) (j : ℕ) := exp ((j:ℝ)*(log (1-p)-log p)-⌊(j:ℝ)*a⌋*log p)

theorem envelope {p : ℝ} (hp : 0<p) (hp' : p≤1) (a : ℝ) (j : ℕ) :
    p*exp (j*phi p a)≤pot p a j ∧ pot p a j≤exp (j*phi p a) := by
  have h₁ := Int.floor_le ((j:ℝ)*a)
  have h₂ := Int.lt_floor_add_one ((j:ℝ)*a)
  have hl := Real.log_nonpos hp.le hp'
  unfold phi pot
  constructor
  · conv_lhs => lhs; rw [←Real.exp_log hp]
    rw [←Real.exp_add]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonpos_right h₂.le hl]
  · apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonpos_right h₁ hl]


theorem rate {p : ℝ} {d : ℤ} (hp : 0<p) (hp' : p<1)
    (hd : -1≤d) (hd' : d≤1) :
    log (dn p d)-log (up p d)=log (1-p)-log p-(d:ℝ)*log p := by
  have h : d= -1 ∨ d=0 ∨ d=1 := by omega
  rcases h with rfl|rfl|rfl <;>
    norm_num [dn,up,log_mul hp.ne' hp.ne',log_mul (show 1-p≠0 by linarith) hp.ne'];ring

theorem balance {p a : ℝ} (hp : 7/16≤p) (hp' : p≤9/16) (ha : -1≤a) (ha' : a≤1)
    (j : ℕ) :
    up p (digit a j)*pot p a (j+1)=dn p (digit a j)*pot p a j := by
  have h := rate (show 0<p by linarith) (by linarith) (digit_ok ha ha' j).1 (digit_ok ha ha' j).2
  have hu := elliptic hp hp' (digit a j)
  have hu' : 0<up p (digit a j) := by linarith [hu.1]
  have hd' : 0<dn p (digit a j) := by linarith [hu.2]
  have hx : log (up p (digit a j)*pot p a (j+1))=log (dn p (digit a j)*pot p a j) := by
    unfold pot
    rw [log_mul hu'.ne' (exp_pos _).ne',log_mul hd'.ne' (exp_pos _).ne',log_exp,log_exp]
    unfold digit at h ⊢
    rw [Nat.cast_add,Nat.cast_one]
    rw [Int.cast_sub] at h
    linarith only [h]
  exact Real.log_injOn_pos (mul_pos hu' (exp_pos _)) (mul_pos hd' (exp_pos _)) hx

theorem harmonic {w : ℕ → ℝ} {j : ℕ} {u d : ℝ} (h : u*w (j+1)=d*w j) :
    (∑ i ∈ Finset.range (j+1), w i) =
    u*(∑ i ∈ Finset.range (j+2), w i)+d*(∑ i ∈ Finset.range j, w i)+
      (1-u-d)*(∑ i ∈ Finset.range (j+1), w i) := by
  rw [Finset.sum_range_succ _ (j+1),Finset.sum_range_succ _ j]
  linarith only [h]

theorem oriented {p u x y : ℝ} (hp : 7/16≤p) (hp' : p≤9/16)
    (j k : ℕ)
    (hj : x=(j:ℝ)*phi p u) (hk : y=(k:ℝ)*phi p u) :
    pot p u k ≤ 3*exp (y-x)*pot p u j := by
  have hp₀ : 0<p := by linarith
  have h₁ := (envelope hp₀ (by linarith) u j).1
  have h₂ := (envelope hp₀ (by linarith) u k).2
  rw [←hj] at h₁
  rw [←hk] at h₂
  have h₃ : exp x≤3*pot p u j := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hp (exp_pos x).le,exp_pos x]
  have hd := mul_le_mul_of_nonneg_left h₃ (exp_pos (y-x)).le
  rw [←exp_add,sub_add_cancel] at hd
  linarith only [h₂,hd]

theorem pair_floor {u B w D p : ℝ} (hu : 1/8≤u) (hw : 0<w)
    (hd : 0<D) (hh : D≤6*B*w) (h : u*w/D≤p) : 1≤64*B*p := by
  rw [div_le_iff₀ hd] at h
  have hp : 0≤p := by
    by_contra! h'
    linarith only [mul_neg_of_neg_of_pos h' hd,h,mul_pos (show 0<u by linarith) hw]
  apply le_of_mul_le_mul_right _ hw
  linarith only [mul_le_mul_of_nonneg_left hh hp,h,mul_le_mul_of_nonneg_right hu hw.le,hw]


theorem half_error {a b : ℕ → ℝ} {c : ℝ} {B : ℕ}
    (hc : 0≤c) (h : ∀ i<B, a i ≤ c*b i)
    (ha : 0≤ ∑ i ∈ Finset.range B, a i)
    (hb : 0< ∑ i ∈ Finset.range B, b i) :
    (∑ i ∈ Finset.range B, a i)/((∑ i ∈ Finset.range B, a i)+
      (∑ i ∈ Finset.range B, b i)) ≤ c := by
  rw [div_le_iff₀ (by positivity)]
  have hh := Finset.sum_le_sum (s:=Finset.range B) (fun i hi=>h i (Finset.mem_range.mp hi))
  rw [←Finset.mul_sum] at hh
  linarith only [hh,mul_nonneg hc ha]

/- No timing data is supplied to a comparator, even on a tie.
   For the number of returns, the probability of no *further* return,
   conditional on arrival, is at least 1/(64 B). -/
theorem visits {a : ℕ → ℝ} {B : ℝ} (hb : 0<B) (ha : a 0≤1) (n : ℕ)
    (h : ∀ j<n, a j≤64*B*(a j-a (j+1))) (hp : 0≤a n) :
    ∑ j ∈ Finset.range n,a j ≤ 64*B := by
  have hh := Finset.sum_le_sum (s:=Finset.range n) (fun j hj=>h j (Finset.mem_range.mp hj))
  rw [←Finset.mul_sum,Finset.sum_range_sub'] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ha hb.le,mul_nonneg hb.le hp]

theorem deadline {B τ p : ℝ} (hb : 0<B) (ht : τ≤128*B^2)
    (h : 256*B^2*p≤τ) : p ≤ 1/2 := by
  apply le_of_mul_le_mul_left _ (show 0<256*B^2 by positivity)
  linarith only [h,ht]

theorem blocks {f : ℕ → ℝ} (h₀ : f 0≤1)
    (h : ∀ j, f (j+1)≤f j/2) (n : ℕ) : f n≤(1/2:ℝ)^n := by
  induction n with
  | zero => simpa using h₀
  | succ n ih => rw [pow_succ]; linarith only [h n,ih]

theorem far_test {B d r x : ℝ} (hb : 0<B) (hx : r/4≤x) (hd : 8*d=B*r/4) :
    exp (-(B*x)) ≤ exp (-(8*d)) :=
  exp_le_exp.mpr (by linarith only [hd,mul_le_mul_of_nonneg_left hx hb.le])

theorem geometric {i : ℕ} : exp (- (i:ℝ))≤(1/2:ℝ)^i := by
  rw [exp_neg,←one_div,div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  simpa only [←exp_nat_mul,mul_one] using
    pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
      (show 2≤exp 1 by linarith [Real.add_one_le_exp 1]) i

theorem allocate {x a r : ℝ} (hx : |x-a|≤r)
    (u v : Bool)
    (hl : u=true → a-r/4-x<r/4)
    (hh : u=false → x-(a-r/4)<r/4)
    (hl' : u=true → v=true → a+r/4-x<r/4)
    (hh' : u=true → v=false → x-(a+r/4)<r/4) :
    |x-(if u then (if v then a+r/2 else a) else a-r/2)|≤r/2 := by
  rw [abs_le] at *
  cases u <;> cases v <;> simp at * <;> constructor <;>linarith

theorem fault_price {x y a r : ℝ} (hx : |x-a|≤r) (hy : |y-a|≤r) :
    (y-x)^2≤4*r^2 := by
  rw [abs_le] at *
  have hh : |y-x|≤2*r := abs_le.mpr (by constructor <;> linarith)
  have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at h
  linarith only [h]

theorem scale_step {i d B : ℝ} (hb : B=512*i*d) :
    24*i*B=12288*i^2*d ∧ 8192*B^2*d=2147483648*i^2*d^3 := by
  rw [hb]
  constructor <;> ring
end AutonomousGauge
end
#print axioms AutonomousGauge.run_append
#print axioms AutonomousGauge.irrevocable
#print axioms AutonomousGauge.seal_of_closed
#print axioms AutonomousGauge.overlap_paid
#print axioms AutonomousGauge.log_gap
#print axioms AutonomousGauge.log_move
#print axioms AutonomousGauge.range_avg
#print axioms AutonomousGauge.move_sum
#print axioms AutonomousGauge.positive_sum
#print axioms AutonomousGauge.abs_peak
#print axioms AutonomousGauge.budget
#print axioms AutonomousGauge.normalized
#print axioms AutonomousGauge.logit_span
#print axioms AutonomousGauge.good_mass
#print axioms AutonomousGauge.threshold
#print axioms AutonomousGauge.committed
#print axioms AutonomousGauge.pair_law
#print axioms AutonomousGauge.elliptic
#print axioms AutonomousGauge.tilt_range
#print axioms AutonomousGauge.monotone_phi
#print axioms AutonomousGauge.digit_ok
#print axioms AutonomousGauge.envelope
#print axioms AutonomousGauge.rate
#print axioms AutonomousGauge.balance
#print axioms AutonomousGauge.harmonic
#print axioms AutonomousGauge.oriented
#print axioms AutonomousGauge.pair_floor
#print axioms AutonomousGauge.half_error
#print axioms AutonomousGauge.visits
#print axioms AutonomousGauge.deadline
#print axioms AutonomousGauge.blocks
#print axioms AutonomousGauge.far_test
#print axioms AutonomousGauge.geometric
#print axioms AutonomousGauge.allocate
#print axioms AutonomousGauge.fault_price
#print axioms AutonomousGauge.scale_step

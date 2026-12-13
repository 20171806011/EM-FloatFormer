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
namespace StreamGauge
open Real MeasureTheory Set


/- The transducer receives one bit per step. Its intermediate order
   dependence is unrestricted; only the statistic at the end is symmetric. -/
section Update
variable {W I : Type*}

def step (f : ℕ → W → Bool → W) (t : ℕ) (w : W) : List Bool → W
  | [] => w
  | b :: bs => step f (t+1) (f t w b) bs

theorem append (f : ℕ → W → Bool → W) (t : ℕ) (w : W) (a b : List Bool) :
    step f t w (a++b) = step f (t+a.length) (step f t w a) b := by
  induction a generalizing t w with
  | nil => simp [step]
  | cons u v ih =>
    simp only [List.cons_append,List.length_cons,step]
    rw [ih,show t+1+v.length=t+(v.length+1) by omega]

def binary (t k : ℕ) := List.replicate k true ++ List.replicate (t-k) false

theorem binary_length {t k : ℕ} (h : k≤t) : (binary t k).length=t := by
  simp only [binary,List.length_append,List.length_replicate];omega

theorem binary_count (t k : ℕ) : (binary t k).count true=k := by
  simp [binary,List.count_replicate]

structure Machine (I W : Type*) (n : ℕ) where
  init : I → W
  next : ℕ → W → Bool → W
  read : W → ℝ
  g : I → ℤ → ℝ
  final : ∀ i (b : List Bool), b.length=n →
    read (step next 0 (init i) b) = g i (b.count true)

def prefixState {n : ℕ} (f : Machine I W n) (i : I) (t : ℕ) (k : ℤ) :=
  step f.next 0 (f.init i) (binary t k.toNat)

def shiftEq (f g : ℤ → ℝ) (a b d : ℤ) : Prop :=
  ∀ z, a≤z → z≤b → f z=g (z+d)

theorem prefix_shift {n t : ℕ} (f : Machine I W n) {i j : I} {a b k l : ℤ}
    (hk : 0≤k) (hk' : k≤t) (hl : 0≤l) (hl' : l≤t)
    (ha : k≤a) (hb : b≤k+((n:ℤ)-t))
    (hs : prefixState f i t k=prefixState f j t l) :
    shiftEq (f.g i) (f.g j) a b (l-k) := by
  intro z hz hz'
  let u := binary t k.toNat
  let v := binary t l.toNat
  let w := binary (n-t) (z-k).toNat
  have hu : u.length=t := binary_length (by omega)
  have hv : v.length=t := binary_length (by omega)
  have hw : w.length=n-t := binary_length (by omega)
  have hu₀ := f.final i (u++w) (by rw [List.length_append,hu,hw];omega)
  have hv₀ := f.final j (v++w) (by rw [List.length_append,hv,hw];omega)
  change step f.next 0 (f.init i) u = step f.next 0 (f.init j) v at hs
  rw [append,hu,hs] at hu₀
  rw [append,hv] at hv₀
  have h := hu₀.symm.trans hv₀
  have he : ((u++w).count true:ℤ)=z := by
    rw [List.count_append,binary_count,binary_count];omega
  have he' : ((v++w).count true:ℤ)=z+(l-k) := by
    rw [List.count_append,binary_count,binary_count];omega
  rwa [he,he'] at h
end Update

/- A same-source prefix merge forces an arithmetic progression of exact
   equalities over a central interval, without irreducibility assumptions. -/
theorem walk_nat {g : ℤ → ℝ} {a b d : ℤ} (hd : 0<d)
    (h : shiftEq g g a b d) {z : ℤ} (hz : a≤z) (k : ℕ)
    (he : z+d*k≤b) : g z=g (z+d*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc] at he ⊢
    exact (ih (by omega)).trans (h _ (by have := mul_nonneg hd.le (Int.natCast_nonneg k); omega)
      (by omega))

theorem walk_int {g : ℤ → ℝ} {a b d : ℤ} (hd : 0<d)
    (h : shiftEq g g a b d) {z k : ℤ} (hz : a≤z) (hz' : z≤b)
    (he : a≤z+d*k) (he' : z+d*k≤b) : g z=g (z+d*k) := by
  by_cases hs : 0≤k
  · simpa only [Int.toNat_of_nonneg hs] using walk_nat hd h hz k.toNat
      (by rwa [Int.toNat_of_nonneg hs])
  · have heq : z+d*k+d*↑(-k).toNat=z := by
      rw [Int.toNat_of_nonneg (by omega : 0≤-k)];ring
    have h₁ := walk_nat hd h he (-k).toNat (by rwa [heq])
    rw [heq] at h₁
    exact h₁.symm

theorem adjust {g : ℤ → ℝ} {a b d H : ℤ} (hd : 0<d) (hd' : d≤H)
    (h : shiftEq g g a b d) (r : ℤ) :
    ∃ l : ℤ, |l-r|≤H ∧ ∀ z : ℤ, a≤z → z≤b → a+H≤z+r → z+r≤b-H → g z=g (z+l) := by
  have h₀ := Int.emod_nonneg r hd.ne'
  have h₁ := Int.emod_lt_of_pos r hd
  have h₂ := Int.emod_add_mul_ediv r d
  refine ⟨d*(r/d),abs_le.mpr ⟨by omega,by omega⟩,?_⟩
  intro z ha hb hz hz'
  exact walk_int hd h ha hb (by omega) (by omega)


/- Packing for a shared work register. No partition of W into
   equally-sized old-name cells (or into cells at all) is assumed. -/
structure Band (X I W : Type*) (H : ℕ) where
  old : X → I
  cnt : X → ℤ
  state : X → Fin (H+1) → W
  g : I → ℤ → ℝ
  relation : X → X → Prop
  shared : ∀ x y, old x=old y → relation x y
  locked : ∀ x y i j, state x i=state y j → relation x y
  a : ℤ
  b : ℤ
  central : X → Set ℤ
  inner : ∀ x z, z ∈ central x → a≤z ∧ z≤b
  aligned : ∀ x y z, z ∈ central x →
    a+H≤z+(cnt y-cnt x) ∧ z+(cnt y-cnt x)≤b-H
  splice : ∀ x y i j, state x i=state y j →
    shiftEq (g (old x)) (g (old y)) a b ((cnt y+j.val)-(cnt x+i.val))
  clash : ∀ x y, x≠y → relation x y → ∀ l : ℤ, |l-(cnt y-cnt x)|≤H →
    (∀ z ∈ central x, g (old x) z=g (old y) (z+l)) → False

section Packing
variable {X I W : Type*} {H : ℕ} (F : Band X I W H)

def active (x : X) := ∃ y, x≠y ∧ F.old x=F.old y

theorem different {x y : X} {i j : Fin (H+1)}
    (hs : F.state x i=F.state y j) : x=y := by
  by_contra hne
  apply F.clash x y hne (F.locked _ _ _ _ hs)
    ((F.cnt y+j.val)-(F.cnt x+i.val)) (by rw [abs_le];constructor <;> omega)
  intro z hz
  exact F.splice _ _ _ _ hs z (F.inner _ _ hz).1 (F.inner _ _ hz).2

theorem same {x : X} (ha : active F x) {i j : Fin (H+1)} (h : i<j)
    (hs : F.state x i=F.state x j) : False := by
  obtain ⟨y,hne,he⟩ := ha
  let d : ℤ := (F.cnt x+j.val)-(F.cnt x+i.val)
  obtain ⟨l,hl,hh⟩ := adjust (d:=d) (H:=↑H) (by unfold d;omega) (by unfold d;omega)
    (F.splice _ _ _ _ hs) (F.cnt y-F.cnt x)
  apply F.clash _ _ hne (F.shared x y he) l hl
  intro z hz
  rw [←he]
  exact hh z (F.inner _ _ hz).1 (F.inner _ _ hz).2
    (F.aligned _ _ _ hz).1 (F.aligned _ _ _ hz).2

theorem pooled : Function.Injective
    (fun p : {x // active F x} × Fin (H+1) => F.state p.1.val p.2) := by
  rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,_⟩,j⟩ h
  change F.state x i=F.state y j at h
  obtain rfl := different F h
  rcases lt_trichotomy i j with hi|hi|hi
  · exact (same F hx hi h).elim
  · rw [hi]
  · exact (same F hx hi h.symm).elim

include F in
theorem packing [Fintype X] [Fintype I] [Fintype W] :
    (Fintype.card X-Fintype.card I)*(H+1) ≤ Fintype.card W := by
  classical
  have hinj : Function.Injective (fun p : {x // ¬active F x} => F.old p.val) := by
    rintro ⟨x,hx⟩ ⟨y,_⟩ he
    apply Subtype.ext
    by_contra hne
    exact hx ⟨y,hne,he⟩
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_subtype_compl] at h
  have hw := Fintype.card_le_of_injective _ (pooled F)
  rw [Fintype.card_prod,Fintype.card_fin] at hw
  exact (Nat.mul_le_mul_right _ (show Fintype.card X-Fintype.card I ≤
    Fintype.card {x // active F x} by omega)).trans hw
end Packing


/- Coalescence is tested on *probability mass*, not a worst input word.
   A common mass lower bound per count is c. -/
theorem shifted {J S : Finset ℤ} {p q f g : ℤ → ℝ} {a b c E : ℝ} {l : ℤ}
    (hs : S ⊆ J) (ht : ∀ k ∈ S, k+l ∈ J)
    (hp : ∀ k ∈ J, 0≤p k) (hq : ∀ k ∈ J, 0≤q k)
    (h₁ : ∀ k ∈ S, c≤p k) (h₂ : ∀ k ∈ S, c≤q (k+l)) (hc : 0≤c)
    (he : ∀ k ∈ S, f k=g (k+l))
    (hr : ∑ k ∈ J, p k*(f k-a)^2 ≤ E) (hr' : ∑ k ∈ J, q k*(g k-b)^2 ≤ E) :
    (S.card:ℝ)*c*(a-b)^2 ≤ 4*E := by
  have h₃ : ∑ k ∈ S, p k*(f k-a)^2 ≤ E := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun i hi _=>mul_nonneg (hp i hi) (sq_nonneg _))).trans hr
  have h₄ : ∑ k ∈ S, q (k+l)*(g (k+l)-b)^2 ≤ E := by
    refine (Finset.sum_le_sum_of_injOn (fun k=>k+l) ?_ ?_ ?_ ?_).trans hr'
    · intro i _ j _ hh; exact add_right_cancel hh
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      exact ht i hi
    · exact fun _ _=>le_rfl
    · exact fun i hi _=>mul_nonneg (hq i hi) (sq_nonneg _)
  have hh : ∑ _ ∈ S, c*(a-b)^2 ≤
      ∑ k ∈ S, (2*(p k*(f k-a)^2)+2*(q (k+l)*(g (k+l)-b)^2)) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [←he k hk]
    linarith only [mul_le_mul_of_nonneg_right (h₁ k hk) (sq_nonneg (f k-a)),
      mul_le_mul_of_nonneg_right (h₂ k hk) (sq_nonneg (f k-b)),
      mul_nonneg hc (sq_nonneg (2*f k-a-b))]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hh
  linarith only [hh,h₃,h₄]

theorem positive_clash {gap E c : ℝ} (he : 0<E) {s : ℝ} (hs : 1≤s)
    (hm : 1≤128*c*s) (hd : 4096*s*E≤gap^2)
    (h : c*gap^2≤4*E) : False := by
  have hc : 0<c := by
    by_contra! hh
    linarith only [hm,mul_nonpos_of_nonpos_of_nonneg hh (by linarith : 0≤s)]
  linarith only [h,he,mul_le_mul_of_nonneg_right hm he.le,mul_le_mul_of_nonneg_left hd hc.le]

/- Chebyshev and the mode: total centered second moment n/4 or less;
   at most 3 sqrt n outcomes in the central block. -/
theorem mode_floor {J S : Finset ℤ} {P : ℤ → ℝ} {n r d p : ℝ} (hn : 0<n)
    (hs : S⊆J) (hp : ∀ k∈J, 0≤P k) (hm : ∀ k∈S, P k≤p)
    (h₀ : ∑ k∈J, P k=1)
    (h₂ : ∑ k∈J, P k*((k:ℝ)-d)^2 ≤ n/4)
    (ho : ∀ k∈J, k∉S → n≤((k:ℝ)-d)^2)
    (hr : (S.card:ℝ)≤3*r) (h : 0≤p) :
    1≤4*r*p := by
  classical
  have ht : ∑ k∈J\S, P k*n ≤ n/4 := by
    refine (Finset.sum_le_sum (s:=J\S) (g:=fun k=>P k*((k:ℝ)-d)^2)
      (fun k hk => mul_le_mul_of_nonneg_left
        (ho k (Finset.mem_sdiff.mp hk).1 (Finset.mem_sdiff.mp hk).2)
        (hp k (Finset.mem_sdiff.mp hk).1))).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun k hk _=>mul_nonneg (hp k hk) (sq_nonneg _))).trans h₂
  rw [←Finset.sum_mul] at ht
  have ht' : ∑ k∈J\S, P k ≤ 1/4 := by
    apply le_of_mul_le_mul_right _ hn
    linarith
  have h₁ := Finset.sum_sdiff hs (f:=P)
  have hw := Finset.sum_le_card_nsmul S P p hm
  rw [nsmul_eq_mul] at hw
  linarith only [ht',h₀,h₁,hw,mul_le_mul_of_nonneg_right hr h]

theorem kl {x p : ℝ} (hx : 0<x) (hx' : x<1) (hp : 0<p) (hp' : p<1)
    (hv : 1≤5*p*(1-p)) :
    x*log (x/p)+(1-x)*log ((1-x)/(1-p))≤5*(x-p)^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hp)) hx.le
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (div_pos (sub_pos.mpr hx') (sub_pos.mpr hp'))) (sub_nonneg.mpr hx'.le)
  have ht : x*(x/p-1)+(1-x)*((1-x)/(1-p)-1) = (x-p)^2/(p*(1-p)) := by
    have h : 0<1-p := by linarith
    field_simp;ring
  refine (add_le_add h₁ h₂).trans (ht.le.trans ?_)
  rw [div_le_iff₀ (mul_pos hp (sub_pos.mpr hp'))]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (x-p))]

theorem shift_radius {x r s c : ℝ} (hc : s^2=c)
    (h : |x|≤r/4+r*s/32) :
    5*x^2≤r^2*(1+c/64) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  rw [←hc]
  linarith only [hh,sq_nonneg (r/4-r*s/32),sq_nonneg r,sq_nonneg (r*s)]


theorem coarse_exp {v M : ℝ} (hm : 1≤M) (h : v≤1+(1+log M)/64) :
    exp v ≤ 8*M := by
  have hp : 0<M := by linarith
  have hu := exp_bound_div_one_sub_of_interval (show (0:ℝ)≤3/5 by norm_num) (by norm_num)
  have hs : exp (3/5)*exp (3/5)≤8 := by
    nlinarith only [hu,exp_pos (3/5)]
  have ht : v ≤ (3/5+3/5)+log M := by linarith only [h,log_nonneg hm]
  apply (exp_le_exp.mpr ht).trans
  rw [exp_add,exp_add,exp_log hp]
  exact mul_le_mul_of_nonneg_right hs hp.le

theorem overlap_mass {r v P C M : ℝ} (hr : 0<r) (hm : 1≤M)
    (h : v≤1+(1+log M)/64) (hc : r/4≤C)
    (hp : 1/(4*r)*exp (-v)≤P) :
    1≤128*(C*P)*M := by
  have he := coarse_exp hm h
  have hM : 0<M := by linarith
  have h₀ := mul_le_mul hc hp (by positivity) (by linarith)
  have h₁ : 1/(16*exp v) ≤ C*P := by
    rw [exp_neg] at h₀
    refine le_trans (le_of_eq ?_) h₀
    field_simp;norm_num
  rw [div_le_iff₀ (by positivity)] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left he (show 0≤C*P from le_trans (by positivity) h₀)]

theorem affinity_floor {p q : ℝ} (hp : 1/4≤p) (hp' : p≤3/4)
    (hq : 1/4≤q) (hq' : q≤3/4) :
    1-(p-q)^2 ≤ √p*√q+√(1-p)*√(1-q) := by
  have hl (x y : ℝ) (hx : 1/4≤x) (hy : 1/4≤y) :
      (√x-√y)^2≤(x-y)^2 := by
    have h₀ := sq_sqrt (show 0≤x by linarith)
    have h₁ := sq_sqrt (show 0≤y by linarith)
    have h₂ : 1≤(√x+√y)^2 := by
      have ha : 1/2≤√x := by nlinarith [sqrt_nonneg x]
      have hb : 1/2≤√y := by nlinarith [sqrt_nonneg y]
      nlinarith
    rw [show x-y=(√x-√y)*(√x+√y) by linarith only [h₀,h₁],mul_pow]
    simpa using mul_le_mul_of_nonneg_left h₂ (sq_nonneg (√x-√y))
  have h₁ := hl p q hp hq
  have h₂ := hl (1-p) (1-q) (by linarith) (by linarith)
  linarith only [h₁,h₂,sq_sqrt (show 0≤p by linarith),sq_sqrt (show 0≤q by linarith),
    sq_sqrt (show 0≤1-p by linarith),sq_sqrt (show 0≤1-q by linarith)]

theorem bern_exp {d A : ℝ} (h : d^2≤1/2) (ha : 1-d^2≤A) (n : ℕ) :
    exp (-4*n*d^2)≤ (A^n)^2 := by
  have ht : exp (-(2*d^2)) ≤ 1-d^2 := by
    rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
    have he := add_one_le_exp (2*d^2)
    linarith only [mul_le_mul_of_nonneg_left he (show 0≤1-d^2 by linarith),
      mul_le_mul_of_nonneg_left h (sq_nonneg d)]
  have hh := pow_le_pow_left₀ (exp_pos _).le (ht.trans ha) n
  have h₂ := pow_le_pow_left₀ (by positivity : 0≤exp (-(2*d^2))^n) hh 2
  rw [←exp_nat_mul,sq (exp _),←exp_add] at h₂
  convert h₂ using 2;ring

theorem old_curve {D M n d : ℝ} (hM : 1≤M) (hD : 0<D) (hd : d^2≤D)
    (hs : D≤M^2*d^2) (ht : 4*n*D≤1/2+log M) :
    D/(24*M^2) ≤ d^2*exp (-4*n*d^2)/8 := by
  have hp : 0<M := by linarith
  have h₁ : exp (4*n*D)≤2*M := by
    have hh := exp_bound_div_one_sub_of_interval (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
    norm_num at hh
    apply (exp_le_exp.mpr ht).trans
    rw [exp_add,exp_log hp]
    exact mul_le_mul_of_nonneg_right hh hp.le
  let t := d^2/D
  have h₀ : 0≤t := by unfold t; positivity
  have h₂ : t≤1 := (div_le_one hD).mpr hd
  have he := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (4*n*D)) (sub_nonneg.mpr h₂) h₀
    (show 1-t+t=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at he
  rw [show t*(4*n*D)=4*n*d^2 by unfold t;field_simp] at he
  have ee : exp (4*n*d^2)≤1+t*(2*M) := by
    linarith only [he,mul_le_mul_of_nonneg_left h₁ h₀,h₀]
  have hh : D*exp (4*n*d^2)≤3*M^2*d^2 := by
    have hz := mul_le_mul_of_nonneg_left ee hD.le
    rw [show D*(1+t*(2*M))=D+2*M*d^2 by unfold t;field_simp] at hz
    linarith only [hs,hz,mul_le_mul_of_nonneg_right (show M≤M^2 by nlinarith) (sq_nonneg d)]
  rw [show (-4:ℝ)*n*d^2= -(4*n*d^2) by ring,exp_neg]
  field_simp
  ring_nf at hh ⊢
  linarith only [hh]

theorem locked_spacing {E M n d : ℝ} (he : 0<E) (hn : 0≤n)
    (hs : 4096*E≤d^2) (hl : 16384*n*M*E≤1)
    (ho : d^2*exp (-4*n*d^2)/8≤E) :
    4096*M*E≤d^2 := by
  by_contra! h
  have ht : 4*n*d^2 ≤1 := by
    linarith only [hl,mul_le_mul_of_nonneg_left h.le hn]
  have hx : exp (4*n*d^2)≤8 := by
    simpa using coarse_exp (M:=1) (by norm_num) (v:=4*n*d^2) (by rw [log_one];linarith)
  rw [show (-4:ℝ)*n*d^2= -(4*n*d^2) by ring,exp_neg] at ho
  field_simp at ho
  rw [show d^2*4*n=4*n*d^2 by ring] at ho
  linarith only [hs,he,ho,mul_le_mul_of_nonneg_left hx he.le]


/- Actual word-by-word accumulator. Reachable sums need no saturation;
   the same circuit also defines a transition at the largest address. -/
def inc (cap : ℕ) (_ : ℕ) (x : ℕ) (b : Bool) :=
  min cap (x + if b then 1 else 0)

theorem actual_sum (cap t x : ℕ) (s : List Bool)
    (h : x+s.length≤cap) :
    step (inc cap) t x s = x + s.count true := by
  induction s generalizing t x with
  | nil => simp [step]
  | cons b s ih =>
    rw [List.length_cons] at h
    rw [step]
    cases b
    · change step _ _ (min cap (x+0)) _ = _
      rw [min_eq_right (by omega), ih _ _ (by omega)]
      simp
    · change step _ _ (min cap (x+1)) _ = _
      rw [min_eq_right (by omega), ih _ _ (by omega)]
      simp; omega

theorem prefix_pools {n stride r t : ℕ} (hs : stride≤t)
    (hc : (r+1)*stride + t≤n) :
    step (inc n) 0 (r*stride) (binary t stride)=
      step (inc n) 0 ((r+1)*stride) (binary t 0) := by
  rw [Nat.add_mul,one_mul] at hc
  rw [actual_sum _ _ _ _ (by rw [binary_length hs];omega),
      actual_sum _ _ _ _ (by rw [binary_length (Nat.zero_le t),Nat.add_mul,one_mul];omega),
      binary_count,binary_count,Nat.add_mul,one_mul];omega

theorem addresses {n g h s W : ℕ} (hn : 0<n) (hg : g*s≤2*n)
    (hw : 4*h*n≤W) :
    h*(n+(g-1)*s+1)≤W := by
  have hs := Nat.mul_le_mul_right s (Nat.sub_le g 1)
  have hh := Nat.mul_le_mul_left h (show n+(g-1)*s+1≤4*n by omega)
  exact hh.trans (by rw [show h*(4*n)=4*h*n by ring];exact hw)

theorem block_sep {a r u B v δ s : ℝ} (ha : 1≤a) (hb : 0<B)
    (hr : r*(δ+s)≤5*B/16) (hd : δ≤B/8) (hv : v≤B/8)
    (h : a*B ≤ u+r*(δ+s)) (hu : u≤2*v+δ) : False := by
  linarith only [hr,hd,hv,h,hu,mul_le_mul_of_nonneg_right ha hb.le,hb]

theorem local_offset {r v δ s : ℝ} (_hr : 0≤r) (hv : 0≤v)
    (hd : 0≤δ) (hs : 0<s) (h : r*(δ+s)≤2*v+δ) :
    r≤1+2*v/s := by
  by_cases hh : r≤1
  · exact hh.trans (by linarith [show 0≤2*v/s by positivity])
  · rw [←sub_le_iff_le_add',le_div_iff₀ hs]
    linarith only [h,hs,mul_le_mul_of_nonneg_right (not_le.mp hh).le hd]

theorem small_error {r v δ s u : ℝ} (hr : 0≤r) (hv : 0≤v)
    (hd : 0≤δ) (hs : 0<s) (h : r*(δ+s)≤2*v+δ)
    (he : |u|≤δ/2+r*δ) :
    u^2≤(9/2+8*(v/s)^2)*δ^2 := by
  have hw := mul_le_mul_of_nonneg_right (local_offset hr hv hd hs h) hd
  have ha : |u|≤(3/2+2*(v/s))*δ := by rw [←mul_div_assoc]; linarith only [he,hw]
  have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs,mul_pow] at hh
  linarith only [hh,mul_nonneg (sq_nonneg (3/2-2*(v/s))) (sq_nonneg δ)]

theorem large_error {u v B δ t : ℝ} (hv : B/8<v)
    (hd : δ≤B/8) (ht : t≤B/16) (he : |u|≤2*v+3*δ/2+t) :
    u^2≤16*v^2 := by
  have hu : |u|≤4*v := by linarith only [he,hv,hd,ht]
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h
  linarith only [h]

theorem alias_tail {n B M N : ℝ} (hm : 1≤M) (hn : 0<n) (hN : 0<N) (hc : N≤M)
    (hB : 256*n*(1+log M)≤B^2) :
    32*((B/8)^2+n/2)*exp (-2*(B/8)^2/n)≤(B/N)^2 := by
  have hp : 0<M := by linarith
  have hl := log_nonneg hm
  have h₀ : 256*n≤B^2 := by linarith only [hB,mul_nonneg hn.le hl]
  have ha : -2*(B/8)^2/n ≤ -(log M+log M) := by
    rw [div_le_iff₀ hn]
    linarith only [hB,hn,mul_nonneg hn.le hl]
  have he := exp_le_exp.mpr ha
  rw [exp_neg,exp_add,exp_log hp,←sq,←one_div] at he
  have h₁ : 32*((B/8)^2+n/2)≤B^2 := by linarith
  refine (mul_le_mul h₁ he (exp_pos _).le (sq_nonneg B)).trans ?_
  rw [←mul_div_assoc,mul_one,div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg B) (by positivity)
    (pow_le_pow_left₀ hN.le hc 2)


/- Merge the independent, actually paid cut bounds. -/
theorem cap_lower {W E n c : ℝ} (he : 0<E) (hx : 0≤n) (hc : 0≤c)
    (h : √(n*c) ≤ 65536*W*√E) :
    n*c ≤ (65536:ℝ)^2*W^2*E := by
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rw [sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt he.le] at hh
  exact hh

theorem combine {W E n m c a z : ℝ} (he : 0<E) (hm : 1≤m) (hw : 0≤W)
    (hc : 0≤c) (hz : z^2=a*c)
    (ho : a ≤ 3072*n*m^2*E)
    (hp : n*c ≤ (65536:ℝ)^2*W^2*E) :
    z ≤ 4194304*m*W*E := by
  have hh : z^2 ≤ (4194304*m*W*E)^2 := by
    rw [hz]
    linarith only [mul_le_mul_of_nonneg_right ho hc,
      mul_le_mul_of_nonneg_right hp (mul_nonneg (sq_nonneg m) he.le),
      sq_nonneg (W*m*E)]
  have ht : 0≤4194304*m*W*E := by
    have : 0<m := by linarith
    positivity
  nlinarith only [hh,ht]

theorem large_nE {W E n m a : ℝ} (he : 0<E) (hm : 1≤m) (hw : 0≤W)
    (h : 1≤16384*n*m*E) (ha : a^2 ≤ 4*m)
    (hp : n ≤ (65536:ℝ)^2*W^2*E) :
    a ≤ 16777216*m*W*E := by
  have hm' : 0<m := by linarith
  have hh : a^2 ≤ (16777216*m*W*E)^2 := by
    linarith only [ha,mul_le_mul_of_nonneg_right h hm'.le,
      mul_le_mul_of_nonneg_right hp (mul_nonneg (sq_nonneg m) he.le)]
  have ht : 0≤16777216*m*W*E := by positivity
  nlinarith only [hh,ht]

theorem log_small {m : ℝ} (hm : 1≤m) :
    (1+log m)^2 ≤ 4*m := by
  have h : 0<m := by linarith
  have hz := sq_sqrt h.le
  have hp := sqrt_pos.mpr h
  have hl := log_le_sub_one_of_pos hp
  rw [Real.log_sqrt h.le] at hl
  have hh : 1+log m≤2*√m := by linarith
  have := pow_le_pow_left₀ (show 0≤1+log m by linarith [log_nonneg hm]) hh 2
  linarith


/- The clocked comparator used only in the separate counterexample.
   r is the physical residual in (-1,0] when undoing the floor.
   The increments of its fixed threshold counter are compiled bits. -/
theorem stamp {b u r L : ℝ} (hr : 0≤r) (hr' : r<1) (hb : u=b-r) :
    (b≤-(L+1) → u≤-L) ∧ (L+1≤b → L≤u) := by
  constructor <;> intro <;> linarith

theorem stopped_cost {d L p V : ℝ}
    (he : p * exp (4*L*d)≤V) (hv : V≤1) :
    p ≤ exp (-(4*L*d)) := by
  rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)]
  exact he.trans hv

theorem bucket_error {L d k : ℝ} (hd : k≤8*L*d)
    (hk : 0≤k) (hk' : k=0 ∨ 1≤k) :
    exp (-(4*L*d))+exp (-(2*(64*L^2)*d^2)) ≤ 2*exp (-(k/2)) := by
  have hh := pow_le_pow_left₀ hk hd 2
  have hs : k≤k^2 := by rcases hk' with h|h <;> nlinarith
  rw [two_mul (exp (-(k/2)))]
  exact add_le_add (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr (by nlinarith))

theorem budget_contrast {L R : ℝ} (hl : 0<L)
    (h : R≤16*(1/(8*L))^2*(1/4+4*66)) :
    R < 67/L^2 := by
  refine h.trans_lt ?_
  field_simp
  norm_num

end StreamGauge
end
#print axioms StreamGauge.append
#print axioms StreamGauge.binary_length
#print axioms StreamGauge.binary_count
#print axioms StreamGauge.prefix_shift
#print axioms StreamGauge.walk_nat
#print axioms StreamGauge.walk_int
#print axioms StreamGauge.adjust
#print axioms StreamGauge.different
#print axioms StreamGauge.same
#print axioms StreamGauge.pooled
#print axioms StreamGauge.packing
#print axioms StreamGauge.shifted
#print axioms StreamGauge.positive_clash
#print axioms StreamGauge.mode_floor
#print axioms StreamGauge.kl
#print axioms StreamGauge.shift_radius
#print axioms StreamGauge.coarse_exp
#print axioms StreamGauge.overlap_mass
#print axioms StreamGauge.affinity_floor
#print axioms StreamGauge.bern_exp
#print axioms StreamGauge.old_curve
#print axioms StreamGauge.locked_spacing
#print axioms StreamGauge.actual_sum
#print axioms StreamGauge.prefix_pools
#print axioms StreamGauge.addresses
#print axioms StreamGauge.block_sep
#print axioms StreamGauge.local_offset
#print axioms StreamGauge.small_error
#print axioms StreamGauge.large_error
#print axioms StreamGauge.alias_tail
#print axioms StreamGauge.cap_lower
#print axioms StreamGauge.combine
#print axioms StreamGauge.large_nE
#print axioms StreamGauge.log_small
#print axioms StreamGauge.stamp
#print axioms StreamGauge.stopped_cost
#print axioms StreamGauge.bucket_error
#print axioms StreamGauge.budget_contrast

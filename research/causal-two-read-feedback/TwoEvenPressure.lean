import TwoRigidity
import TwoBarriers
import TwoSeamArithmetic
import TwoOuter

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section EvenEdges

variable {n i r j : ℕ} {A B X Y : Rack} {C σ t l a b u v : ℝ}

def sideGuard (A : Rack) (t H : ℝ) := ∀ a∈A.pts,H≤ |t-a|

theorem guard_monotone {H : ℝ} (h : discountsSide X A l) (ht : l≤t)
    (hf : sideGuard X t H) : sideGuard A t H := by
  intro a ha
  obtain ⟨x,hx,hh⟩ := h _ ht _ ha
  exact (hf x hx).trans (sq_le_sq.mp hh)

theorem even_shift (he : n%2=0) (i : ℕ) : halfShift true n i=halfWidth true n i := by
  simp [halfWidth,halfShift,vertical,horizontal,swing,he]
  ring

theorem even_far (hn : Near n C σ) (he : n%2=0) (hi : i+r=n)
    (h : reaches A B C l) (ho : ordered A B l)
    (hs : slots true A B≤r) (ht : required n i r C σ A.lo B.lo)
    (hu : ordered A B t) (ht' : |t-top true n i|≤3*σ) :
    2*C≤(2*halfWidth true n i+2*σ)^2 ∧
     (sideGuard A t (2*halfWidth true n i-6*σ) ∨
      sideGuard B t (2*halfWidth true n i-6*σ)) := by
  have hf := fee_required hn hi h ho hs ht
  have hm := near_center hn hi h.2.1 hf ht (tab_upper hn.hn h hs hi)
  obtain ⟨ha,hb⟩ := near_pair hn h.2.1 hf
  rw [even_shift he] at hb
  constructor
  · have hh : 0≤radius C A.lo B.lo := Real.sqrt_nonneg _
    have hv : 0≤spread A.lo B.lo := by unfold spread;positivity
    have h₁ : radius C A.lo B.lo≤halfWidth true n i+σ := by linarith only [abs_le.mp ha]
    have h₂ : spread A.lo B.lo≤halfWidth true n i+σ := by linarith only [abs_le.mp hb]
    linarith only [(radius_feasible h.2.1).1,pow_le_pow_left₀ hh h₁ 2,pow_le_pow_left₀ hv h₂ 2]
  unfold top at ht'
  unfold center at hm
  unfold spread at hb
  rcases le_total A.lo B.lo with h'|h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')] at hb
    left
    intro a ha
    apply le_trans _ (sq_le_sq.mp (low_best ha hu.1))
    linarith only [abs_le.mp ht',abs_le.mp hb,abs_le.mp hm,le_abs_self (t-A.lo)]
  rw [abs_of_nonneg (sub_nonneg.mpr h')] at hb
  right
  intro a ha
  apply le_trans _ (sq_le_sq.mp (low_best ha hu.2))
  linarith only [abs_le.mp ht',abs_le.mp hb,abs_le.mp hm,le_abs_self (t-B.lo)]

end EvenEdges

section EvenChain

variable {n i r j : ℕ} {A B X Y : Rack} {C σ t l a b u v : ℝ}

def farContact (A B : Rack) (n j : ℕ) (C σ t : ℝ) :=
  |t-top true n j|≤3*σ ∧ 2*C≤(2*halfWidth true n j+2*σ)^2 ∧
    (sideGuard A t (2*halfWidth true n j-6*σ) ∨ sideGuard B t (2*halfWidth true n j-6*σ))

theorem even_chain (hn : Near n C σ) (he : n%2=0)
    (hi : i+r=n) (h : reaches A B C l) (ho : ordered A B l)
    (hs : slots true A B≤r) (ht : required n i r C σ A.lo B.lo)
    (hl : i≤j) (hj : j+1<n) :
    ∃ t∈Set.Icc l 1,farContact A B n j C σ t := by
  induction r generalizing A B i l with
  | zero => omega
  | succ r ih =>
    have hr : 0<r := by omega
    obtain ⟨X,Y,t,hx,hf,hp,hk,hw,hu,ho',ha,hb,_,_⟩ := sweep_sides h ho hs hr
    have hd := next_required hn.hn hi ht hf hx.2.1 hp
    rcases hl.eq_or_lt with h'|h'
    · subst j
      have hh := (tight_ends hn hi h ho hs ht).1
      have hm := (tight_ends hn (show i+1+r=n by omega) hx ho' hk hd).2
      rw [←tile_meet] at hm
      have ht' : |t-top true n i|≤3*σ := by
        apply abs_le.mpr
        constructor <;> linarith only [abs_le.mp hh,abs_le.mp hm,
          abs_le.mp (radius_feasible hf).2,abs_le.mp (radius_feasible hx.2.1).2]
      exact ⟨t,⟨hw,hx.1⟩,ht',even_far hn he hi h ho hs ht hu ht'⟩
    obtain ⟨u,hh,h₁,h₂,h₃⟩ := ih (by omega) hx ho' hk hd h'
    exact ⟨u,⟨hw.trans hh.1,hh.2⟩,h₁,h₂,
      h₃.imp (guard_monotone ha hh.1) (guard_monotone hb hh.1)⟩

theorem even_swept (hn : Near n C σ) (he : n%2=0)
    (h : sweeps A B C) (hs : slots true A B≤n) (hj : j+1<n) :
    ∃ t,bounded t ∧ farContact A B n j C σ t := by
  have hc := start_sweep h
  exact even_chain hn he (Nat.zero_add n) hc
    ⟨(break_range A).1,(break_range B).1⟩ hs (near_start hn hc.2.1) (Nat.zero_le j) hj

end EvenChain

section FarWalls

variable {n i r j : ℕ} {A B X Y : Rack} {C σ t l a b u v : ℝ}

theorem far_barrier (hs : 0≤σ) (hj : j<n)
    (ht : |t-top true n j|≤3*σ) (he : 2*C≤(2*halfWidth true n j+2*σ)^2)
    (ha : 2*halfWidth true n j-6*σ≤ |t-a|)
    (hu : lens a b (ripple u)≤C) (hv : lens a b (ripple v)≤C)
    (hl : u<seam n j-6*σ) (hr : seam n j+6*σ<v) : False := by
  have hp := width_pos true hj
  have hh (x : ℝ) (h : lens a b x≤C) : |x-a|≤2*halfWidth true n j+2*σ := by
    unfold lens at h
    exact le_of_sq_le_sq (by rw [sq_abs];linarith only [he,h,sq_nonneg (x-b)]) (by positivity)
  have hw := abs_le.mp (hh _ hu)
  have hx := abs_le.mp (hh _ hv)
  unfold seam at hl hr
  unfold ripple at hw hx
  rcases le_total t a with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at ha
    linarith only [hw,ha,abs_le.mp ht,hl,hs]
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at ha
  linarith only [hx,ha,abs_le.mp ht,hr,hs]

theorem all_seams {M K : Type} [Fintype M] {I : Panel M} {D : Chart M K} {s e : Bool}
    (hn : Near n C σ) (h : spans I s) (hp : priced I D C) (he : enabled s e)
    (hk : ticketsUsed I D e≤n+1) (hj : j+1<n) :
    blocked I e (seam n j) (6*σ) := by
  intro m u v hu hv hl hr
  rcases (show n%2=1 ∨ n%2=0 by omega) with hz|hz
  · exact forced_seam hn (Or.inl hz) h hp he hk hj m u v hu hv
      (by linarith only [hl,hn.nonneg]) (by linarith only [hr,hn.nonneg])
  have hs := Nat.le_of_succ_le_succ ((total_slots D h he).trans hk)
  obtain ⟨t,_,ht,hc,ha|ha⟩ := even_swept hn hz (swept h hp he) hs hj
  · exact far_barrier hn.nonneg (by omega) ht hc (ha _ (in_rack D h he false hu.1))
      (interval_fee hp hu) (interval_fee hp hv) hl hr
  exact far_barrier hn.nonneg (by omega) ht hc (ha _ (in_rack D h he true hu.1))
    ((lens_symm _ _ _).trans_le (interval_fee hp hu))
    ((lens_symm _ _ _).trans_le (interval_fee hp hv)) hl hr

end FarWalls

section DialPrice

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}
variable {C σ : ℝ}

def dialPrice (f : ℝ → ℝ) (C : ℝ) := 9*(spanSize f/2)^2*C

theorem dial_min (f : ℝ → ℝ) (hn : 0<n) :
    dialPrice f (floorCost true n)=9*(spanSize f/railCap n)^2 := by
  unfold dialPrice
  linarith only [thin_value f hn]

theorem paid_dial (hw : linearAxis W f)
    (h : lineEnds f v t hg B R) (he : 9*R^2=dialPrice f C) :
    priced (dialPanel (unitLine f) hg) (dialColumns (span_size hw) v t B) C := by
  have hh (i : Cell G) (x : ℝ)
      (hp : axisCharge f v t B i (f x)≤2*(9*R^2)) :
      (dialColumns (span_size hw) v t B).fee i (unitLine f x)≤C := by
    apply le_of_mul_le_mul_left _ (pow_pos (span_size hw) 2)
    rw [dial_columns_fee]
    unfold dialPrice at he
    linarith only [he,hp,price_simple (f:=f) v t B i (f x)]
  intro i e hi
  change e=true at hi
  subst e
  have hu := unitLine_dial hw
  have hv := listed_unit hg (listed_left i)
  exact ⟨dial_unit hu hv,dial_unit hu (boundary_in hg i),
    hu.1.monotoneOn hv (boundary_in hg i) (boundary_mem hg i).2.le,
    fun r => Prod.ext rfl (((h i).1 r).1),hh i _ (h i).2.1,hh i _ (h i).2.2⟩

theorem dial_needed [Fintype M] [Fintype K] [Fintype L] (hw : linearAxis W f)
    (hb : Function.Surjective b) (hk : 2≤Fintype.card K) (hc : C≤1)
    (h : fogFits online (W ∘ axisAt b) M K L (dialPrice f C)) :
    ∃ (G : Finset ℝ) (hg : CutsIn G),routeDomain online G (Fintype.card M) ∧
      ∃ A : Chart (Cell G) K,priced (dialPanel (unitLine f) hg) A C := by
  have hl : 4≤Fintype.card L := by
    by_contra! hu
    have ht := tiny_above hw hb (by omega) h
    exact ht.not_ge (mul_le_of_le_one_right (by positivity) hc)
  obtain ⟨v,t,hv⟩ := hw.2.2
  have he : dialPrice f C=9*√(dialPrice f C/9)^2 := by
    have hf := floor_sample (sampled_necessary h 0)
    rw [sq_sqrt (by positivity)];ring
  rw [he] at h
  obtain ⟨G,hg,hd,B,hB⟩ := price_rails hw hv hb hk hl h
  exact ⟨G,hg,hd,_,paid_dial hw hB he.symm⟩

theorem guard_hits (hf : dial f) (hg : CutsIn G) (hy : y∈Set.Ioo (0:ℝ) 1)
    (h : blocked (dialPanel f hg) true y δ) :
    ∃ x,Listed G x ∧ |f x-y|≤δ := by
  obtain ⟨i,hi,hl,hu⟩ := panel_span hf hg true (Or.inr rfl) y ⟨hy.1.le,hy.2.le⟩
  change f i.val≤y at hl
  change y≤f (boundary hg i) at hu
  rcases le_or_gt (y-f i.val) δ with hv|hv
  · exact ⟨_,listed_left i,by rwa [abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]⟩
  refine ⟨_,listed_right hg i,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  by_contra! ha
  exact h i (f i.val) (f (boundary hg i)) ⟨hi,le_rfl,hl.trans hu⟩ ⟨hi,hl.trans hu,le_rfl⟩
    (by linarith only [hv]) (by linarith only [ha])

end DialPrice

section DialBarrier

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}
variable {C σ : ℝ}

def nearFloor (n : ℕ) (σ : ℝ) := floorCost true n+σ^2/(n*denom true n)

theorem near_payment (hn : 0<n) (σ : ℝ) :
    (n:ℝ)*(quoteSlot true n (nearFloor n σ)-4)=σ^2 := by
  have hp := denom_pos true hn
  unfold quoteSlot nearFloor floorCost
  field_simp
  ring

theorem near_mild (hn : 2≤n) (hs : σ∈Set.Icc (0:ℝ) 1) : nearFloor n σ≤1 := by
  have hh : 2≤(n:ℝ) := by exact_mod_cast hn
  have he : 4≤denom true n := by
    simp only [denom,ite_true]
    nlinarith only [hh,Nat.cast_nonneg (α:=ℝ) (n%2)]
  have hv : 0<denom true n := by linarith only [he]
  have hu : 0<(n:ℝ) := by linarith only [hh]
  have h₁ : 2/denom true n≤1/2 := (div_le_iff₀ hv).mpr (by linarith only [he])
  have h₂ : σ^2/(n*denom true n)≤1/2 :=
    (div_le_iff₀ (mul_pos hu hv)).mpr (by nlinarith only [hs.1,hs.2,mul_le_mul hh he (by norm_num : (0:ℝ)≤4) hu.le])
  unfold nearFloor floorCost
  linarith only [h₁,h₂]

theorem canon_near (hn : 2≤n) (hs : σ∈Set.Icc (0:ℝ) 1) : Near n (nearFloor n σ) σ := by
  have ht := near_payment (by omega : 0<n) σ
  refine ⟨by omega,hs.1,hs.2,(near_mild hn hs).trans (by norm_num),?_,ht.le⟩
  have hu : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (ht.symm ▸ sq_nonneg σ) hu)

variable [Fintype M] [Fintype K] [Fintype L]

theorem dial_barrier (hw : linearAxis W f) (hb : Function.Surjective b)
    (hn : 2≤n) (hk : Fintype.card K=n+1)
    (hs : σ∈Set.Icc (0:ℝ) 1)
    (h : fogFits online (W ∘ axisAt b) M K L (dialPrice f (nearFloor n σ))) :
    ∃ G,CutsIn G ∧ routeDomain online G (Fintype.card M) ∧
      marksHit (unitLine f) n G (6*σ) := by
  obtain ⟨G,hg,hd,A,hp⟩ := dial_needed hw hb (by omega) (near_mild hn hs) h
  have hf := unitLine_dial hw
  refine ⟨G,hg,hd,fun y hy => guard_hits hf hg (marks_inside _ _ hy) ?_⟩
  obtain ⟨j,hj,rfl⟩ := marked.mp hy
  exact all_seams (canon_near hn hs) (panel_span hf hg) hp (Or.inr rfl)
    ((entries_over hp true).trans_eq hk) hj

theorem rate_least (t : Facing J) (hb : Function.Surjective b)
    (hn : 2≤n) (hk : Fintype.card K=n+1)
    (hs : σ∈Set.Icc (0:ℝ) 1)
    (h : fogFits true (rateFog t ∘ axisAt b) M K L (dialPrice signalRate (nearFloor n σ))) :
    1≤159000*(n^2+1:ℝ)*(2:ℝ)^(2*Fintype.card M)*σ := by
  obtain ⟨G,hg,hd,ht⟩ := dial_barrier (rate_linear t) hb hn hk hs h
  linarith only [missed_price hn hg hd ht]

end DialBarrier

section CloudMarks

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}
variable {C σ : ℝ}

theorem cloud_hits (hf : dial f) (hc : slopeCap f C) (n k : ℕ) :
    marksHit f n (gateCloud (premarks f n) k) (C*pix k) := by
  intro y hy
  have hv := marks_inside n _ hy
  have hp : pullMark f y∈premarks f n := Finset.mem_image.mpr ⟨_,hy,rfl⟩
  obtain ⟨x,hx,ha,hb⟩ := cloud_approx (premark_in hf n) k _ hp
  have hl := listed_left (show Cell (gateCloud (premarks f n) k) from ⟨x,hx⟩)
  refine ⟨x,hl,?_⟩
  obtain ⟨ht,he⟩ := pullMark_in hf ⟨hv.1.le,hv.2.le⟩
  have hh := hc.2 ⟨x,listed_unit (cloud_inside _ _) hl⟩ ⟨_,ht⟩
  change |f x-f (pullMark f y)|≤C*|x-pullMark f y| at hh
  rw [he,abs_sub_comm x,abs_of_nonneg ha] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hb hc.1.le)

theorem capped_dial : slopeCap (unitLine signalRate) 4 := by
  refine ⟨by norm_num,fun x y => ?_⟩
  rw [unitLine,unitLine,normValue,normValue,span_rate,←sub_div,sub_sub_sub_cancel_right,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<265/819)]
  change |reliability x-reliability y| / _ ≤ _
  obtain ⟨hl,hu⟩ := rate_scales x y
  rw [rate_difference,abs_mul,abs_of_nonneg (by linarith only [hl] :
    0≤8*(1+rateParam x*rateParam y)/(30*(rateDen x*rateDen y))),div_le_iff₀ (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (x.val-y.val)),abs_nonneg (x.val-y.val)]

theorem near_sell (f : ℝ → ℝ) (hn : 0<n) (hd : δ∈Set.Icc (0:ℝ) 1)
    (ht : 8*δ≤σ^2/(n*denom true n)) :
    9*(spanSize f/railCap n+spanSize f*δ)^2≤dialPrice f (nearFloor n σ) := by
  have hp := rail_pos hn
  have hh : 2/railCap n≤1 := by
    apply (div_le_one hp).mpr
    exact (rail_one.symm).trans_le (rail_mono hn)
  have he : dialPrice f (nearFloor n σ)=9*(spanSize f/railCap n)^2+
      9*(spanSize f/2)^2*(σ^2/(n*denom true n)) := by
    rw [←dial_min f hn,nearFloor,dialPrice,dialPrice,mul_add]
  rw [he]
  have hu : 4*(2/railCap n)*δ+4*δ^2≤σ^2/(n*denom true n) := by
    nlinarith only [ht,mul_le_mul_of_nonneg_right hh hd.1,hd.1,hd.2]
  have ht' := mul_le_mul_of_nonneg_left hu (sq_nonneg (spanSize f))
  simp only [div_eq_mul_inv] at ht' ⊢
  linarith only [ht']

end CloudMarks

section RateLimits

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}
variable {C σ : ℝ}

def markTax (n : ℕ) := Nat.log2 (159000*(n^2+1)*(n+1))+1

theorem mark_margin (n : ℕ) :
    159000*(n^2+1:ℝ)<(2:ℝ)^markTax n ∧
    32*n*denom true n<(2:ℝ)^markTax n := by
  have hh : 159000*(n^2+1:ℝ)*(n+1)<(2:ℝ)^markTax n := by
    unfold markTax
    exact_mod_cast (Nat.lt_log2_self (n:=159000*(n^2+1)*(n+1)))
  have ha : 0≤(n:ℝ) := by positivity
  have hd : denom true n≤n^2+1 := by
    simp only [denom,ite_true]
    exact add_le_add_right (by exact_mod_cast (by omega : n%2≤1)) _
  constructor <;> linarith only [hh,mul_le_mul_of_nonneg_left hd ha,ha,sq_nonneg (n:ℝ),
    pow_nonneg ha 3]

theorem mark_pixel (hn : 0<n) (k : ℕ) :
    8*(4*pix (2*k+markTax n))≤pix k^2/(n*denom true n) ∧
    4*pix (2*k+markTax n)∈Set.Icc (0:ℝ) 1 := by
  have hp := denom_pos true hn
  have he : 8*(4*pix (2*k+markTax n))≤pix k^2/(n*denom true n) := by
    unfold pix
    rw [pow_add,show (2:ℝ)^(2*k)=((2:ℝ)^k)^2 by rw [mul_comm,pow_mul],div_pow]
    field_simp
    linarith only [(mark_margin n).2]
  have hu : (1:ℝ)≤n := by exact_mod_cast hn
  have hh := mul_le_mul hu (denominator_large hn) zero_le_one (Nat.cast_nonneg (α:=ℝ) _)
  have hv : pix k^2/(n*denom true n)≤1 := (div_le_one (by positivity)).mpr
    ((pow_le_one₀ (pix_pos _).le (pix_zero k)).trans (by linarith only [hh]))
  exact ⟨he,mul_nonneg (by norm_num) (pix_pos _).le,by linarith only [he,hv]⟩

variable [Fintype M] [Fintype K] [Fintype L]

theorem rate_stream_cost (t : Facing J) (hb : Function.Surjective b) (hn : 2≤n)
    (hk : Fintype.card K=n+1) (k : ℕ)
    (h : fogFits true (rateFog t ∘ axisAt b) M K L
      (dialPrice signalRate (nearFloor n (pix k)))) :
    k<2*Fintype.card M+markTax n := by
  have hh := rate_least t hb hn hk ⟨(pix_pos k).le,pix_zero k⟩ h
  rw [pix,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul] at hh
  apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
  rw [pow_add,mul_comm]
  exact hh.trans_lt (mul_lt_mul_of_pos_right (mark_margin n).1 (by positivity))

theorem rate_stream_suff (t : Facing J) (b : I → Bool) (hn : 2≤n)
    (hk : n+1≤Fintype.card K) (hl : 2*(n+1)≤Fintype.card L)
    (hm : (n-1)*(2*k+markTax n)+1≤Fintype.card M) :
    fogFits true (rateFog t ∘ axisAt b) M K L (dialPrice signalRate (nearFloor n (pix k))) := by
  have ht := rate_linear t
  let F := premarks (unitLine signalRate) n
  let h := 2*k+markTax n
  have hv : routeDomain true (gateCloud F h) (Fintype.card M) := by
    refine ⟨(Nat.add_le_add_right (cloud_bound _ _) _).trans ?_,fun _ => cloud_forward _ _⟩
    rw [premark_size (unitLine_dial ht)]
    exact hm
  have hh := cloud_hits (unitLine_dial ht) capped_dial n h
  obtain ⟨he,hd⟩ := mark_pixel (by omega : 0<n) k
  exact raise_risk (deploy_marks ht b (cloud_inside F h) hh hd.1 (by omega) hv hk hl)
    (near_sell _ (by omega) hd he)

end RateLimits

end Feedback

#print axioms Feedback.guard_monotone
#print axioms Feedback.even_shift
#print axioms Feedback.even_far
#print axioms Feedback.even_chain
#print axioms Feedback.even_swept
#print axioms Feedback.far_barrier
#print axioms Feedback.all_seams
#print axioms Feedback.dial_min
#print axioms Feedback.paid_dial
#print axioms Feedback.dial_needed
#print axioms Feedback.guard_hits
#print axioms Feedback.near_payment
#print axioms Feedback.near_mild
#print axioms Feedback.canon_near
#print axioms Feedback.dial_barrier
#print axioms Feedback.rate_least
#print axioms Feedback.cloud_hits
#print axioms Feedback.capped_dial
#print axioms Feedback.near_sell
#print axioms Feedback.mark_margin
#print axioms Feedback.mark_pixel
#print axioms Feedback.rate_stream_cost
#print axioms Feedback.rate_stream_suff

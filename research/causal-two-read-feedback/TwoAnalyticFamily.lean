import TwoTraceEntropy

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section ReferenceCuts

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}

theorem cuts_min_step (hn : 2≤n) (i : ℕ) :
    stepSize n≤bottom true n (i+1)-bottom true n i := by
  rw [←tile_meet,top,bottom,show ∀ a b : ℝ,a+b-(a-b)=2*b by intros;ring]
  rw [halfWidth,stepSize,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (denom_pos true (by omega)).le
  have hu : (2:ℝ)≤n := by exact_mod_cast hn
  have hh : ((n%2:ℕ):ℝ)≤1 := by exact_mod_cast (by omega : n%2≤1)
  simp only [vertical,horizontal,swing,ite_true]
  split <;> linarith only [hu,hh,Nat.cast_nonneg (α:=ℝ) (n%2)]

theorem cuts_apart (hn : 2≤n) (hi : i<j) (hj : j≤n) :
    stepSize n≤bottom true n j-bottom true n i := by
  rcases (show i+1≤j from hi).eq_or_lt with rfl|hl
  · exact cuts_min_step hn i
  linarith only [cuts_min_step hn i,bottom_strict true hl hj]

theorem reference_zero (n : ℕ) : seamLeft n 0=0 := by rw [seamLeft,start_bottom];ring

theorem reference_one (hn : 0<n) : seamLeft n n=1 := by rw [seamLeft,end_bottom hn];ring

theorem reference_unit (hn : 0<n) (hi : i≤n) : unitPt (seamLeft n i) := by
  rcases hi.eq_or_lt with rfl|hl
  · rw [reference_one hn];exact atOne
  exact ⟨(seam_space hl).1,(seam_space hl).2.le.trans (seam_reached hl).2⟩

theorem reference_gap (hn : 2≤n) (hi : i<j) (hj : j≤n) :
    1≤denom true n*(seamLeft n j-seamLeft n i) := by
  have ht : (2:ℝ)≤n := by exact_mod_cast hn
  have he := (div_le_iff₀ (denom_pos true (show 0<n by omega))).mp (cuts_apart hn hi hj)
  unfold seamLeft
  linarith only [he,ht]

theorem reference_spacing (hn : 2≤n) (hi : i≤n) (hj : j≤n) (hne : i≠j) :
    1≤ |denom true n*(seamLeft n i-seamLeft n j)| := by
  rcases lt_or_gt_of_ne hne with he|he
  · exact le_trans (b:= -(denom true n*(seamLeft n i-seamLeft n j)))
      (by linarith only [reference_gap hn he hj]) (neg_le_abs _)
  exact (reference_gap hn he hi).trans (le_abs_self _)

end ReferenceCuts

section BasisGrowth

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}

def coreProd (n : ℕ) (S : Finset ℕ) (x : ℝ) :=
  ∏ i∈S,denom true n*(x-seamLeft n i)

theorem core_insert {S : Finset ℕ} (hi : i∉S) (n : ℕ) (x : ℝ) :
    coreProd n (insert i S) x=denom true n*(x-seamLeft n i)*coreProd n S x := by
  unfold coreProd
  rw [Finset.prod_insert hi]

theorem core_diag (hn : 2≤n) (hi : i≤n) {S : Finset ℕ}
    (h : ∀ j∈S,j≤n ∧ i≠j) : 1≤ |coreProd n S (seamLeft n i)| := by
  induction S using Finset.induction_on with
  | empty => simp [coreProd]
  | @insert j S hj ih =>
    rw [core_insert hj,abs_mul]
    have hh := h j (Finset.mem_insert_self _ _)
    exact one_le_mul_of_one_le_of_one_le (reference_spacing hn hi hh.1 hh.2)
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem prod_distance {u v p q d w : ℝ}
    (hd : 0≤d) (hw : 0≤w) (hu : |u|≤d) (hp : |p|≤w)
    (he : |u-v|≤d*|x-y|) (hf : |p-q|≤w*|x-y|) (hv : |v|≤d) :
    |u*p|≤w*(2*d) ∧ |u*p-v*q|≤w*(2*d)*|x-y| := by
  constructor
  · rw [abs_mul]
    linarith only [mul_le_mul hu hp (abs_nonneg _) hd,mul_nonneg hd hw]
  rw [show u*p-v*q=(u-v)*p+v*(p-q) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul he hp (abs_nonneg _) (by positivity),
    mul_le_mul hv hf (abs_nonneg _) hd]

theorem core_growth (hn : 0<n) {S : Finset ℕ}
    (h : ∀ j∈S,j≤n) (hx : unitPt x) (hy : unitPt y) :
    |coreProd n S x|≤(2*denom true n)^S.card ∧
    |coreProd n S x-coreProd n S y|≤(2*denom true n)^S.card*|x-y| := by
  induction S using Finset.induction_on with
  | empty => simp [coreProd,abs_nonneg]
  | @insert j S hj ih =>
    rw [core_insert hj,core_insert hj,Finset.card_insert_of_notMem hj,pow_succ]
    have hs := reference_unit hn (h j (Finset.mem_insert_self _ _))
    have hp := denom_pos true hn
    have hh := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    have hl (t : ℝ) (ht : unitPt t) :
        |denom true n*(t-seamLeft n j)|≤denom true n := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_of_le_one_right hp.le (abs_le.mpr
        ⟨by linarith only [hs.2,ht.1],by linarith only [hs.1,ht.2]⟩)
    refine prod_distance hp.le (by positivity) (hl x hx) hh.1 ?_ hh.2 (hl y hy)
    rw [←mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hp]

end BasisGrowth

section BasisRows

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ}

def seamBasis (n : ℕ) (i : Fin (n-1)) (x : ℝ) :=
  coreProd n ((Finset.range (n+1)).erase (i.val+1)) x

def seamPower (n : ℕ) := (2*denom true n)^n
def seamScale (n : ℕ) := ((n-1:ℕ):ℝ)*seamPower n

theorem scale_large (hn : 2≤n) : 1≤seamScale n := by
  have hp := denominator_large (show 0<n by omega)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1≤n-1 by omega))
    (one_le_pow₀ (by linarith only [hp]))

theorem basis_nonzero (hn : 2≤n) (i : Fin (n-1)) :
    1≤ |seamBasis n i (seamLeft n (i.val+1))| := by
  refine core_diag hn (by omega) (fun j hj => ?_)
  obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hj
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hh),hne.symm⟩

theorem basis_zero (i : Fin (n-1)) (hj : j≤n) (h : j≠i.val+1) :
    seamBasis n i (seamLeft n j)=0 := by
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr
    ⟨h,Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩) (by simp)

theorem basis_growth (hn : 0<n) (i : Fin (n-1)) (hx : unitPt x) (hy : unitPt y) :
    |seamBasis n i x|≤seamPower n ∧ |seamBasis n i x-seamBasis n i y|≤seamPower n*|x-y| := by
  have hh := core_growth hn (S:=(Finset.range (n+1)).erase (i.val+1))
    (fun _ h => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp h).2)) hx hy
  have he : i.val+1∈Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  rw [Finset.card_erase_of_mem he,Finset.card_range,Nat.add_sub_cancel] at hh
  exact hh

def seamPolynomial (n : ℕ) (u : Fin (n-1) → ℝ) (x : ℝ) :=
  ∑ i,u i*seamBasis n i x

theorem poly_boundary (hn : 0<n) (u : Fin (n-1) → ℝ) :
    seamPolynomial n u 0=0 ∧ seamPolynomial n u 1=0 := by
  have hh (j : ℕ) (hj : j=0 ∨ j=n) : seamPolynomial n u (seamLeft n j)=0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [basis_zero i (by omega) (by omega),mul_zero]
  exact ⟨by simpa only [reference_zero n] using hh _ (Or.inl rfl),
    by rw [←reference_one hn];exact hh _ (Or.inr rfl)⟩

theorem poly_detect (hn : 2≤n) (i : Fin (n-1)) :
    |u i|≤ |seamPolynomial n u (seamLeft n (i.val+1))| := by
  rw [seamPolynomial,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),abs_mul]
  · exact le_mul_of_one_le_right (abs_nonneg _) (basis_nonzero hn i)
  intro j _ h
  rw [basis_zero j (by omega) (by intro e;exact h (Fin.ext (by omega))),mul_zero]

end BasisRows

section PolySensitivity

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ}

theorem poly_span (hn : 2≤n) (ht : 0≤t) (hu : ∀ i,|u i|≤t) (hx : unitPt x) :
    |seamPolynomial n u x|≤seamScale n*t := by
  have hh (i : Fin (n-1)) (_ : i∈Finset.univ) :
      |u i*seamBasis n i x|≤t*seamPower n := by
    rw [abs_mul]
    exact mul_le_mul (hu i) (basis_growth (by omega) i hx hx).1 (abs_nonneg _) ht
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ hh).trans
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,seamScale]
  exact le_of_eq (by ring)

theorem poly_slope (hn : 2≤n) (ht : 0≤t) (hu : ∀ i,|u i|≤t) (hx : unitPt x) (hy : unitPt y) :
    |seamPolynomial n u x-seamPolynomial n u y|≤seamScale n*t*|x-y| := by
  have hh (i : Fin (n-1)) (_ : i∈Finset.univ) :
      |u i*seamBasis n i x-u i*seamBasis n i y|≤t*(seamPower n*|x-y|) := by
    rw [←mul_sub,abs_mul]
    exact mul_le_mul (hu i) (basis_growth (by omega) i hx hy).2 (abs_nonneg _) ht
  rw [seamPolynomial,seamPolynomial,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ hh).trans
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,seamScale]
  exact le_of_eq (by ring)

theorem poly_sub (n : ℕ) (u v : Fin (n-1) → ℝ) (x : ℝ) :
    seamPolynomial n u x-seamPolynomial n v x=seamPolynomial n (u-v) x := by
  simp only [seamPolynomial,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

def seamMu (n : ℕ) := 1/(32*seamScale n^2)
def seamNu (n : ℕ) := min (seamMu n/64) (stepSize n/100)

theorem mu_scale (hn : 2≤n) :
    0<seamMu n ∧ seamMu n*seamScale n^2=1/32 ∧ seamMu n*seamScale n≤1/32 ∧
      seamMu n≤1/32 := by
  have he := scale_large hn
  have hp : 0<seamScale n := by linarith only [he]
  have hl : 0<seamMu n := by unfold seamMu;positivity
  have hh : seamMu n*seamScale n^2=1/32 := by unfold seamMu;field_simp
  have hs := mul_le_mul_of_nonneg_left he hl.le
  exact ⟨hl,hh,by linarith only [hh,mul_le_mul_of_nonneg_right hs hp.le],
    by linarith only [hh,mul_le_mul_of_nonneg_right hs hp.le,hs]⟩

theorem nu_scale (hn : 2≤n) :
    0<seamNu n ∧ seamNu n≤seamMu n/64 ∧ seamNu n≤stepSize n/100 ∧ seamNu n≤1 := by
  have hh := mu_scale hn
  have ht := step_pos (show 0<n by omega)
  unfold seamNu
  exact ⟨lt_min (by linarith only [hh.1]) (by positivity),min_le_left _ _,min_le_right _ _,
    (min_le_left _ _).trans (by linarith only [hh.2.2.2])⟩

end PolySensitivity

section AnalyticWarp

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ}

def inSettings (u : Fin (n-1) → ℝ) := ∀ i,unitPt (u i)
def perturbed (n : ℕ) (u : Fin (n-1) → ℝ) (x : ℝ) := x+seamMu n*seamPolynomial n u x

theorem settings_abs (h : inSettings u) (i : Fin (n-1)) : |u i|≤1 :=
  (abs_of_nonneg (h i).1).trans_le (h i).2

theorem perturbed_analytic (n : ℕ) (u : Fin (n-1) → ℝ) (x : ℝ) :
    AnalyticAt ℝ (perturbed n u) x := by
  unfold perturbed seamPolynomial seamBasis coreProd
  fun_prop

theorem pure_color (n : ℕ) (u : Fin (n-1) → ℝ) (z : Bool) (x : ℝ) :
    AnalyticAt ℝ (fun t => (1+sg z*light (perturbed n u) t)/2) x := by
  unfold light
  have ha := perturbed_analytic n u x
  fun_prop

theorem perturbed_shift (hn : 2≤n) (h : inSettings u) (hx : unitPt x) :
    |perturbed n u x-x|≤seamMu n*seamScale n := by
  have hm := (mu_scale hn).1
  rw [perturbed,add_sub_cancel_left,abs_mul,abs_of_pos hm]
  exact mul_le_mul_of_nonneg_left ((poly_span hn zero_le_one (settings_abs h) hx).trans_eq
    (mul_one _)) hm.le

theorem warped_error (hn : 2≤n) (h : inSettings u) (hx : unitPt x) (hy : unitPt y) :
    |perturbed n u x-perturbed n u y-(x-y)|≤1/32*|x-y| := by
  have hm := mu_scale hn
  rw [show perturbed n u x-perturbed n u y-(x-y)=seamMu n*
    (seamPolynomial n u x-seamPolynomial n u y) by unfold perturbed;ring,
    abs_mul,abs_of_pos hm.1]
  have he := poly_slope hn zero_le_one (settings_abs h) hx hy
  rw [mul_one] at he
  exact (mul_le_mul_of_nonneg_left he hm.1.le).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hm.2.2.1 (abs_nonneg _)))

theorem perturbed_dial (hn : 2≤n) (h : inSettings u) : dial (perturbed n u) := by
  obtain ⟨h₀,h₁⟩ := poly_boundary (show 0<n by omega) u
  refine ⟨fun x hx y hy he => ?_,fun x _ => (perturbed_analytic n u x).continuousAt.continuousWithinAt,
    by simp [perturbed,h₀],by simp [perturbed,h₁]⟩
  have ht := warped_error hn h hx hy
  rw [abs_of_nonpos (sub_nonpos.mpr he.le)] at ht
  linarith only [abs_le.mp ht,he]

theorem perturbed_slope (hn : 2≤n) (h : inSettings u) : slopeCap (perturbed n u) 4 := by
  refine ⟨by norm_num,fun x y => ?_⟩
  have ht := warped_error hn h x.property y.property
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp ht,le_abs_self (x.val-y.val),neg_le_abs (x.val-y.val)]

end AnalyticWarp

section TraceStability

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ}

theorem seam_detect (hn : 2≤n) (i : Fin (n-1)) (hx : unitPt x)
    (hs : seamScale n*|x-seamLeft n (i.val+1)|≤1/2)
    (h : ∀ j,|u j|≤ |u i|) : |u i|≤2*|seamPolynomial n u x| := by
  have he := poly_slope hn (abs_nonneg _) h hx
    (reference_unit (show 0<n by omega) (show i.val+1≤n by omega))
  have hh := abs_sub_abs_le_abs_sub (seamPolynomial n u (seamLeft n (i.val+1)))
    (seamPolynomial n u x)
  rw [abs_sub_comm] at hh
  linarith only [hh,poly_detect (u:=u) hn i,he,mul_le_mul_of_nonneg_left hs (abs_nonneg (u i))]

theorem box_radius (hn : 2≤n) (h : inSettings u) (i : Fin (n-1)) (hx : unitPt x)
    (hd : δ≤seamMu n) (he : |ripple (perturbed n u x)-bottom true n (i.val+1)|≤2*δ) :
    seamScale n*|x-seamLeft n (i.val+1)|≤1/2 := by
  have hm := mu_scale hn
  have hl : 0≤seamScale n := by linarith only [scale_large hn]
  have hh : |x-seamLeft n (i.val+1)|≤seamMu n*seamScale n+seamMu n := by
    have hv := abs_le.mp (perturbed_shift hn h hx)
    have ht := abs_le.mp he
    unfold ripple at ht
    unfold seamLeft
    apply abs_le.mpr
    constructor <;> linarith only [hv,ht,hd]
  linarith only [mul_le_mul_of_nonneg_left hh hl,hm.2.1,hm.2.2.1]

theorem trace_settings (hn : 2≤n) (hu : inSettings u)
    {c : TraceCode n k} (hd : δ≤seamMu n)
    (ha : alignedTrace n k δ (perturbed n u) c)
    (hb : alignedTrace n k δ (perturbed n v) c) (i : Fin (n-1)) :
    seamMu n*|u i-v i|≤2*(δ^2+δ*pix k) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => |(u-v) j|)
    ⟨i,Finset.mem_univ _⟩
  have hh := seam_detect hn j (ha j).1 (box_radius hn hu j (ha j).1 hd (ha j).2.1)
    (fun l => hj l (Finset.mem_univ _))
  have ht := trace_close ha hb j
  have hp := (mu_scale hn).1
  have he : perturbed n u (c.1 j)-perturbed n v (c.1 j)=
      seamMu n*seamPolynomial n (u-v) (c.1 j) := by
    rw [←poly_sub,perturbed,perturbed];ring
  rw [he,abs_mul,abs_of_pos hp] at ht
  have hl : |u i-v i|≤2*|seamPolynomial n (u-v) (c.1 j)| :=
    (hj i (Finset.mem_univ _)).trans hh
  linarith only [mul_le_mul_of_nonneg_left hl hp.le,ht]

end TraceStability

section TraceBoxes

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {J H I M K U : Type} [Fintype J] [Fintype H] [Fintype M] [Fintype K] [Fintype U]
variable {W : Action → Fog J H} {s : I → Bool} {g : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ} {a₀ : Facing J}

def traceWidth (n k : ℕ) := seamNu n*pix k

theorem width_scale (hn : 2≤n) (k : ℕ) :
    traceWidth n k∈Set.Ioc (0:ℝ) 1 ∧ traceWidth n k≤seamMu n ∧
    traceWidth n k≤stepSize n/25 := by
  obtain ⟨hp,hh,he,hu⟩ := nu_scale hn
  have ht : traceWidth n k≤seamNu n := mul_le_of_le_one_right hp.le (pix_zero k)
  exact ⟨⟨mul_pos hp (pix_pos _),ht.trans hu⟩,by linarith only [ht,hp,hh],
    by linarith only [ht,hp,he]⟩

theorem trace_diameter (hn : 2≤n) (hu : inSettings u)
    {c : TraceCode n k}
    (ha : alignedTrace n k (traceWidth n k) (perturbed n u) c)
    (hb : alignedTrace n k (traceWidth n k) (perturbed n v) c) (i : Fin (n-1)) :
    |u i-v i|≤pix k^2/16 := by
  have hh := trace_settings hn hu (width_scale hn k).2.1 ha hb i
  have hv := nu_scale hn
  have he := mul_le_of_le_one_right hv.1.le hv.2.2.2
  have ht : 2*(seamNu n^2+seamNu n)≤seamMu n/16 := by linarith only [he,hv.2.1]
  apply le_of_mul_le_mul_left _ (mu_scale hn).1
  unfold traceWidth at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ht (sq_nonneg (pix k))]

def settingFits (hn : 2≤n) (a : Facing J) (s : I → Bool) (M K U : Type) (k : ℕ)
    (u : Fin (n-1) → ℝ) :=
  ∃ h : inSettings u, fogFits true (litFog (perturbed_dial hn h) a ∘ axisAt s)
    M K U (tubeCost (light (perturbed n u)) n ((traceWidth n k)^2/(16*n*denom true n)))

theorem setting_trace {hn : 2≤n} (hb : Function.Surjective s) (hk : Fintype.card K=n+1)
    (h : settingFits hn a₀ s M K U k u) :
    ∃ c : TraceCode n k,jointTrace c.1 (Fintype.card M) ∧
      alignedTrace n k (traceWidth n k) (perturbed n u) c := by
  obtain ⟨hu,ht⟩ := h
  have hh := perturbed_dial hn hu
  have hw := width_scale hn k
  have he := trace_read (light_linear hh a₀) hb hn hk hw.1 hw.2.2 k ht
  rwa [light_decode hh] at he

theorem setting_boxes (hn : 2≤n) (a : Facing J) (hb : Function.Surjective s)
    (hk : Fintype.card K=n+1) (M U : Type) [Fintype M] [Fintype U] (k : ℕ) :
    ∃ S : Finset (Fin (n-1) → ℝ),S.card≤traceBudget n k (Fintype.card M) ∧
      ∀ u,settingFits hn a s M K U k u → ∃ v∈S,∀ i,|u i-v i|≤pix k^2/16 := by
  classical
  obtain ⟨S,hs,hc⟩ := trace_universe n k (Fintype.card M)
  have hv (c : TraceCode n k) : ∃ v : Fin (n-1) → ℝ,
      ∀ u,inSettings u → alignedTrace n k (traceWidth n k) (perturbed n u) c →
      ∀ i,|u i-v i|≤pix k^2/16 := by
    by_cases h : ∃ v : Fin (n-1) → ℝ,alignedTrace n k (traceWidth n k) (perturbed n v) c
    · obtain ⟨v,hv⟩ := h
      exact ⟨v,fun _ hu he => trace_diameter hn hu he hv⟩
    exact ⟨fun _ => 0,fun u _ he => (h ⟨u,he⟩).elim⟩
  choose v hv using hv
  refine ⟨S.image v,Finset.card_image_le.trans hs,fun u h => ?_⟩
  obtain ⟨c,hh,he⟩ := setting_trace hb hk h
  obtain ⟨hu,_⟩ := h
  exact ⟨_,Finset.mem_image.mpr ⟨c,hc c hh,rfl⟩,hv c u hu he⟩

end TraceBoxes

end Feedback

#print axioms Feedback.cuts_min_step
#print axioms Feedback.cuts_apart
#print axioms Feedback.reference_zero
#print axioms Feedback.reference_one
#print axioms Feedback.reference_unit
#print axioms Feedback.reference_gap
#print axioms Feedback.reference_spacing
#print axioms Feedback.core_insert
#print axioms Feedback.core_diag
#print axioms Feedback.prod_distance
#print axioms Feedback.core_growth
#print axioms Feedback.scale_large
#print axioms Feedback.basis_nonzero
#print axioms Feedback.basis_zero
#print axioms Feedback.basis_growth
#print axioms Feedback.poly_boundary
#print axioms Feedback.poly_detect
#print axioms Feedback.poly_span
#print axioms Feedback.poly_slope
#print axioms Feedback.poly_sub
#print axioms Feedback.mu_scale
#print axioms Feedback.nu_scale
#print axioms Feedback.settings_abs
#print axioms Feedback.perturbed_analytic
#print axioms Feedback.pure_color
#print axioms Feedback.perturbed_shift
#print axioms Feedback.warped_error
#print axioms Feedback.perturbed_dial
#print axioms Feedback.perturbed_slope
#print axioms Feedback.seam_detect
#print axioms Feedback.box_radius
#print axioms Feedback.trace_settings
#print axioms Feedback.width_scale
#print axioms Feedback.trace_diameter
#print axioms Feedback.setting_trace
#print axioms Feedback.setting_boxes

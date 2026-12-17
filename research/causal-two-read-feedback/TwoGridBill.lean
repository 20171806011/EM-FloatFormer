import TwoOrbitMerge

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section GridWeight

variable {Z : Finset ℕ} {a q N t : ℕ} {L : ℕ → ℕ}

theorem spread_weight (hh : ∀ z∈Z, z+a≤t)
    (hs : ∀ z∈Z, ∀ w∈Z, z<w → z+a≤w) (hm : Monotone L) :
    a*(∑ z∈Z,L z)≤∑ n∈Finset.range t,L n := by
  let f : ℕ × ℕ → ℕ := fun p => p.1+p.2
  have hi : Set.InjOn f ↑(Z ×ˢ Finset.range a) := by
    rintro ⟨z,r⟩ hz ⟨w,s⟩ hw he
    simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at hz hw
    change z+r=w+s at he
    have h₁ := hs z hz.1 w hw.1
    have h₂ := hs w hw.1 z hz.1
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  have hu : (Z ×ˢ Finset.range a).image f ⊆ Finset.range t := by
    intro n hn
    obtain ⟨⟨z,r⟩,hz,rfl⟩ := Finset.mem_image.mp hn
    simp only [Finset.mem_product,Finset.mem_range] at hz
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Nat.add_lt_add_left hz.2 z) (hh z hz.1))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hu)
  rw [Finset.sum_image hi,Finset.sum_product,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [show a*L z=∑ _r ∈ Finset.range a,L z by simp]
  exact Finset.sum_le_sum fun r _ => hm (Nat.le_add_right z r)

theorem micro_sum (hq : 0<q) (L : ℕ → ℕ) (N : ℕ) :
    (∑ z∈Finset.range (q*N), L (z/q))=q*∑ j∈Finset.range N,L j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ,Nat.mul_add]
    congr 1
    rw [show q*L N=∑ _r∈Finset.range q, L N by simp]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt (Finset.mem_range.mp hr),Nat.zero_add]

theorem erase_cost (Z : Finset ℕ) (L : ℕ → ℕ) :
    ∑ z∈Z,L z≤L 0+∑ z∈Z.erase 0,L z := by
  by_cases h : 0∈Z
  · rw [Finset.add_sum_erase _ _ h]
  rw [Finset.erase_eq_of_notMem h]
  exact Nat.le_add_left _ _

end GridWeight

section TickBill

variable {B q a N : ℕ} {M : ℕ → Prop} {L : ℕ → ℕ}

theorem tick_bill (hq : 0<q) (ha : a≤q*B) (hm : markSpread B M)
    (hL : Monotone L) (N : ℕ) :
    a*B*(∑ z∈logKeys M q a N, L (z/q)) ≤
      a*B*L 0+(q*B+a)*(∑ j ∈ Finset.range (N+B), L j) := by
  let Z := logKeys M q a N
  let F := fun z => L (z/q)
  let T := ∑ j ∈ Finset.range (N+B),L j
  let P := fun z => logRoot M q z=z
  let W := (Z.erase 0).filter P
  let U := (Z.erase 0).filter (fun z => ¬P z)
  have hf : Monotone F := fun _ _ h => hL (Nat.div_le_div_right h)
  have hW : ∀ z∈W, 0<z ∧ z<q*N ∧ logRoot M q z=z := by
    intro z hz
    obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hz
    obtain ⟨hn,hz⟩ := Finset.mem_erase.mp hz
    exact ⟨Nat.pos_of_ne_zero hn,(mem_logKeys.mp hz).1,hp⟩
  have hU : ∀ z∈U, z<q*N ∧ logPick M q a z ∧ logRoot M q z<z := by
    intro z hz
    obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz,hg⟩ := mem_logKeys.mp (Finset.mem_erase.mp hz).2
    exact ⟨hz,hg,lt_of_le_of_ne (root_le _ _ _) hp⟩
  have h₁ : B*(∑ z∈W,F z)≤T := by
    have hx : ∀ z∈W, z+q*B≤q*(N+B) := by
      intro z hz
      rw [Nat.mul_add]
      exact Nat.add_le_add_right (hW z hz).2.1.le _
    have hu := spread_weight hx (fun z hz w hw h =>
      reset_spread hq hm (hW z hz).2.2 (hW w hw).2.2 (hW z hz).1 h) hf
    rw [Nat.mul_assoc] at hu
    exact Nat.le_of_mul_le_mul_left (hu.trans (micro_sum hq L (N+B)).le) hq
  have h₂ : a*(∑ z∈U,F z)≤q*T := by
    have hx : ∀ z∈U, z+a≤q*(N+B) := by
      intro z hz
      rw [Nat.mul_add]
      exact Nat.add_le_add (hU z hz).1.le ha
    have hu := spread_weight hx (fun z hz w hw h =>
      ordinary_spread hq h (hU z hz).2.1 (hU w hw).2.1 (hU w hw).2.2) hf
    exact hu.trans (micro_sum hq L (N+B)).le
  have h₃ := erase_cost Z F
  rw [←Finset.sum_filter_add_sum_filter_not (Z.erase 0) P F] at h₃
  have h₄ : F 0=L 0 := by simp [F]
  rw [h₄] at h₃
  change (∑ z∈Z,F z)≤L 0+((∑ z∈W,F z)+(∑ z∈U,F z)) at h₃
  change a*B*(∑ z∈Z,F z)≤a*B*L 0+(q*B+a)*T
  refine (Nat.mul_le_mul_left (a*B) h₃).trans ?_
  nlinarith only [Nat.mul_le_mul_left a h₁,Nat.mul_le_mul_left B h₂]

end TickBill

section ShiftBill

variable {A : Type} {B q a N H Q R : ℕ} {M : ℕ → Prop} {S : ℕ → A}

theorem shift_bill (f : ℕ → ℕ) (R t K : ℕ) :
    (∑ j ∈ Finset.range t,(f (j+R)+K))≤(∑ j∈Finset.range (t+R),f j)+t*K := by
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,
    Nat.add_comm t R,Finset.sum_range_add]
  simp_rw [Nat.add_comm _ R]
  omega

theorem merge_bill (hq : 0<q) (ha : a≤q*B) (hm : IsMarking S B Q R M)
    (N H : ℕ) :
    a*B*(∑ z∈logKeys M q a N, mergeBudget H B Q R q S z) ≤
      a*B*(R+1+(R+B+Q+H))+(q*B+a)*((∑ j ∈ Finset.range (N+B+R),
        matchDepth S j)+(N+B)*(R+B+Q+H)) := by
  let F := fun j => matchDepth S (j+R)+(R+B+Q+H)
  have hF : Monotone F := by
    intro i j h
    exact Nat.add_le_add_right (match_mono S (Nat.add_le_add_right h R)) _
  have hu := tick_bill hq ha hm.spread hF N
  have he : ∀ z, mergeBudget H B Q R q S z=F (z/q) := by
    intro z
    unfold mergeBudget F
    omega
  simp_rw [he]
  refine hu.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ?_)
    (Nat.mul_le_mul_left _ (shift_bill (matchDepth S) R (N+B) (R+B+Q+H))))
  unfold F
  rw [Nat.zero_add]
  exact Nat.add_le_add_right (match_bound S R) _

theorem margin_record (L : ℕ → ℕ) (N C U V : ℕ) :
    recordSum L (N+C)+(N+C)*U+(N+C)*V ≤ recordSum L N+
      ((C+1)*(C+U+V))*(N+1) := by
  have hu := record_expand L N C
  nlinarith only [hu,Nat.zero_le C,Nat.zero_le U,Nat.zero_le V,
    Nat.zero_le (C*C*N),Nat.zero_le (C*U*N),Nat.zero_le (C*V*N)]

end ShiftBill

section PrepareGrid

variable {A : Type} [Fintype A] {x : ℝ} {B Q q a : ℕ}

def gridMargin (A : Type) [Fintype A] (a q H B Q R D : ℕ) :=
  a*B*(R+1+(R+B+Q+H))+
    (q*B+a)*((D+B+R+1)*(D+B+R+biasCost A H+(R+B+Q+H)))

open Classical in
theorem prepare_grid (hx : ¬∃ u : ℚ, (u:ℝ)=x)
    (hBQ : spacedPeriod B Q) (hq : 0<q) (ha : a≤q*B)
    (C : A → ℝ) (N H D : ℕ) :
    let R := markRadius (A → Fin (2^H)) B Q
    ∃ b : ℝ, ∃ M : ℕ → Prop, 0≤b ∧ b<1 ∧ IsMarking (biasSymbol H C x b) B Q R M ∧
      a*B*(∑ z∈logKeys M q a (N+D), mergeBudget H B Q R q (biasSymbol H C x b) z) ≤
      (q*B+a)*recordSum (recordLag x) N+gridMargin A a q H B Q R D*(N+1) := by
  classical
  intro R
  let T := D+B+R
  let V := R+B+Q+H
  obtain ⟨b,hb,hu,he⟩ := bias_choose H (N+T) C hx
  obtain ⟨M,hM⟩ := marking_exists (biasSymbol H C x b) hBQ
  change IsMarking _ B Q R M at hM
  refine ⟨b,M,hb,hu,hM,(merge_bill hq ha hM (N+D) H).trans ?_⟩
  have hh : N+D+B+R=N+T := by unfold T;omega
  rw [hh]
  have ht := margin_record (recordLag x) N T (biasCost A H) V
  have hv := (Nat.add_le_add he
    (Nat.mul_le_mul_right V (show N+D+B≤N+T by omega))).trans ht
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left (q*B+a) hv) _).trans ?_
  let F := a*B*(R+1+V)
  let G := (T+1)*(T+biasCost A H+V)
  change F+(q*B+a)*(recordSum (recordLag x) N+G*(N+1))≤
    (q*B+a)*recordSum (recordLag x) N+(F+(q*B+a)*G)*(N+1)
  nlinarith only [Nat.zero_le (F*N)]

end PrepareGrid

section GridCover

variable {A : Type} [Fintype A] {x : ℝ} {B Q q a H : ℕ}

/-- A fixed additive price works for all depths N. All probe offsets may
use the same bias and the same grid, although the phase map can differ. -/
theorem grid_cover (hx : ¬∃ u : ℚ, (u:ℝ)=x)
    (hH : 2≤H) (hB : 0<B) (hBQ : spacedPeriod B Q)
    (hq : 0<q) (ha : a≤q*B) (hd : a ∣ Q)
    (C : A → ℝ) (D : ℕ) :
    ∃ K : ℕ, ∀ N : ℕ, ∃ b : ℝ, ∃ M : ℕ → Prop,
      0≤b ∧ b<1 ∧ ∀ g : Fin q → A, ∃ E : Finset ℝ,
        CutsIn E ∧ Forward E ∧
        a*B*E.card≤(q*B+a)*recordSum (recordLag x) N+K*(N+1) ∧
        ∀ z∈logKeys M q a (N+D), ∀ j, stripDigit (snapSeed hq H C x b g z) j=0 ∨
            stripDigit (snapSeed hq H C x b g z) j∈E := by
  classical
  let R := markRadius (A → Fin (2^H)) B Q
  refine ⟨gridMargin A a q H B Q R D,?_⟩
  intro N
  obtain ⟨b,M,hb,hu,hm,he⟩ := prepare_grid hx hBQ hq ha C N H D
  refine ⟨b,M,hb,hu,?_⟩
  intro g
  have hc := seeds_link (N:=N+D) hB hH hm hBQ hd hq g
  exact ⟨_,paths_inside _ _ _,paths_forward hc,
    (Nat.mul_le_mul_left _ (paths_price _ _ _)).trans he,fun _ hz j => paths_cover hc hz j⟩

end GridCover

section RadialScale

/-- A radius interval test. Only open intervals strictly exceeding the
ratio R are mandatory. -/
def radPt (x : ℝ) (s : Bool) (t : ℝ) := x+sg s*t

def RingHits (E : Finset ℝ) (x R lo hi : ℝ) :=
  ∀ s : Bool, ∀ u v : ℝ, 0<u → lo≤u → v≤hi → R*u<v →
    ∃ t ∈ Set.Ioo u v, radPt x s t∈E

def radBase (q : ℕ) := Real.exp (Real.log 2/q)

def rayScale (q z : ℕ) := 1/(radBase q)^z

variable {q i j : ℕ}

theorem base_gt_one (hq : 0<q) : 1<radBase q :=
  Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos (by norm_num)) (by positivity))

theorem base_pos (q : ℕ) : 0<radBase q := Real.exp_pos _

theorem base_power (hq : 0<q) : (radBase q)^q=2 := by
  rw [radBase,←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (q:ℝ)≠0),
    Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem ray_pos (q z : ℕ) : 0<rayScale q z :=
  one_div_pos.mpr (pow_pos (base_pos q) _)

theorem ray_monotone (hq : 0<q) : Antitone (rayScale q) := by
  intro i j h
  exact one_div_le_one_div_of_le (pow_pos (base_pos _) _) (pow_le_pow_right₀ (base_gt_one hq).le h)

theorem ray_strict (hq : 0<q) : StrictAnti (rayScale q) := by
  intro i j h
  exact one_div_lt_one_div_of_lt (pow_pos (base_pos _) _) (pow_lt_pow_right₀ (base_gt_one hq) h)

theorem ray_zero (q : ℕ) : rayScale q 0=1 := by simp [rayScale]

theorem ray_add (q i j : ℕ) :
    rayScale q (i+j)=rayScale q i*rayScale q j := by
  unfold rayScale
  rw [pow_add,one_div_mul_one_div]

theorem ray_power (hq : 0<q) (i : ℕ) : rayScale q (q*i)=pix i := by
  rw [rayScale,pow_mul,base_power hq,pix]

theorem ray_times (q i j : ℕ) :
    radBase q^j*rayScale q (i+j)=rayScale q i := by
  rw [ray_add,mul_left_comm,show radBase q^j*rayScale q j=1 from
    mul_one_div_cancel (pow_ne_zero _ (base_pos q).ne'),mul_one]

theorem zoom_add (i j : ℕ) : pix (i+j)=pix i*pix j := by
  unfold pix
  rw [pow_add,one_div_mul_one_div]

end RadialScale

section RayPrecision

variable {a q : ℕ} {R : ℝ}

theorem ray_precision (h : radBase q^a<R) :
    ∃ H : ℕ, 2≤H ∧ 2*pix H≤1/2 ∧
      (1+2*pix H)*radBase q^a<(1-2*pix H)*R := by
  have hp := pow_pos (base_pos q) a
  have hr := hp.trans h
  obtain ⟨n,hn⟩ := pick_depth (show 0<(R-radBase q^a)/(2*(R+radBase q^a)) from
    div_pos (sub_pos.mpr h) (by positivity))
  refine ⟨n+2,by omega,?_,?_⟩
  · have he := pix_le (show 2≤n+2 by omega)
    rw [show pix 2=1/4 by norm_num [pix]] at he
    linarith
  have he := (lt_div_iff₀ (by positivity : (0:ℝ)<2*(R+radBase q^a))).mp
    ((pix_le (Nat.le_add_right n 2)).trans_lt hn)
  linarith only [he]

theorem ray_phase (hq : 0<q) (z H : ℕ) :
    2^H*rayScale q (z%q)*pix (z/q+H)=rayScale q z := by
  have he : rayScale q z=rayScale q (z%q)*pix (z/q) := by
    rw [←ray_power hq,←ray_add,Nat.mod_add_div]
  rw [he,zoom_add,←mul_one (rayScale q (z%q)*pix (z/q)),←pix_mul H]
  ring

theorem ray_round (hq : 0<q) (z H : ℕ) :
    pix (z/q+H)≤2*pix H*rayScale q z := by
  have he : pix (z/q+1)≤rayScale q z := by
    rw [←ray_power hq]
    exact ray_monotone hq (by
      rw [Nat.mul_succ]
      have h := Nat.mod_lt z hq
      have hu := Nat.mod_add_div z q
      omega)
  rw [zoom_add]
  rw [show pix (z/q+1)=pix (z/q)*(1/2) by
    rw [zoom_add];norm_num [pix]] at he
  have hh := mul_le_mul_of_nonneg_left he (pix_pos H).le
  linarith only [hh]

end RayPrecision

section RayWindow

variable {q a D N : ℕ} {A R δ h x : ℝ} {M : ℕ → Prop}

theorem ray_window (hq : 0<q) (ha : 0<a) (hf : 0≤δ) (hu : δ≤1/2)
    (hg : (1+δ)*radBase q^a<(1-δ)*R)
    (hd : pix D≤A) {u v : ℝ} (hl : A*pix N≤u) (hv : v≤1/2) (hr : R*u<v) :
    ∃ z∈logKeys M q a (N+D), u < (1-δ)*rayScale q z ∧ (1+δ)*rayScale q z<v := by
  classical
  have hr1 : 1<R := by
    have hp := one_le_pow₀ (base_gt_one hq).le (n:=a)
    have ht : 0<R := pos_of_mul_pos_right
      ((mul_pos (by linarith : 0<1+δ) (pow_pos (base_pos q) a)).trans hg) (by linarith)
    nlinarith only [hg,hp,mul_nonneg hf ht.le,mul_nonneg hf (pow_pos (base_pos q) a).le]
  have h : ∃ z, (1-δ)*rayScale q z≤u := by
    refine ⟨q*(N+D),?_⟩
    rw [ray_power hq,Nat.add_comm,zoom_add]
    exact (mul_le_of_le_one_left (mul_pos (pix_pos D) (pix_pos N)).le
      (by linarith : 1-δ≤1)).trans ((mul_le_mul_of_nonneg_right hd (pix_pos N).le).trans hl)
  have hj := Nat.find_spec h
  have hb : Nat.find h≤q*(N+D) := by
    refine Nat.find_min' h ?_
    rw [ray_power hq,Nat.add_comm,zoom_add]
    exact (mul_le_of_le_one_left (mul_pos (pix_pos D) (pix_pos N)).le
      (by linarith : 1-δ≤1)).trans ((mul_le_mul_of_nonneg_right hd (pix_pos N).le).trans hl)
  have hz : 0<Nat.find h := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,ray_zero] at hj
    nlinarith only [hr1,hv,hr,hj,hu]
  obtain ⟨z,hlz,huz,hgz⟩ := log_grid M hq ha (Nat.find h-1)
  refine ⟨z,mem_logKeys.mpr ⟨by omega,hgz⟩,lt_of_not_ge (Nat.find_min h (by omega)),?_⟩
  have h₁ := ray_monotone hq (show Nat.find h≤z+a by omega)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤1-δ)
  have h₃ := mul_lt_mul_of_pos_right hg (ray_pos q (z+a))
  rw [mul_assoc,ray_times] at h₃
  linarith only [hr,h₃,mul_le_mul_of_nonneg_left (h₂.trans hj)
    (show 0≤R by linarith)]

end RayWindow

section RaySeed

variable {q a H : ℕ} {x b : ℝ}

def phaseShift (q H : ℕ) (r : Bool × Fin q) :=
  sg r.1*(2:ℝ)^H*rayScale q r.2.val

theorem seed_error (hq : 0<q) (H : ℕ) (x : ℝ) (hb : 0≤b) (hu : b<1)
    (s : Bool) (z : ℕ) :
    |snapSeed hq H (phaseShift q H) x b (Prod.mk s) z-radPt x s (rayScale q z)|≤
      2*pix H*rayScale q z := by
  let d := phaseShift q H (s,tick hq z)+b
  let j := z/q
  let l : ℝ := (snapNum H x d j:ℝ)-(2^H*2^j*x+d)
  have hl : |l+b|≤1 := by
    have he := snap_error H x d j
    unfold l
    rw [abs_le]
    constructor <;> linarith
  have ht : (2:ℝ)^H*2^j*pix (j+H)=1 := by
    rw [mul_comm ((2:ℝ)^H) (2^j),←pow_add,pix_mul]
  have hc : d*pix (j+H)=sg s*rayScale q z+b*pix (j+H) := by
    rw [show d=sg s*(2:ℝ)^H*rayScale q (z%q)+b by rfl,
      add_mul,mul_assoc (sg s),mul_assoc (sg s),ray_phase hq]
  have he : snapSeed hq H (phaseShift q H) x b (Prod.mk s) z-radPt x s (rayScale q z)=
      (l+b)*pix (j+H) := by
    change (snapNum H x d j:ℝ)*pix (j+H)-(x+sg s*rayScale q z)=_
    unfold l
    linarith only [hc,congrArg (fun a : ℝ => x*a) ht]
  rw [he,abs_mul,abs_of_pos (pix_pos _)]
  exact (mul_le_of_le_one_left (pix_pos _).le hl).trans (ray_round hq z H)

end RaySeed

section RayPay

variable {x b h δ u v t y A R : ℝ} {q a H D N : ℕ} {s : Bool} {M : ℕ → Prop}

theorem rad_inside (hl : h≤x) (hr : h≤1-x) (hp : 0<t) (hu : t<h) (s : Bool) :
    radPt x s t∈Set.Ioo (0:ℝ) 1 := by
  cases s <;> simp only [radPt,sg,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul,
    Set.mem_Ioo] <;> constructor <;> linarith

theorem rad_perturb (he : |y-radPt x s t|≤δ*t)
    (hu : u<(1-δ)*t) (hv : (1+δ)*t<v) :
    ∃ w∈Set.Ioo u v, radPt x s w=y := by
  rw [abs_le] at he
  cases s
  · refine ⟨x-y,?_,?_⟩
    · simp [radPt,sg] at he
      constructor <;> linarith
    simp [radPt,sg]
  refine ⟨y-x,?_,?_⟩
  · simp [radPt,sg] at he
    constructor <;> linarith
  simp [radPt,sg]

theorem seed_pays {E : Bool → Finset ℝ} (hq : 0<q) (ha : 0<a)
    (hb : 0≤b) (hu : b<1) (hH : 2*pix H≤1/2)
    (hg : (1+2*pix H)*radBase q^a<(1-2*pix H)*R)
    (hd : pix D≤A) (hh : h≤1/2) (hl : h≤x) (hr : h≤1-x)
    (he : ∀ s : Bool, ∀ z∈logKeys M q a (N+D), ∀ j,
      stripDigit (snapSeed hq H (phaseShift q H) x b (Prod.mk s) z) j=0 ∨
      stripDigit (snapSeed hq H (phaseShift q H) x b (Prod.mk s) z) j∈E s) :
    RingHits (E false ∪ E true) x R (A*pix N) h := by
  intro s u v hp hx hy hR
  obtain ⟨z,hz,hz₀,hz₁⟩ := ray_window (M:=M) hq ha (by have := pix_pos H;positivity)
    hH hg hd hx (hy.trans hh) hR
  obtain ⟨w,hw,heq⟩ := rad_perturb (seed_error hq H x hb hu s z) hz₀ hz₁
  refine ⟨w,hw,?_⟩
  have hi := rad_inside hl hr (hp.trans hw.1) (hw.2.trans_le hy) s
  have hk := he s z hz 0
  rw [←heq,digit_zero hi.1.le hi.2] at hk
  have hs := hk.resolve_left hi.1.ne'
  exact Finset.mem_union.mpr (by cases s;exact .inl hs;exact .inr hs)

end RayPay

section RecordCover

variable {x h R A : ℝ} {B a q : ℕ}

/-- Streaming upper bound at every strict logarithmic spacing a/q.
The forward-closed set is directly deployable as an integer rank table. -/
theorem record_cover (hx : ¬∃ u : ℚ, (u:ℝ)=x) (hA : 0<A)
    (hh : h≤1/2) (hl : h≤x) (hr : h≤1-x)
    (hq : 0<q) (ha : 0<a) (hB : a≤B) (hg : radBase q^a<R) :
    ∃ K : ℕ, ∀ N : ℕ, ∃ E : Finset ℝ, CutsIn E ∧ Forward E ∧
      RingHits E x R (A*pix N) h ∧
      a*B*E.card≤2*(q*B+a)*recordSum (recordLag x) N+K*(N+1) := by
  obtain ⟨D,hD⟩ := pick_depth hA
  obtain ⟨H,hH,hj,hg'⟩ := ray_precision hg
  have hb := ha.trans_le hB
  have hf : a≤q*B := hB.trans (by simpa only [one_mul] using Nat.mul_le_mul_right B (show 1≤q from hq))
  obtain ⟨K,hK⟩ := grid_cover hx hH hb (factorial_period hb) hq hf
    (Nat.dvd_factorial ha hB) (phaseShift q H) D
  refine ⟨2*K,?_⟩
  intro N
  obtain ⟨b,M,hb₀,hb₁,he⟩ := hK N
  choose E hc hf' hp hu using fun s => he (Prod.mk s)
  refine ⟨E false ∪ E true,cuts_in_union (hc false) (hc true),
    forward_union (hf' false) (hf' true),
    seed_pays hq ha hb₀ hb₁ hj hg' hD.le hh hl hr hu,?_⟩
  refine (Nat.mul_le_mul_left _ (Finset.card_union_le (E false) (E true))).trans ?_
  rw [Nat.mul_add]
  exact (Nat.add_le_add (hp false) (hp true)).trans (le_of_eq (by ring))

end RecordCover

section RegularBill

variable {q a N D : ℕ} {x R h A : ℝ}

theorem constant_origin (j : ℕ) : lastOrigin (fun _ => False) j=0 := by
  exact (origin_spec (fun _ => False) j).2.1.resolve_right id

theorem regular_price (hq : 0<q) (a N : ℕ) :
    a*(logKeys (fun _ => False) q a N).card≤q*N+a := by
  let Z := logKeys (fun _ => False) q a N
  have he : ∀ z∈Z, z+a≤q*N+a :=
    fun _ hz => Nat.add_le_add_right (mem_logKeys.mp hz).1.le _
  have hs : ∀ z∈Z, ∀ w∈Z, z<w → z+a≤w := by
    intro z hz w hw h
    refine ordinary_spread hq h (mem_logKeys.mp hz).2 (mem_logKeys.mp hw).2 ?_
    rw [logRoot,constant_origin,Nat.mul_zero]
    omega
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_one,Z] using
    spread_weight he hs (show Monotone (fun _ : ℕ => (1:ℕ)) from monotone_const)

def regularCuts (x : ℝ) (q a N : ℕ) :=
  let Z := logKeys (fun _ => False) q a N
  ((Z ×ˢ (Finset.univ : Finset Bool)).image fun p =>
    radPt x p.2 (rayScale q p.1)).filter (fun y => 0<y ∧ y<1)

theorem regular_inside (x : ℝ) (q a N : ℕ) : CutsIn (regularCuts x q a N) :=
  fun _ hy => (Finset.mem_filter.mp hy).2

theorem regular_bill (x : ℝ) (hq : 0<q) (a N : ℕ) :
    a*(regularCuts x q a N).card≤2*(q*N+a) := by
  unfold regularCuts
  dsimp only
  refine (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _ |>.trans Finset.card_image_le)).trans ?_
  rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
  nlinarith only [regular_price hq a N]

end RegularBill

section RegularCover

variable {q a N D : ℕ} {x R h A : ℝ}

/-- Terminal upper bound, with constant rather than linear overhead. -/
theorem regular_cover (hA : 0<A)
    (hh : h≤1/2) (hl : h≤x) (hr : h≤1-x)
    (hq : 0<q) (ha : 0<a) (hg : radBase q^a<R) :
    ∃ K : ℕ, ∀ N : ℕ, ∃ E : Finset ℝ, CutsIn E ∧
      RingHits E x R (A*pix N) h ∧ a*E.card≤2*q*N+K := by
  obtain ⟨D,hD⟩ := pick_depth hA
  refine ⟨2*(q*D+a),?_⟩
  intro N
  refine ⟨regularCuts x q a (N+D),regular_inside _ _ _ _,?_,
    (regular_bill x hq a _).trans (le_of_eq (by ring))⟩
  intro s u v hp hx hy hR
  obtain ⟨z,hz,hz₀,hz₁⟩ := ray_window (M:=fun _ => False) hq ha
    (δ:=0) le_rfl (by norm_num) (by simpa using hg) hD.le hx (hy.trans hh) hR
  simp only [sub_zero,add_zero,one_mul] at hz₀ hz₁
  refine ⟨rayScale q z,⟨hz₀,hz₁⟩,Finset.mem_filter.mpr ⟨?_,
    rad_inside hl hr (ray_pos q z) (hz₁.trans_le hy) s⟩⟩
  exact Finset.mem_image.mpr ⟨(z,s),Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩,rfl⟩

end RegularCover

end Feedback

#print axioms Feedback.spread_weight
#print axioms Feedback.micro_sum
#print axioms Feedback.erase_cost
#print axioms Feedback.tick_bill
#print axioms Feedback.shift_bill
#print axioms Feedback.merge_bill
#print axioms Feedback.margin_record
#print axioms Feedback.prepare_grid
#print axioms Feedback.grid_cover
#print axioms Feedback.base_gt_one
#print axioms Feedback.base_pos
#print axioms Feedback.base_power
#print axioms Feedback.ray_pos
#print axioms Feedback.ray_monotone
#print axioms Feedback.ray_strict
#print axioms Feedback.ray_zero
#print axioms Feedback.ray_add
#print axioms Feedback.ray_power
#print axioms Feedback.ray_times
#print axioms Feedback.zoom_add
#print axioms Feedback.ray_precision
#print axioms Feedback.ray_phase
#print axioms Feedback.ray_round
#print axioms Feedback.ray_window
#print axioms Feedback.seed_error
#print axioms Feedback.rad_inside
#print axioms Feedback.rad_perturb
#print axioms Feedback.seed_pays
#print axioms Feedback.record_cover
#print axioms Feedback.constant_origin
#print axioms Feedback.regular_price
#print axioms Feedback.regular_inside
#print axioms Feedback.regular_bill
#print axioms Feedback.regular_cover

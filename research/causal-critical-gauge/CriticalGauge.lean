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
namespace CriticalGauge
open Real MeasureTheory Set


def trial (p : ℝ) (b : Bool) := if b then p else 1-p

def law {m : ℕ} (p : ℝ) (w : Fin m→Bool) :=
  ∏ i, trial p (w i)

theorem law_pos {p : ℝ} (hp : 0<p) (hu : p<1) {m : ℕ} (w : Fin m→Bool) :
    0<law p w := by
  apply Finset.prod_pos
  intro i _
  unfold trial
  split <;> linarith

theorem mass (p : ℝ) (m : ℕ) :
    ∑ w : Fin m→Bool, law p w = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool)=>trial p b)]
  simp [trial]

theorem ratio_one {p q : ℝ} (hp : 0<p) (hu : p<1) :
    ∑ b : Bool,(trial q b)^2/trial p b=1+(q-p)^2/(p*(1-p)) := by
  simp only [Fintype.sum_bool,trial,↓reduceIte,Bool.false_eq_true]
  have : 0<1-p := by linarith
  field_simp
  ring

theorem ratio_product {p q : ℝ} (hp : 0<p) (hu : p<1) (m : ℕ) :
    ∑ w : Fin m→Bool, (law q w)^2/law p w=(1+(q-p)^2/(p*(1-p)))^m := by
  unfold law
  simp only [← Finset.prod_pow,← Finset.prod_div_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool)=>(trial q b)^2/trial p b)]
  simp only [ratio_one hp hu,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem growth {m v : ℕ} {x : ℝ} (hx : 0≤x) (hh : m*x≤144*(v:ℝ)^2) :
    (1+x)^m ≤ (2:ℝ)^(288*v^2) := by
  have h₂ : 1/2≤log (2:ℝ) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [log_div one_ne_zero (by norm_num),log_one] at h
    linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  have h := Real.log_le_sub_one_of_pos (show 0<1+x by linarith)
  linarith only [hh,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg (v:ℝ))]

theorem relative_price {p q r : ℝ} {m v : ℕ} (hp : 0<p) (hu : p≤1/4)
    (hr : 0<r) (hμ : r^2/3 ≤ m*p)
    (he : ((m:ℝ)*(q-p))^2=(6*v*r)^2) :
    m*((q-p)^2/(p*(1-p))) ≤ 144*(v:ℝ)^2 := by
  have hn : 0<(m:ℝ) := pos_of_mul_pos_left (by linarith [sq_pos_of_pos hr] :
    0<(m:ℝ)*p) hp.le
  have hc : r^2/4≤m*p*(1-p) := by
    linarith only [hμ,mul_le_mul_of_nonneg_left hu (mul_pos hn hp).le]
  have : 0<1-p := by linarith
  field_simp
  apply le_of_mul_le_mul_left _ hn
  linarith only [he,mul_le_mul_of_nonneg_left hc (sq_nonneg (v:ℝ))]

theorem transfer {ι : Type*} [Fintype ι] (p q : ι→ℝ) (hp : ∀ i,0<p i)
    (S : Finset ι) {C : ℝ} (hc : 0<C) (hm : ∑ i,q i^2/p i≤C)
    (hS : 1/2 ≤ ∑ i ∈ S, q i) :
    1/(4*C)≤∑ i ∈ S,p i := by
  have hb : ∀ i,4*C*q i ≤ 4*C^2*p i + q i^2/p i := by
    intro i
    have := hp i
    field_simp
    linarith only [sq_nonneg (2*C*p i-q i)]
  have h₀ := Finset.sum_le_sum (s:=S) (fun i _=>hb i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h₀
  have h₁ : ∑ i ∈ S,q i^2/p i ≤ C :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _=>div_nonneg (sq_nonneg _) (hp i).le)) hm
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hc
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left hS hc.le]

theorem shifted_count {p q r : ℝ} {m v : ℕ} (hp : 0<p) (hu : p≤1/4)
    (hr : 0<r) (hμ : r^2/3 ≤ m*p)
    (he : ((m:ℝ)*(q-p))^2=(6*v*r)^2)
    (S : Finset (Fin m→Bool)) (h : 1/2 ≤ ∑ w ∈ S, law q w) :
    1/(4*(2:ℝ)^(288*v^2))≤∑ w ∈ S,law p w := by
  have hh : p<1 := by linarith
  apply transfer (law p) (law q) (law_pos hp hh) S (by positivity) _ h
  rw [ratio_product hp hh]
  exact growth (div_nonneg (sq_nonneg _) (mul_pos hp (by linarith)).le)
    (relative_price hp hu hr hμ he)


def tally {m : ℕ} (w : Fin m→Bool) :=
  ∑ i, if w i then (1:ℝ) else 0

theorem count_step {m : ℕ} (b : Bool) (w : Fin m→Bool) :
    tally (Fin.consEquiv (fun _ : Fin (m+1)=>Bool) (b,w)) =
       (if b then (1:ℝ) else 0)+tally w := by
  unfold tally
  rw [Fin.sum_univ_succ]
  simp [Fin.consEquiv]

theorem law_step {m : ℕ} (p : ℝ) (b : Bool) (w : Fin m→Bool) :
    law p (Fin.consEquiv (fun _ : Fin (m+1)=>Bool) (b,w)) = trial p b*law p w := by
  unfold law
  rw [Fin.prod_univ_succ]
  simp [Fin.consEquiv]

theorem variance (m : ℕ) (p : ℝ) :
    ∑ w : Fin m→Bool,law p w*(tally w-m*p)^2 = m*p*(1-p) := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1)=>Bool)),
      Fintype.sum_prod_type,Fintype.sum_bool,←Finset.sum_add_distrib]
    have hh := mass p m
    calc
      _ = ∑ w : Fin m→Bool,(law p w*(tally w-m*p)^2+
           law p w*(p*(1-p))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [law_step,law_step,count_step,count_step]
        simp only [trial,↓reduceIte,Bool.false_eq_true,Nat.cast_succ]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,ih,hh,Nat.cast_succ]
        ring

def typical (m : ℕ) (p r : ℝ) :=
   Finset.univ.filter (fun w : Fin m→Bool=>|tally w-m*p|<2*r)

theorem central_mass {m : ℕ} {p r : ℝ} (hp : 0<p) (hu : p<1)
    (hr : 0<r) (hμ : m*p≤2*r^2) :
    1/2 ≤ ∑ w ∈ typical m p r,law p w := by
  unfold typical
  rw [Finset.sum_filter]
  have h (w : Fin m→Bool) :
      4*r^2*law p w ≤ law p w*(tally w-m*p)^2 +
        4*r^2*(if |tally w-m*p|<2*r then law p w else 0) := by
    have h₁ := law_pos hp hu w
    split
    · linarith only [mul_nonneg h₁.le (sq_nonneg (tally w-m*p))]
    · rename_i hl
      have h₂ := pow_le_pow_left₀ (by positivity : 0≤2*r) (not_lt.mp hl) 2
      rw [sq_abs] at h₂
      linarith only [mul_le_mul_of_nonneg_left h₂ h₁.le]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun w _=>h w)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,mass,variance] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [hh,hμ,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg p)]

theorem local_deviation {p q r : ℝ} {m v : ℕ} (hp : 0<p) (hu : p≤1/4)
    (hr : 0<r) (hμ : r^2/3 ≤ m*p)
    (he : ((m:ℝ)*(q-p))^2=(6*v*r)^2) (hq : 0<q) (hq' : q<1)
    (hm : m*q≤2*r^2) :
    1/(4*(2:ℝ)^(288*v^2)) ≤ ∑ w ∈ typical m q r,law p w :=
  shifted_count hp hu hr hμ he _ (central_mass hq hq' hr hm)


theorem shift_event {m v : ℕ} {p r s : ℝ} (hp : 0<p) (hu : p≤1/4)
    (hr : 0<r) (hv : 24*v≤r) (hm : r^2/3≤m*p) (hm' : m*p≤5*r^2/4)
    (hs : s=6*v*r ∨ s=-(6*v*r))
    (A : Finset (Fin m→Bool))
    (ha : ∀ w : Fin m→Bool, |tally w-(m*p+s)|<2*r → w∈A) :
    1/(4*(2:ℝ)^(288*v^2)) ≤ ∑ w ∈ A,law p w := by
  have hn : 0<(m:ℝ) := pos_of_mul_pos_left (by linarith [sq_pos_of_pos hr] :
    0<(m:ℝ)*p) hp.le
  have hs' : -(r^2/4)≤s ∧ s≤r^2/4 := by
    have h₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) hr.le
    rcases hs with h|h <;> constructor <;>
      linarith only [mul_le_mul_of_nonneg_right hv hr.le,h,h₀]
  let q := p+s/m
  have hq : (m:ℝ)*q=m*p+s := by dsimp [q];field_simp
  have hl : 0<q := by
    apply pos_of_mul_pos_right _ hn.le
    linarith only [hq,hs'.1,hm,sq_pos_of_pos hr]
  have ht : q<1 := by
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [hq,hs'.2,hm,mul_le_mul_of_nonneg_left hu hn.le,hn]
  have he : ((m:ℝ)*(q-p))^2=(6*v*r)^2 := by
    rw [mul_sub,hq,add_sub_cancel_left]
    rcases hs with hh|hh <;> rw [hh]
    ring
  have ht' : (m:ℝ)*q≤2*r^2 := by linarith only [hm',hq,hs'.2,sq_nonneg r]
  refine (local_deviation hp hu hr hm he hl ht ht').trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w hw
    exact ha w (by rw [← hq]; exact (Finset.mem_filter.mp hw).2)
  · exact fun w _ _=>(law_pos hp (by linarith) w).le

theorem slow_crossing {m v : ℕ} {p r y μ : ℝ} (hp : 0<p) (hu : p≤1/4)
    (hr : 0<r) (hv : 24*v≤r) (hv' : 1≤(v:ℝ))
    (hm : r^2/3≤m*p) (hm' : m*p≤5*r^2/4)
    (hμ : μ+m*p≤r^2+v*r) (hy : y≤μ+2*r) :
    1/(4*(2:ℝ)^(288*v^2)) ≤ ∑ w ∈ Finset.univ.filter
      (fun w : Fin m→Bool=>y+tally w<r^2),law p w := by
  refine shift_event hp hu hr hv hm hm' (Or.inr rfl) _ ?_
  intro w hw
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  linarith only [hy,hμ,(abs_lt.mp hw).2,
    mul_le_mul_of_nonneg_right hv' hr.le, hr]

theorem fast_crossing {m v : ℕ} {p r y μ : ℝ} (hp : 0<p) (hu : p≤1/4)
    (hr : 0<r) (hv : 24*v≤r) (hv' : 1≤(v:ℝ))
    (hm : r^2/3≤m*p) (hm' : m*p≤5*r^2/4)
    (hμ : r^2-2*v*r≤μ+m*p) (hy : μ-2*r≤y) :
    1/(4*(2:ℝ)^(288*v^2)) ≤ ∑ w ∈ Finset.univ.filter
      (fun w : Fin m→Bool=>r^2≤y+tally w),law p w := by
  refine shift_event hp hu hr hv hm hm' (Or.inl rfl) _ ?_
  intro w hw
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  linarith only [hy,hμ,(abs_lt.mp hw).1,
    mul_le_mul_of_nonneg_right hv' hr.le]


def oddMass (p : ℝ) (n : ℕ) := (1-(1-2*p)^n)/2

theorem even_reflection (p : ℝ) (n : ℕ) :
    oddMass (1-p) (2*n)=oddMass p (2*n) := by
  unfold oddMass
  rw [show 1-2*(1-p)= -(1-2*p) by ring,pow_mul,pow_mul,neg_sq]

theorem interval_mass {p : ℝ} (hp : |1-2*p|≤1/8) (n : ℕ) (b : Bool) :
    7/16≤ trial (oddMass p (n+1)) b ∧ trial (oddMass p (n+1)) b≤9/16 := by
  have hh : |(1-2*p)^(n+1)| ≤ 1/8 := by
    rw [abs_pow,pow_succ]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (by linarith))).trans hp
  unfold trial oddMass
  split <;> constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem four_segments {ι : Type*} [Fintype ι] (a b : ι→ℝ)
    (ha : ∀ i, 0≤a i ∧ a i≤9/16)
    (hb : ∀ i, 7/16≤b i) (hn : Fintype.card ι ≤ 4) :
    (∏ i,a i)≤3*∏ i,b i := by
  calc
    _ ≤ ∏ i, (9/7:ℝ)*b i := by
      apply Finset.prod_le_prod₀ (fun i _=>(ha i).1)
      intro i _
      linarith only [hb i,(ha i).2]
    _ = (9/7:ℝ)^(Fintype.card ι)*∏ i,b i := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _=>by
        linarith only [hb i]))
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤9/7) hn).trans (by norm_num)

theorem conditional_pair {A B Q : ℝ} (h : A≤3*B) (hq : 0<Q) :
    A/Q≤3*(B/Q) := by
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right h hq.le

theorem common_atom {A B z : ℝ} (ha : 0≤A) (h : A≤3*B) :
    A/384 ≤ A*(z-7/16)^2+B*(z-9/16)^2 := by
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (z-9/16)),
    mul_nonneg ha (sq_nonneg (2*z-1)),mul_nonneg ha (sq_nonneg (z-7/16))]

theorem common_loss {ι : Type*} [Fintype ι] (a b z : ι→ℝ)
    (ha : ∀ i,0≤a i) (h : ∀ i,a i≤3*b i) :
    (∑ i,a i)/384 ≤ ∑ i, (a i*(z i-7/16)^2+b i*(z i-9/16)^2) := by
  rw [Finset.sum_div]
  exact Finset.sum_le_sum (fun i _=>common_atom (ha i) (h i))


theorem billed_positions {ι : Type*} (slots : Finset ι) (t : ι→ℕ)
    (starts : Finset ℕ) (p w : ℕ) :
    (starts.filter (fun j=>∃ i ∈ slots,j+p≤t i ∧ t i<j+p+w)).card ≤
      slots.card*w := by
  classical
  let V := fun i=>starts.filter (fun j=>j+p≤t i ∧ t i<j+p+w)
  have h (i : ι) : (V i).card≤w := by
    rw [←Finset.card_range w]
    apply Finset.card_le_card_of_injOn (fun j=>t i-(j+p))
    · intro j hj
      have h₁ := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_coe,Finset.mem_range]
      omega
    · intro a ha b hb he
      have h₁ := (Finset.mem_filter.mp ha).2
      have h₂ := (Finset.mem_filter.mp hb).2
      dsimp at he
      omega
  have he : starts.filter (fun j=>∃ i ∈ slots,j+p≤t i ∧ t i<j+p+w) =
      slots.biUnion V := by
    ext j; simp [V]
    constructor
    · rintro ⟨h₀,i,h₁,h₂⟩
      exact ⟨i,h₁,h₀,h₂⟩
    · rintro ⟨i,h₁,h₀,h₂⟩
      exact ⟨h₀,i,h₁,h₂⟩
  rw [he]
  exact Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (s:=slots) (fun i _=>h i)).trans (by simp))

theorem far_set {N A U T j t a : ℕ} (hu : a≤U) (hn : N≤t+a)
    (ht : 4*T<5*N) (hj : 3*N+12*U≤4*j)
    (ha : 4*A<3*N+4*(t+a+2*U)) :
    2*T≤2*j+t ∧ A<j+t := by
  omega

theorem no_reliable {t a G δ P x : ℝ} (hG : 2*δ≤G) (hpos : 0≤G)
    (hL : x<t+G/2 → t+G<P)
    (hR : t+a-G/2≤x → P≤t-G)
    (h : ¬(t+G/2≤x ∧ x<t+a-G/2)) :
    ¬(P≤x ∧ x<P+a+δ) := by
  by_cases hp : x<t+G/2
  · have h₀ := hL hp
    intro hh
    linarith only [hp,h₀,hh.1,hpos]
  · have hq : t+a-G/2≤x := le_of_not_gt (fun he=>h ⟨le_of_not_gt hp,he⟩)
    have h₀ := hR hq
    intro hh
    linarith only [hq,h₀,hh.2,hG]

theorem total_defect {J G v L R N a δ U : ℝ}
    (hJ : 1≤J) (hG : 0<G) (hv : 1≤v) (hs : v*G≤a)
    (hR : 0≤R) (ha : a≤U)
    (hn : N=J*a+3*a/8) (hu : J*G=1024*U) (hd : J*δ=U) (hd' : 0≤δ)
    (hm : (L+R)*a ≤ (J+1)*a+v*J*G/32)
    (hm' : L+R≤3*J) :
    v*J*G/16 ≤ max 0 (3*N/4-L*(a+δ)) + max 0 (N/4-3*U-R*(a-v*G)) := by
  have hab : 0≤a := (mul_pos (show 0<v by linarith) hG).le.trans hs
  have hh := le_max_right (0:ℝ) (3*N/4-L*(a+δ))
  have hh' := le_max_right (0:ℝ) (N/4-3*U-R*(a-v*G))
  have hu' : J*G≤v*J*G := by
    linarith only [mul_le_mul_of_nonneg_right hv (mul_pos (show 0<J by linarith) hG).le]
  by_cases he : J/8≤R
  · have hδ : L*δ≤3*U := by
      linarith only [hd,mul_le_mul_of_nonneg_right hm' hd',mul_nonneg hR hd']
    linarith only [hh,hh',hn,ha,hab,hδ,hu,hu',hm,
      mul_le_mul_of_nonneg_right he (show 0≤v*G by linarith [mul_pos (show 0<v by linarith) hG])]
  · have hr : R*a≤J*a/8 := by
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge he) hab]
    have hj : v*J*G≤J*a := by
      linarith only [mul_le_mul_of_nonneg_left hs (show 0≤J by linarith)]
    have hh₀ := le_max_left (0:ℝ) (3*N/4-L*(a+δ))
    linarith only [hh₀,hh',hr,hj,hu',hn,hu,ha,hab,mul_nonneg hR
      (mul_pos (show 0<v by linarith) hG).le]


theorem budget {J a G N : ℕ} (h : 1024*a≤J*G) (hg : G≤a)
    (hn : 8*N=8*(J*a)+3*a) :
    N ≤ (J-2)*(a+G) := by
  rw [Nat.sub_mul, Nat.mul_add J]
  omega

theorem calendar {J s N y u : ℕ} (hs : 0<s) (hJ : 2≤J) (hn : N≤(J-2)*s)
    (hy : y<N) (hu : u<s) :
    (y+u)/s < J-1 := by
  rw [Nat.div_lt_iff_lt_mul hs]
  rw [show J-1=J-2+1 by omega,Nat.succ_mul]
  omega

theorem rotate (y u : ℕ) {s : ℕ} (hs : 0<s) (hu : u<s) :
    (y+u)%s=if y%s+u<s then y%s+u else y%s+u-s := by
  rw [←Nat.mod_add_mod]
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt]
    have := Nat.mod_lt y hs
    omega

theorem permute {s : ℕ} (y : ℕ) (hs : 0<s) :
    (Finset.range s).image (fun u=>(y+u)%s) = Finset.range s := by
  ext i
  rw [Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨u,_,rfl⟩
    exact Nat.mod_lt _ hs
  · intro hi
    have hy := Nat.mod_lt y hs
    by_cases h : y%s≤ i
    · refine ⟨i-y%s, Finset.mem_range.mpr (by omega), ?_⟩
      rw [rotate y _ hs (by omega)]
      split <;> omega
    · refine ⟨s+i-y%s, Finset.mem_range.mpr (by omega), ?_⟩
      rw [rotate y _ hs (by omega)]
      split <;> omega

def goodShift (s q e y : ℕ) :=
  (Finset.range s).filter (fun u=> s/2+e < (y+u)%s + q ∧ (y+u)%s+e < s/2+q)

theorem central_shifts {s q : ℕ} (y e : ℕ) (hs : 0<s) (hq : 2*q≤s) :
    2*q ≤ (goodShift s q e y).card+2*e+1 := by
  let A := Finset.Ico (s/2+e+1-q) (s/2+q-e)
  have ha : A ⊆ (goodShift s q e y).image (fun u=>(y+u)%s) := by
    intro i hi
    have hx := Finset.mem_Ico.mp hi
    have h : i ∈ (Finset.range s).image (fun u=>(y+u)%s) := by
      rw [permute y hs,Finset.mem_range]
      omega
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,by omega⟩,he⟩
  have h : A.card ≤ (goodShift s q e y).card :=
    (Finset.card_le_card ha).trans Finset.card_image_le
  unfold A at h
  rw [Nat.card_Ico] at h
  omega

theorem raw_shift (u s y : ℕ) :
    ((y+u)/s*s + s/2) + (y+u)%s = y+u+s/2 := by
  have h := Nat.div_add_mod (y+u) s
  rw [Nat.mul_comm] at h
  omega

theorem shifted_capture {t p f l z j y q w r s e : ℤ}
    (hf : 0≤f) (hf' : f≤z) (hl : 2*q≤l+z)
    (h : e=|y-j|+|p-t|+z) (hh : w=t+q+y+s-r)
    (hu : s+e<r+q) (hv : r+e<s+q) :
    j+p+f≤w ∧ w<j+p+f+l := by
  have h₁ := le_abs_self (y-j)
  have h₂ := neg_le_abs (y-j)
  have h₃ := le_abs_self (p-t)
  have h₄ := neg_le_abs (p-t)
  omega

theorem clamp_time {u w b P L : ℕ} (hu : u≤b)
    (h : P≤w) (h' : w<L) (hl : u<L) (hb : P≤b) :
    P≤max u (min b w) ∧ max u (min b w)<L ∧
    u≤max u (min b w) ∧ max u (min b w)≤b := by
  omega

theorem risk_upper {K D r : ℝ} (hD : 0<D) (hK : D≤K^2)
    (h : r≤16*((1+24/63)/(256*K^2)+(2/D)/64)) :
    r≤1/D := by
  have hk : K≠0 := by intro he; rw [he] at hK; nlinarith
  apply h.trans
  field_simp
  rw [div_le_iff₀ (sq_pos_of_ne_zero hk)]
  linarith


theorem price_fraction {J G v D N lam F : ℝ}
    (hJ : 0<J) (hG : 0<G) (hv : 0<v) (hD : 0<D)
    (hn : 0<N) (hu : N≤16*D*J*G)
    (hl : 0<lam) (hf : v*J*G/16≤F) :
    lam*v/(256*D)≤lam*F/N := by
  have hi : 0<F := lt_of_lt_of_le (by positivity) hf
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu hv.le,
    mul_le_mul_of_nonneg_left hf hD.le]

theorem sharp_risk {c x y R : ℝ} (hc : 0<c) (hx : x≤c)
    (hp : 8192*c-x≤y) (hl : y/768-x/64≤R) : c≤R := by
  linarith only [hc,hx,hp,hl]

theorem half_price {J a N z M : ℝ}
    (hm : 0≤M) (hJ : 16≤J) (ha : 0<a) (hz : 64*z≤a)
    (hn : J*a≤N) (h : 2*M≤J) :
    (M+1)*(a+z) ≤ 2*N/3 := by
  linarith only [ha,hn,mul_le_mul_of_nonneg_right h ha.le,
    mul_le_mul_of_nonneg_right hJ ha.le, hz,mul_le_mul_of_nonneg_left hz hm]

theorem half_risk {R x y : ℝ} (hx : x≤1/1024)
    (hm : 1/3≤y) (hl : y/768-x/64≤R) : 1/4096≤R := by
  linarith

theorem upper_card {J a w c u N : ℝ} (hu : 0≤u) (hu' : u≤1/8)
    (hj : 0<J) (ha : 0<a)
    (hw : (1-u)*a≤w) (hm : N≤J*a+a/2)
    (he : N≤c+w) :
    N ≤ min (((1+2*u)*J+1)*w) (c+w) := by
  apply le_min _ he
  have hh : 1 ≤ (1+2*u)*(1-u) := by nlinarith
  have hp : 0 ≤ (1+2*u)*J+1 := by positivity
  linarith only [hm,mul_le_mul_of_nonneg_left hw hp,
    mul_le_mul_of_nonneg_right hh (mul_pos hj ha).le,
    mul_le_mul_of_nonneg_right hu' ha.le,ha]

end CriticalGauge
end
#print axioms CriticalGauge.law_pos
#print axioms CriticalGauge.mass
#print axioms CriticalGauge.ratio_one
#print axioms CriticalGauge.ratio_product
#print axioms CriticalGauge.growth
#print axioms CriticalGauge.relative_price
#print axioms CriticalGauge.transfer
#print axioms CriticalGauge.shifted_count
#print axioms CriticalGauge.count_step
#print axioms CriticalGauge.law_step
#print axioms CriticalGauge.variance
#print axioms CriticalGauge.central_mass
#print axioms CriticalGauge.local_deviation
#print axioms CriticalGauge.shift_event
#print axioms CriticalGauge.slow_crossing
#print axioms CriticalGauge.fast_crossing
#print axioms CriticalGauge.even_reflection
#print axioms CriticalGauge.interval_mass
#print axioms CriticalGauge.four_segments
#print axioms CriticalGauge.conditional_pair
#print axioms CriticalGauge.common_atom
#print axioms CriticalGauge.common_loss
#print axioms CriticalGauge.billed_positions
#print axioms CriticalGauge.far_set
#print axioms CriticalGauge.no_reliable
#print axioms CriticalGauge.total_defect
#print axioms CriticalGauge.budget
#print axioms CriticalGauge.calendar
#print axioms CriticalGauge.rotate
#print axioms CriticalGauge.permute
#print axioms CriticalGauge.central_shifts
#print axioms CriticalGauge.raw_shift
#print axioms CriticalGauge.shifted_capture
#print axioms CriticalGauge.clamp_time
#print axioms CriticalGauge.risk_upper
#print axioms CriticalGauge.price_fraction
#print axioms CriticalGauge.sharp_risk
#print axioms CriticalGauge.half_price
#print axioms CriticalGauge.half_risk
#print axioms CriticalGauge.upper_card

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
namespace RegisterGauge
open Real MeasureTheory Set


/- A first evaluation either seals a final name (E) or selects
   a second appointment (Z).  The second readout is not forced
   to forget which of Z it used. -/
section Kernel
variable {I S E Z : Type*}
def action (write : S → E ⊕ Z) (early : E → ℝ) (late : Z → S → ℝ)
    (x : S) (y : Z → S) : ℝ :=
  (write x).elim early (fun z=>late z (y z))

theorem two_bits (write : S → E ⊕ Z) (early : E → ℝ) (late : Z → S → ℝ)
    (G : I → Prop) (X : I → S) (Y : I → Z → S)
    (a : Bool → S) (b : Z → Bool → S)
    (ha : ∀ i, G i → ∃ u, X i=a u)
    (hb : ∀ i, G i → ∀ z, ∃ v, Y i z=b z v) :
    ∃ C : Finset ℝ, C.card ≤ 4 ∧
      ∀ i, G i → action write early late (X i) (Y i) ∈ C := by
  classical
  let h := fun t : Bool × Bool=>action write early late (a t.1) (fun z=>b z t.2)
  refine ⟨Finset.univ.image h, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [Fintype.card_prod])
  intro i hi
  obtain ⟨u,hu⟩ := ha i hi
  rw [hu]
  apply Finset.mem_image.mpr
  cases he : write (a u) with
  | inl e =>
    refine ⟨(u,false), Finset.mem_univ _, ?_⟩
    simp [h,action,he]
  | inr z =>
    obtain ⟨v,hv⟩ := hb i hi z
    refine ⟨(u,v), Finset.mem_univ _, ?_⟩
    simp [h,action,he,hv]

theorem after_erase [Fintype E] [Fintype Z]
    (write : S → E ⊕ Z) (early : E → ℝ) (late : Z → S → ℝ)
    (G : I → Prop) (X : I → S) (Y : I → Z → S)
    (q : S) (h : ∀ i, G i → ∀ z, Y i z=q) :
    ∃ C : Finset ℝ, C.card ≤ Fintype.card E + Fintype.card Z ∧
      ∀ i, G i → action write early late (X i) (Y i) ∈ C := by
  classical
  let H := (Sum.elim early (fun z=>late z q))
  refine ⟨Finset.univ.image H,?_,?_⟩
  · exact Finset.card_image_le.trans (by simp [Fintype.card_sum])
  intro i hi
  apply Finset.mem_image.mpr
  exact ⟨write (X i), Finset.mem_univ _, by simp [H,action,funext (h i hi)]⟩

theorem future_erased {j x b T : ℕ} (t : Z→ℕ) (ht : ∀ z, T<t z)
    (h : j+x≤T) (h' : ∀ z, ¬ (j+x≤t z ∧ t z<j+x+b)) :
    ∀ z, j+x+b≤t z := by
  intro z
  specialize ht z
  specialize h' z
  omega

theorem grid_cover {S : ℕ} (v : Fin S → ℝ) (r : ℝ)
    (h : ∀ i j, i≠j → 2*r ≤ |v i-v j|)
    (C : Finset ℝ) (A : Finset (Fin S))
    (g : ∀ i ∈ A, ∃ x ∈ C, |v i-x|<r) :
    A.card ≤ C.card := by
  classical
  choose! w hw hw' using g
  apply Finset.card_le_card_of_injOn w hw
  intro i hi j hj he
  by_contra hne
  have hu := abs_lt.mp (hw' i hi)
  have hv := abs_lt.mp (hw' j hj)
  have hl := h i j hne
  apply (not_lt_of_ge hl)
  apply abs_lt.mpr
  constructor <;> linarith

theorem grid_space {S : ℕ} (r : ℝ) (h : 16*S*r ≤ 1)
    (i j : Fin S) (hi : i≠j) :
    2*r ≤ |((7:ℝ)/16 + i.val/(8*S))-((7:ℝ)/16 + j.val/(8*S))| := by
  have hs : 0<(S:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hv : (i.val:ℝ)+1≤j.val ∨ (j.val:ℝ)+1≤ i.val := by
    exact_mod_cast (show i.val+1 ≤ j.val ∨ j.val+1 ≤ i.val by omega)
  rcases hv with hv|hv
  · apply le_trans _ (neg_le_abs _)
    field_simp;linarith
  · apply le_trans _ (le_abs_self _)
    field_simp;linarith

theorem grid_score {S : ℕ} (hS : 0<S) (v : Fin S → ℝ) (r : ℝ)
    (sep : ∀ i j, i≠j → 2*r ≤ |v i-v j|)
    (C : Finset ℝ) (score : Fin S → ℝ)
    (h : ∀ i, score i ≤ 1)
    (h' : ∀ i, 0<score i → ∃ x ∈ C, |v i-x|<r) :
    (∑ i, score i) / S ≤ C.card/(S:ℝ) := by
  classical
  let A := Finset.univ.filter (fun i=>0<score i)
  have hc := grid_cover v r sep C A (fun i hi=>h' i (Finset.mem_filter.mp hi).2)
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ i, if 0<score i then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split <;> [exact h i; linarith]
    _ = A.card := by simp [A]
    _ ≤ _ := by exact_mod_cast hc
end Kernel

def band (j : ℕ) (x : Option ℕ) (a b : ℕ) : ℝ :=
  match x with
  | none => 0
  | some t => if j+a≤t ∧ t<j+a+b then 1 else 0

theorem band_nonneg (j : ℕ) (x : Option ℕ) (a b : ℕ) :
    0≤band j x a b := by
  cases x <;> simp [band]
  split <;> simp

theorem band_count (N a b : ℕ) (x : Option ℕ) :
    ∑ j ∈ Finset.range N, band j x a b ≤ b := by
  cases x with
  | none => simp [band]
  | some t =>
    let H := (Finset.range N).filter (fun j=> j+a≤t ∧ t<j+a+b)
    have h : H.card≤(Finset.range b).card := by
      apply Finset.card_le_card_of_injOn (fun j=>t-(j+a))
      · intro j hj
        have hx := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_coe,Finset.mem_range]
        omega
      · intro i hi j hj eq
        have h₁ := (Finset.mem_filter.mp hi).2
        have h₂ := (Finset.mem_filter.mp hj).2
        dsimp at eq
        omega
    rw [Finset.card_range] at h
    simp only [band,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h


/- band_count above is reused from TimingGauge. Schedule FIRST is absent
   from the strict charge, even though its data actually choose the label. -/
def appointments {Z : Type*} [Fintype Z] (x b j : ℕ) (first : Option ℕ)
    (later : Z→ℕ) : ℝ :=
  band j first x b + ∑ z,band j (some (later z)) x b

theorem appointment_fee {Z : Type*} [Fintype Z] (x b N : ℕ) (first : Option ℕ)
    (later : Z→ℕ) :
    ∑ j ∈ Finset.range N, appointments x b j first later ≤
       ((Fintype.card Z:ℝ)+(if first.isSome then (1:ℝ) else 0))*b := by
  unfold appointments
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun z (_ : z∈Finset.univ)=>band_count N x b (some (later z)))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  cases first with
  | none => simpa [band] using h
  | some t =>
    simp only [Option.isSome_some,↓reduceIte]
    linarith only [h,band_count N x b (some t)]

theorem random_fee {Ω : Type*} [Fintype Ω] (N : ℕ) (p : Ω→ℝ) (hp : ∀ i,0≤p i)
    (hn : ∑ i,p i=1) (cost : Ω→ℕ→ℝ)
    {B E v : ℝ}
    (h : ∀ i, ∑ j ∈ Finset.range N, cost i j≤B)
    (h' : ∀ j<N, v≤E+∑ i,p i*cost i j) :
    N*(v-E) ≤ B := by
  have h₁ := Finset.sum_le_sum (s:=Finset.range N) (fun j hj=>
    show v-E≤∑ i,p i*cost i j from by linarith only [h' j (Finset.mem_range.mp hj)])
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_comm] at h₁
  refine h₁.trans ((Finset.sum_le_sum (fun i _=>
    show ∑ j ∈ Finset.range N,p i*cost i j ≤ p i*B from by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h i) (hp i))).trans ?_)
  rw [←Finset.sum_mul,hn,one_mul]

theorem mean_tail {K D f : ℝ} (hK : 0<K) (hD : 0<D)
    (h : (D/K)^2*f ≤ 1/(8*K^2)) :
    f ≤ 1/(8*D^2) := by
  field_simp at h ⊢
  linarith only [h]

theorem sparse_fee {K D M S : ℝ} (hD : 0<D) (hS : 0<S)
    (hu : M ≤ K/(8*D^2)+2) (h : 192*D^2≤K) (hl : K≤32*D*S) :
    (M+4)/S ≤ 5/D := by
  field_simp at hu ⊢
  apply le_of_mul_le_mul_left _ hD
  linarith only [hu,h,hl]

theorem early_fee {K e a d η : ℝ} (hk : 2048≤K) (ha : 0<a)
    (hd : 64*d ≤ a) (hη : η≤1/32)
    (h : (3*a/2)*(1-1/32-((e+4)/(K/32)+η)) ≤ a+4*d) :
    K/256 ≤ e := by
  have hk' : 0<K := by linarith
  have hf : 1/5≤(e+4)/(K/32) := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [h,hd,mul_le_mul_of_nonneg_left hη ha.le,ha]
  field_simp at hf
  linarith only [hk,hf]


def clip (l b v : ℕ) := max l (min (b-1) v)

theorem proxy {T j v d l b : ℕ} (hl : l≤j) (hj : j<b)
    (h : T≤j+v+d) (h' : j+v≤T+d) :
    l≤clip l b (T-v) ∧ clip l b (T-v)<b ∧
    clip l b (T-v)≤j+d ∧ j≤clip l b (T-v)+d := by
  unfold clip
  omega

theorem compare_proxy {T j t a d w N : ℕ} (hw : w+8*d=a)
    (ht : T+1+2*d=t+a) (hj : w≤j) (hn : j<N)
    (h : j+t≤T+d) (h' : T<j+t+2*d) :
    w≤clip w N (a-2*d) ∧ clip w N (a-2*d)<N ∧
    clip w N (a-2*d)≤j+2*d ∧ j≤clip w N (a-2*d)+2*d := by
  unfold clip
  omega

theorem slot_capture {u j t a d w s : ℕ}
    (hw : w+8*d=a) (hl : j<u+2*d) (hr : u≤j+w+2*d)
    (hs : s+1=u+t+4*d) :
    j+t+2*d≤s ∧ s+2*d<j+t+a := by
  omega

theorem strict_split {N c M w : ℕ} (hn : c<N) (hc : w≤c) (h : N≤c+w)
    (hm : N≤M*w) :
    0<N-w ∧ N-w≤c ∧ N-w≤(M-1)*w ∧ N≤N-w+w := by
  rw [Nat.sub_mul,one_mul]
  omega

theorem forward_slots {y P M w : ℕ} (hy : y<P) (hw : 0<w) (hm : P≤M*w) :
    y/w<M ∧
    y<min P (y/w*w+w) ∧
    min P (y/w*w+w)≤y+w ∧
    min P w≤min P (y/w*w+w) := by
  have hv := Nat.div_mul_le_self y w
  have hh := Nat.lt_div_mul_add (a:=y) hw
  exact ⟨(Nat.div_lt_iff_lt_mul hw).mpr (by omega), by omega⟩

theorem strict_active {P u N t a w d T s j : ℕ}
    (hw : w+8*d=a) (hT : T+1=P) (hP : P+9*d≤t+a) (hn : P≤N)
    (h : min P w≤u) (h' : u≤P)
    (hl : j<u+2*d) (hr : u≤j+w+2*d) (hs : s+1=u+t+4*d)
    (ht : 0<t) (hd : 64*d≤a) (hdp : 0<d) :
    T<s ∧ s<N+t+3*a/8 ∧ j+t+2*d≤s ∧ s+2*d<j+t+a := by
  have := slot_capture hw hl hr hs
  /- the deadline estimate additionally needs 4*d ≤ 3*a/8 -/
  omega

theorem strict_first {P t a w d T j : ℕ}
    (hw : w+8*d=a) (hT : T+1=P) (hP : P+9*d≤t+a)
    (hj : j<P) (h : j+t≤T+d) :
    j<min P w := by
  omega

theorem backwards_slots {N M y w : ℕ} (hy : y<N) (hl : w≤y)
    (hw : 0<w) (hm : N≤(M+1)*w) :
    (N-1-y)/w<M ∧
    y<N-(N-1-y)/w*w ∧
    N-(N-1-y)/w*w≤y+w ∧
    (N≤y+w → (N-1-y)/w=0) := by
  have hv := Nat.div_mul_le_self (N-1-y) w
  have hh := Nat.lt_div_mul_add (a:=N-1-y) hw
  rw [Nat.succ_mul] at hm
  refine ⟨(Nat.div_lt_iff_lt_mul hw).mpr (by omega), ?_, ?_, ?_⟩
  · omega
  · omega
  · intro h
    exact Nat.div_eq_of_lt (by omega)

theorem early_action {T j t a w d : ℕ}
    (hw : w+8*d=a) (hT : T+1+2*d=t+a) (hj : j<w) :
    j+t+2*d ≤ T ∧ T+2*d<j+t+a := by
  omega

theorem dormant {N T t a w d j : ℕ} (hn : N+9*d≤t+a+w)
    (hT : T+1+2*d=t+a) (hj : T<j) :
    N≤j+w := by
  omega

theorem early_slot {N T u j t a w d s : ℕ}
    (hw : w+8*d=a) (hT : T+1+2*d=t+a) (hj : w≤j) (hn : j<N)
    (hu : u≤N) (hd : 64*d≤a)
    (hl : j<u+2*d) (hr : u≤j+w+2*d)
    (hs : s+1=u+t+4*d) :
    T<max (T+1) s ∧ max (T+1) s<N+t+3*a/8 ∧
    j+t+2*d≤max (T+1) s ∧ max (T+1) s+2*d<j+t+a := by
  have := slot_capture hw hl hr hs
  omega


theorem density_floor {x : ℝ} (hx : x^2≤1/25) :
    (1:ℝ)/3 ≤ ((97:ℝ)/100)*exp (-(x^2)/2)/sqrt (2*π) := by
  have hp : sqrt (2*π)≤283/100 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith only [Real.pi_le_four]
  rw [le_div_iff₀ (by positivity)]
  linarith only [hp,hx,add_one_le_exp (-(x^2)/2)]

theorem cosine_floor {x : ℝ} (hc : 0≤cos x) (hs : (sin x)^2≤1/25) :
    (97:ℝ)/100 ≤ cos x := by
  nlinarith only [hc,hs,sin_sq_add_cos_sq x]

theorem merge_error (x y r : ℝ) (h : |y|≤r/2) :
    (x+y)^2 ≤ 3/2*x^2+3/4*r^2 := by
  have hh := abs_le.mp h
  nlinarith only [sq_nonneg (x-2*y),mul_nonneg
    (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hh.1)]

theorem merged_risk {K : ℝ} (hk : 2≤K) :
    9*((3/2*(1+24/63)+3/4)*(1/(16*K))^2 + 1/(64*K^6)) ≤ 1/(8*K^2) := by
  have hp : 0<K := by linarith
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hk 4
  field_simp
  linarith only [h]

theorem prefix_floor {a b d u : ℝ} (hd : 0≤d) (hu : 0≤u)
    (hu' : u≤1) (ha : 8*d≤u*a) (hb : 2*a≤b) (r : ℕ) :
    (1-u)*min (r*a) (b+a) ≤ min (r*(a-8*d)) (b-9*d+(a-8*d)) := by
  have hb' : 16*d≤u*b := by linarith only [ha,mul_le_mul_of_nonneg_left hb hu]
  have h₁ := min_le_left (r*a) (b+a)
  have h₂ := min_le_right (r*a) (b+a)
  apply le_min
  · linarith only [mul_le_mul_of_nonneg_left h₁ (show 0≤1-u by linarith),
        mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) r)]
  · linarith only [mul_le_mul_of_nonneg_left h₂ (show 0≤1-u by linarith),
        hb',ha,hd]

theorem upper_ratio {F N u z : ℝ} (h : N*(1-z)≤(1+u)*F)
    (hn : 0≤N) (hf : 0≤F) (hu : 0≤u) (hu' : u≤1/4) (hz : z≤u) :
    N ≤ (1+3*u)*F := by
  apply le_of_mul_le_mul_right _ (show 0<1-u by linarith)
  have he : 1+u≤(1+3*u)*(1-u) := by nlinarith
  linarith only [h,mul_le_mul_of_nonneg_left hz hn,mul_le_mul_of_nonneg_right he hf]


/- A common complete-parity vector has already been fixed.  The index I
   may simultaneously contain parameters and all residual noise words.
   Bill includes FIRST in the early-seal experiment and excludes it
   in the strict experiment (and when pricing the early alphabet). -/
theorem outside_menu {I S E Z : Type*} [Fintype E] [Fintype Z]
    (write : S → E ⊕ Z) (early : E → ℝ) (late : Z → S → ℝ)
    (G : I → Prop) (X : I → S) (Y : I → Z → S)
    (j x b T : ℕ) (t : Z→ℕ) (ht : ∀ z, T<t z)
    (bill : Bool)
    (miss : ∀ z, ¬ (j+x≤t z ∧ t z<j+x+b))
    (hf : bill=true → ¬ (j+x≤T ∧ T<j+x+b))
    (a : Bool → S) (c : Z → Bool → S) (q : S)
    (ha : ¬(j+x≤T ∧ T<j+x+b) → ∀ i, G i → ∃ u, X i=a u)
    (hc : ∀ i, G i → ∀ z, ∃ v, Y i z=c z v)
    (hq : ∀ i, G i → ∀ z, j+x+b≤t z → Y i z=q) :
    ∃ C : Finset ℝ,
      C.card ≤ (if bill then 4 else max 4 (Fintype.card E + Fintype.card Z)) ∧
      ∀ i, G i → action write early late (X i) (Y i) ∈ C := by
  by_cases hb : j+x≤T ∧ T<j+x+b
  · have no : bill=false := by cases bill <;> simp_all
    have erased := future_erased t ht hb.1 miss
    obtain ⟨C,hC,hC'⟩ :=
      after_erase write early late G X Y q (fun i hi z=>hq i hi z (erased z))
    exact ⟨C, by simp [no];omega, hC'⟩
  · obtain ⟨C,hC,hC'⟩ := two_bits write early late G X Y a c (ha hb) hc
    exact ⟨C,by split <;> omega,hC'⟩

theorem early_attains {a b d : ℝ} (ha : 0<a) (hb : 2*a≤b)
    (hd : 64*d≤a) :
    3*a/2 ≤ min (2*(a-8*d)) (b-9*d+(a-8*d)) := by
  apply le_min <;> linarith


theorem integer_break {H u : ℝ} (h : 16<H) (hu : u≤1/8) :
    (1+3*u)*(H/2+1)< 3*H/4+3/8 ∧
    3*H/4+3/8≤(1-u)*H := by
  have hh := mul_le_mul_of_nonneg_right hu (show 0≤H by linarith)
  constructor <;> linarith only [h,hh,hu]

theorem integer_budget {D q : ℕ} (hd : D=2^q) (hq : 2*q+3≤D) :
    (2:ℕ)^(D-(2*q+3)) * (8*D^2) = 2^D := by
  conv_lhs =>
    rhs
    rw [hd,←pow_mul,show (8:ℕ)=2^3 by norm_num,←pow_add, Nat.mul_comm q 2,
        Nat.add_comm 3]
  rw [←pow_add,Nat.sub_add_cancel hq]

end RegisterGauge
end
#print axioms RegisterGauge.two_bits
#print axioms RegisterGauge.after_erase
#print axioms RegisterGauge.future_erased
#print axioms RegisterGauge.grid_cover
#print axioms RegisterGauge.grid_space
#print axioms RegisterGauge.grid_score
#print axioms RegisterGauge.band_nonneg
#print axioms RegisterGauge.band_count
#print axioms RegisterGauge.appointment_fee
#print axioms RegisterGauge.random_fee
#print axioms RegisterGauge.mean_tail
#print axioms RegisterGauge.sparse_fee
#print axioms RegisterGauge.early_fee
#print axioms RegisterGauge.proxy
#print axioms RegisterGauge.compare_proxy
#print axioms RegisterGauge.slot_capture
#print axioms RegisterGauge.strict_split
#print axioms RegisterGauge.forward_slots
#print axioms RegisterGauge.strict_active
#print axioms RegisterGauge.strict_first
#print axioms RegisterGauge.backwards_slots
#print axioms RegisterGauge.early_action
#print axioms RegisterGauge.dormant
#print axioms RegisterGauge.early_slot
#print axioms RegisterGauge.density_floor
#print axioms RegisterGauge.cosine_floor
#print axioms RegisterGauge.merge_error
#print axioms RegisterGauge.merged_risk
#print axioms RegisterGauge.prefix_floor
#print axioms RegisterGauge.upper_ratio
#print axioms RegisterGauge.outside_menu
#print axioms RegisterGauge.early_attains
#print axioms RegisterGauge.integer_break
#print axioms RegisterGauge.integer_budget

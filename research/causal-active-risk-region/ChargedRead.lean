import RowDual

/-!
A j-stage blind prefix followed by a convex set B of attainable
post-measurement hit vectors. Avoid fractional powers by testing x,
where the required reliability is x^(j+1). The support test is exact.
-/
open Finset
noncomputable section
namespace ChargedRead

variable {I : Type*} [Fintype I]

theorem tangent (j : ℕ) {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    ((j:ℝ)+1) * u^j * x ≤ j * u^(j+1) + x^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_left ih hx
    have h' := mul_nonneg (mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity)
      (pow_nonneg hu j)) (sq_nonneg (x-u))
    rw [Nat.cast_succ]
    simp only [pow_succ] at h ⊢
    linarith

def Faces (j : ℕ) (p b z : ℝ) : Prop :=
  ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
    ((j:ℝ)+1)*c^j*d*z ≤ j*c^(j+1)*p + d^(j+1)*b

theorem faces_iff (j : ℕ) {p b z : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    Faces j p b z ↔ z^(j+1) ≤ p^j*b := by
  by_cases hj : j = 0
  · subst j
    constructor
    · intro h
      simpa using (h 1 1 zero_le_one zero_le_one)
    · intro h c d _ hd
      simp only [zero_add,pow_one,pow_zero,one_mul] at h
      simpa using mul_le_mul_of_nonneg_left h hd
  rcases hp.eq_or_lt with h|h
  · subst p
    rw [zero_pow hj,zero_mul]
    constructor
    · intro he
      rcases hz.eq_or_lt with h|h
      · simp [← h]
      let c := 1 + b/z
      have hc : 1 ≤ c := le_add_of_nonneg_right (div_nonneg hb hz)
      have h' := he c 1 (zero_le_one.trans hc) zero_le_one
      have heq : c * z = z+b := by unfold c; rw [add_mul,one_mul,div_mul_cancel₀ _ h.ne']
      have hpow : c ≤ c^j := le_self_pow₀ hc hj
      have hbound := mul_le_mul_of_nonneg_right hpow hz
      have hnon := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hc) j) hz)
      rw [mul_one, mul_zero, zero_add, one_pow, one_mul] at h'
      linarith
    · intro h c d _ hd
      have he : z = 0 := (hz.eq_or_lt.resolve_right fun t => (pow_pos t _).not_ge h).symm
      rw [he,mul_zero,mul_zero,zero_add]
      exact mul_nonneg (pow_nonneg hd _) hb
  constructor
  · intro he
    have h' := he z p hz hp
    apply le_of_mul_le_mul_left _ h
    rw [pow_succ] at h' ⊢
    rw [pow_succ] at h'
    linarith
  · intro h' c d hc hd
    have hu := tangent j (mul_nonneg hc hp) (mul_nonneg hd hz)
    have hx := mul_le_mul_of_nonneg_left h' (pow_nonneg hd (j+1))
    rw [mul_pow, mul_pow, mul_pow, pow_succ p] at hu
    apply le_of_mul_le_mul_left _ (pow_pos h j)
    linarith

def SubLaw (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1

def region (j : ℕ) (B : Set (I → ℝ)) : Set (I → ℝ) :=
  {z | ∃ p, SubLaw p ∧ ∃ b ∈ B, ∀ i, Faces j (p i) (b i) (z i)}

theorem region_convex (j : ℕ) {B : Set (I → ℝ)} (hB : Convex ℝ B) :
    Convex ℝ (region j B) := by
  rintro x ⟨p,hp,b,hb,hx⟩ y ⟨q,hq,c,hc,hy⟩ s t hs ht he
  refine ⟨s • p + t • q, ⟨fun i => add_nonneg (mul_nonneg hs (hp.1 i))
    (mul_nonneg ht (hq.1 i)), ?_⟩,_,hB hb hc hs ht he,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
    nlinarith [hp.2,hq.2]
  · intro i u v hu hv
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hx i u v hu hv) hs,
      mul_le_mul_of_nonneg_left (hy i u v hu hv) ht]

theorem sublaw_compact : IsCompact {p : I → ℝ | SubLaw p} := by
  have he : {p : I → ℝ | SubLaw p} =
      Set.Icc 0 1 ∩ {p : I → ℝ | ∑ i, p i ≤ 1} := by
    ext p
    constructor
    · rintro ⟨hp,hu⟩
      exact ⟨⟨hp, fun i => (single_le_sum (f:=p) (fun a _ => hp a)
        (mem_univ i)).trans hu⟩,hu⟩
    · rintro ⟨⟨h,-⟩,hu⟩
      exact ⟨h,hu⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_le
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem region_closed (j : ℕ) {B : Set (I → ℝ)} (hB : IsCompact B) :
    IsClosed (region j B) := by
  let S := {p : I → ℝ | SubLaw p}
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp sublaw_compact
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let F : Set ((S × B) × (I → ℝ)) :=
    ⋂ i, ⋂ c : ℝ, ⋂ d : ℝ, ⋂ (_ : 0 ≤ c), ⋂ (_ : 0 ≤ d),
       {z : (S × B) × (I → ℝ) |
         ((j:ℝ)+1)*c^j*d*z.2 i ≤ j*c^(j+1)*z.1.1.1 i + d^(j+1)*z.1.2.1 i}
  have hc : IsClosed F := by
    refine isClosed_iInter fun i => isClosed_iInter fun c => isClosed_iInter fun d =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ ?_
    · exact continuous_const.mul ((continuous_apply i).comp continuous_snd)
    · exact (continuous_const.mul ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).add
        (continuous_const.mul ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  have he : region j B = Prod.snd '' F := by
    ext z
    constructor
    · rintro ⟨p,hp,b,hb,h⟩
      refine ⟨((⟨p,hp⟩,⟨b,hb⟩),z),?_,rfl⟩
      simpa only [F,Set.mem_iInter,Set.mem_ofPred_eq,Faces] using h
    · rintro ⟨⟨⟨p,b⟩,y⟩,hf,rfl⟩
      refine ⟨p.1,p.2,b.1,b.2,?_⟩
      simpa only [F,Set.mem_iInter,Set.mem_ofPred_eq,Faces] using hf
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ hc
theorem faces_upper (j : ℕ) {p b x w : I → ℝ} (hp : SubLaw p)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 < w i)
    (h : ∀ i, Faces j (p i) (b i) (x i)) :
    (∑ i, w i * x i)^(j+1) ≤ ∑ i, (w i)^(j+1) * b i := by
  let t := ∑ i, w i * x i
  have ht : 0 ≤ t := sum_nonneg fun i _ => mul_nonneg (hw i).le (hx i)
  have h' (i : I) : ((j:ℝ)+1)*t^j*(w i*x i) ≤
      j*t^(j+1)*p i + w i^(j+1)*b i := by
    rw [← mul_assoc]
    exact h i t (w i) ht (hw i).le
  have he := sum_le_sum (s:=univ) fun i _ => h' i
  rw [← mul_sum,sum_add_distrib,← mul_sum] at he
  have hu := mul_le_mul_of_nonneg_left hp.2
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (pow_nonneg ht (j+1)))
  change t^(j+1) ≤ _
  change ((j:ℝ)+1)*t^j*t ≤ _ at he
  rw [pow_succ] at hu he ⊢
  linarith

theorem faces_lower (j : ℕ) {b x w : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 < w i)
    (h : (∑ i, w i * x i)^(j+1) ≤ ∑ i, (w i)^(j+1) * b i) :
    ∃ z p : I → ℝ, SubLaw p ∧ (∀ i, Faces j (p i) (b i) (z i)) ∧
      (∑ i, w i * x i ≤ ∑ i, w i * z i) := by
  let t := ∑ i, w i * x i
  let v := ∑ i, w i^(j+1)*b i
  have ht : 0 ≤ t := sum_nonneg fun i _ => mul_nonneg (hw i).le (hx i)
  rcases ht.eq_or_lt with he|ht'
  · refine ⟨fun _ => 0, fun _ => 0, ⟨fun _ => le_rfl,by simp⟩,?_,?_⟩
    · intro i c d _ hd
      rw [mul_zero,mul_zero,zero_add]
      exact mul_nonneg (pow_nonneg hd _) (hb i)
    · simp only [mul_zero,sum_const_zero]
      exact he.ge
  have hv : 0 < v := (pow_pos ht' _).trans_le h
  let p := fun i => w i^(j+1)*b i/v
  let z := fun i => t * w i^j*b i/v
  have hp (i : I) : 0 ≤ p i := div_nonneg (mul_nonneg (pow_nonneg (hw i).le _) (hb i)) hv.le
  have hz (i : I) : 0 ≤ z i := div_nonneg (mul_nonneg
    (mul_nonneg ht (pow_nonneg (hw i).le _)) (hb i)) hv.le
  have hm : ∑ i, p i = 1 := by
    unfold p
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hv.ne'
  refine ⟨z,p,⟨hp,hm.le⟩,fun i => (faces_iff j (hp i) (hb i) (hz i)).mpr ?_, ?_⟩
  · unfold z p
    have h0 := mul_le_mul_of_nonneg_right h
      (mul_nonneg (pow_nonneg (pow_nonneg (hw i).le j) (j+1)) (pow_nonneg (hb i) (j+1)))
    change t^(j+1)*_ ≤ v*_ at h0
    rw [div_pow, div_pow, div_mul_eq_mul_div, pow_succ v]
    rw [← mul_div_mul_right _ (v^j) hv.ne']
    rw [div_le_div_iff_of_pos_right (mul_pos (pow_pos hv _) hv)]
    ring_nf at h0 ⊢
    exact h0
  · have he : ∑ i, w i*z i = t := by
      calc
        _ = ∑ i, t*p i := by
          refine sum_congr rfl fun i _ => ?_
          unfold z p
          rw [pow_succ]
          ring
        _ = _ := by rw [←mul_sum,hm,mul_one]
    exact he.ge

/-- Exact power-support description. The post-read region B is fixed
before the weights are selected, e.g. after fixing a short latch dictionary. -/
theorem read_region (j : ℕ) {B : Set (I → ℝ)} (hc : Convex ℝ B)
    (ht : IsCompact B) (hb : ∀ b ∈ B, ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∃ p, SubLaw p ∧ ∃ b ∈ B, ∀ i, x i^(j+1) ≤ p i^j*b i) ↔
      ∀ w : I → ℝ, (∀ i, 0 < w i) → ∃ b ∈ B,
      (∑ i, w i * x i)^(j+1) ≤ ∑ i, w i^(j+1)*b i := by
  constructor
  · rintro ⟨p,hp,b,hb',he⟩ w hw
    exact ⟨b,hb',faces_upper j hp hx hw
      (fun i => (faces_iff j (hp.1 i) (hb b hb' i).1 (hx i)).mpr (he i))⟩
  intro h
  have hd : ∀ z ∈ region j B, ∀ y, y ≤ z → y ∈ region j B := by
    rintro z ⟨p,hp,b,hb',he⟩ y hy
    refine ⟨p,hp,b,hb',fun i c d hc' hd' => ?_⟩
    exact (mul_le_mul_of_nonneg_left (hy i) (by positivity)).trans (he i c d hc' hd')
  have hu : ∀ z ∈ region j B, z ≤ (fun _ => 1) := by
    rintro z ⟨p,hp,b,hb',he⟩ i
    have h1 := he i 1 1 zero_le_one zero_le_one
    rw [one_pow,one_pow,mul_one,mul_one,mul_one,one_mul] at h1
    have h2 : p i ≤ 1 := (single_le_sum (f:=p) (fun u _ => hp.1 u) (mem_univ i)).trans hp.2
    apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
    nlinarith [(hb b hb' i).2]
  have hy : x ∈ closure (region j B) := by
    refine SoftAudit.positive_support _ (region_convex j hc) hd _ hu x ?_
    intro w hw
    obtain ⟨b,hb',he⟩ := h w hw
    obtain ⟨z,p,hp,hz,hwz⟩ := faces_lower j (fun i => (hb b hb' i).1) hx hw he
    exact ⟨z,⟨p,hp,b,hb',hz⟩,hwz⟩
  rw [(region_closed j ht).closure_eq] at hy
  obtain ⟨p,hp,b,hb',he⟩ := hy
  exact ⟨p,hp,b,hb',fun i => (faces_iff j (hp.1 i) (hb b hb' i).1 (hx i)).mp (he i)⟩

#print axioms tangent
#print axioms faces_iff
#print axioms region_convex
#print axioms sublaw_compact
#print axioms region_closed
#print axioms faces_upper
#print axioms faces_lower
#print axioms read_region
end ChargedRead

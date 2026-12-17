import TwoAdaptiveDepth

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section CueBits

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {c u : Cue k}

def adaptiveSum (q : Action) (r : ℕ) (online : Bool) (c : Cue k) :=
  ∑ i : Fin (r+1),adaptive q c online i.val

def adaptiveBits (g : Fin d → Action) (r : ℕ) (online : Bool) (c : Cue k) :=
  ∑ j,adaptiveSum (g j) r online c

def bright (g : Fin d → Action) := ∃ j,g j=unitGain

theorem keep_deficit {D : Type} [Fintype D] (a b : D → ℕ) (j : D) (z : ℕ)
    (h : ∀ i,a i≤b i) (hj : a j+z≤b j) :
    (∑ i,a i)+z≤∑ i,b i := by
  classical
  have hu (i : D) : a i+(if i=j then z else 0)≤b i := by
    by_cases he : i=j
    · simpa [he] using hj
    simpa [he] using h i
  simpa [Finset.sum_add_distrib] using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i))

theorem adaptive_le (q : Action) (r : ℕ) (online : Bool) (c : Cue k) :
    adaptiveSum q r online c≤depthSum r online (signalDepth q (k+8)) :=
  Finset.sum_le_sum (fun _ _ => min_le_left _ _)

theorem adaptive_unit (r : ℕ) (online : Bool) (c : Cue k) :
    adaptiveSum unitGain r online c+(k-cueDepth c/2)≤depthSum r online (signalDepth unitGain (k+8)) := by
  apply keep_deficit _ _ (0 : Fin (r+1)) _ (fun _ => min_le_left _ _)
  simp only [Fin.val_zero,keep_now,depth_full,cueLevel]
  have hh := cue_limit c
  omega

theorem saved_bits (hg : bright g) (r : ℕ) (online : Bool) (c : Cue k) :
    adaptiveBits g r online c+k≤bankBits g r online (k+8)+cueDepth c/2 := by
  obtain ⟨j,hj⟩ := hg
  have he : adaptiveBits g r online c+(k-cueDepth c/2)≤bankBits g r online (k+8) := by
    apply keep_deficit _ _ j _ (fun i => adaptive_le (g i) r online c)
    rw [hj]
    exact adaptive_unit _ _ _
  omega

theorem saved_keys (hg : bright g) (c : Cue k) :
    presentBits g (cueLevel c)+k≤presentBits g (k+8)+cueDepth c/2 := by
  obtain ⟨j,hj⟩ := hg
  have he : presentBits g (cueLevel c)+(k-cueDepth c/2)≤presentBits g (k+8) := by
    apply keep_deficit _ _ j _ (fun i => gain_mono (g i) (level_limit c))
    rw [hj,depth_full,depth_full,cueLevel]
    have hh := cue_limit c
    omega
  omega

theorem slot_card (g : Fin d → Action) (r : ℕ) (online : Bool) (c : Cue k) :
    Fintype.card (CueSlots g r online c)=2^adaptiveBits g r online c := by
  simp only [CueSlots,Fintype.card_pi,adaptiveBits,adaptiveSum,Bin,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

end CueBits

section DepthCount

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {c u : Cue k}

def totalLevels (k : ℕ) :=
  ∑ i : Fin (2*k+1), (2*k-i.val+1)*2^(i.val/2)

theorem total_rec (k : ℕ) : totalLevels (k+1)=2*totalLevels k+4*k+5 := by
  unfold totalLevels
  rw [show 2*(k+1)=2*k+2 by omega,Fin.sum_univ_succ,Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,Fin.val_succ]
  have he : (∑ i : Fin (2*k+1), (2*k+2-(i.val+1+1)+1)*2^((i.val+1+1)/2))=
      ∑ i : Fin (2*k+1),2*((2*k-i.val+1)*2^(i.val/2)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show 2*k+2-(i.val+1+1)=2*k-i.val by omega,
      show (i.val+1+1)/2=i.val/2+1 by omega,pow_succ]
    ring
  rw [he]
  norm_num
  omega

theorem total_weighted (k : ℕ) : totalLevels k+4*k+9=10*2^k := by
  induction k with
  | zero => norm_num [totalLevels]
  | succ k ih =>
    rw [total_rec,pow_succ]
    omega

theorem cue_count (k : ℕ) :
    (∑ c : Cue k,2^(cueDepth c/2))≤90*2^k := by
  have he : (∑ c : Cue k,2^(cueDepth c/2))=9*totalLevels k := by
    rw [Fintype.sum_sigma,totalLevels,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [cueDepth,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_option,Fintype.card_bool,smul_eq_mul]
    ring
  rw [he]
  have hh := total_weighted k
  omega

theorem cue_estimate (U : ℕ) (A : Cue k → ℕ)
    (h : ∀ c,A c+k≤U+cueDepth c/2) : (∑ c,2^(A c))≤90*2^U := by
  apply le_of_mul_le_mul_left _ (show (0:ℕ)<2^k by positivity)
  rw [Finset.mul_sum,mul_comm (90:ℕ),←mul_assoc,mul_comm (2^k),mul_assoc,mul_comm (2^k) 90]
  apply le_trans _ (Nat.mul_le_mul_left _ (cue_count k))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [mul_comm,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (h c)

end DepthCount

section ContactLaw

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {M K L : Type} {B : BallTables (Option (Fin d)) M K L}
variable {f : List (BankBits d r) → M} {E e : ℝ}

theorem before_estimate (hg : bright g) (r : ℕ) (online : Bool) (k : ℕ) :
    Fintype.card (CueBefore g r online k)≤184320*2^bankBits g r online (k+8) := by
  unfold CueBefore
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,RateGrid,Bin,Fintype.card_fin,slot_card]
  rw [←Finset.mul_sum,show (184320:ℕ)=2^11*90 by norm_num,mul_assoc]
  exact Nat.mul_le_mul_left _ (cue_estimate _ _ (saved_bits hg r online))

theorem keys_estimate (hg : bright g) (k : ℕ) :
    Fintype.card (CueKeys g k)≤184320*(2*2^presentBits g (k+8)) := by
  unfold CueKeys
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,RateGrid,Bin,Fintype.card_fin,present_card,Fintype.card_bool]
  rw [←Finset.mul_sum,←Finset.mul_sum,show (184320:ℕ)=2^11*90 by norm_num,mul_assoc,
    mul_left_comm (90:ℕ)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cue_estimate _ _ (saved_keys hg)))

theorem ends_card : Fintype.card CueEnds=6 := by norm_num [CueEnds]

theorem full_bright (hd : 0<d) : bright (fun _ : Fin d => unitGain) :=
  ⟨⟨0,hd⟩,rfl⟩

theorem contact_sizes (hg : bright g) (r : ℕ) (online : Bool) (k : ℕ) :
    Fintype.card (CueBefore g r online k)≤184320*2^bankBits g r online (k+8) ∧
    Fintype.card (CueKeys g k)≤184320*(2*2^presentBits g (k+8)) ∧
    Fintype.card CueEnds=6 ∧
    codedAt online (starWorld g r) (CueBefore g r online k) (CueKeys g k) CueEnds
      (2*k) (levelBill+122*pix k^2) :=
  ⟨before_estimate hg _ _ _,keys_estimate hg _,ends_card,contact_coded _ _ _ _⟩

theorem no_finite_keys [Fintype M] [Fintype K] [Fintype L] (hg : bright g)
    (hl : Fintype.card L≤6) :
    ¬fogFits online (starWorld g r) M K L levelBill := by
  intro h
  obtain ⟨i,hi⟩ := hg
  let a := Fintype.card K
  have hu : a≤presentBits g a := by
    have hh := Finset.single_le_sum (f:=fun j => signalDepth (g j) a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hi,depth_full] at hh
    exact hh
  have hh : fogFits online (starWorld g r) M K L (levelBill+bankTol d a^2) := by
    obtain ⟨f,P,hf,hp⟩ := h
    exact ⟨f,P,hf,fun w => (hp w).trans (le_add_of_nonneg_right (sq_nonneg _))⟩
  have hc : 2*2^presentBits g a≤a := (contact_necessary hl hh).2
  have hb : a<2^presentBits g a :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) hu)
  omega

theorem contact_approach (g : Fin d → Action) (r : ℕ) (online : Bool) (he : 0<e) :
    ∃ k : ℕ, fogFits online (starWorld g r) (CueBefore g r online k) (CueKeys g k)
      CueEnds (levelBill+e) := by
  obtain ⟨k,hk⟩ := pick_depth (show 0<e/2 by positivity)
  obtain ⟨f,P,hf,hp⟩ := contact_sufficient g r online k
  exact ⟨k,f,P,hf,fun w => by
    linarith only [hp w,hk,mul_le_of_le_one_left (pix_pos k).le (pix_zero k)]⟩

end ContactLaw

section SingleBudget

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {M K L : Type} {B : BallTables (Option (Fin d)) M K L}
variable {f : List (BankBits d r) → M} {E e : ℝ}

theorem finite_left [Fintype M] [Fintype L] (hg : bright g)
    (hl : Fintype.card L≤6) : ¬fogFits online (starWorld g r) M K L levelBill := by
  rintro ⟨f,T,hf,hp⟩
  let P : VectorTables (Option (Fin d)) M (M × Bool) L :=
    ⟨T.first,Prod.mk,fun j => T.second (T.hand j.1 j.2),
      fun j => T.save (T.hand j.1 j.2),T.decode⟩
  exact no_finite_keys (K:=M × Bool) (M:=M) (online:=online) (r:=r) hg hl ⟨f,P,hf,hp⟩

theorem finite_middle [Fintype K] [Fintype L] (hg : bright g)
    (hl : Fintype.card L≤6) : ¬fogFits online (starWorld g r) M K L levelBill := by
  intro h
  have he : levelBill≤1/4 := by norm_num [levelBill,levelHalf]
  obtain ⟨f,B,_,hp⟩ := (star_canonical he).mp h
  let P : BallTables (Option (Fin d)) (Bool → K) K L := ⟨B.slot,id,B.last,B.book⟩
  apply no_finite_keys (K:=K) (M:=Bool → K) (online:=false) (r:=r) hg hl
  exact (star_canonical he).mpr ⟨fun w => B.pick (f w),P,fun ho => (Bool.false_ne_true ho).elim,hp⟩

def contactPrecision (d k : ℕ) := k+(Nat.log 2 (d+1)+11)

theorem contact_tight (d k : ℕ) :
    122*pix (contactPrecision d k)^2≤bankTol d k^2 := by
  let a := Nat.log 2 (d+1)+1
  have hh : (d:ℝ)+1≤(2:ℝ)^a := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) (d+1)).le
  have he : 16*pix (contactPrecision d k)≤bankTol d k := by
    rw [bankTol,le_div_iff₀ (by positivity)]
    have hx := pix_shift (a+10) k
    rw [show a+10+k=contactPrecision d k by unfold contactPrecision a;omega,pow_add] at hx
    linarith only [hx,mul_le_mul_of_nonneg_right hh (pix_pos (contactPrecision d k)).le]
  have ht := (sq_le_sq₀ (mul_nonneg (by norm_num) (pix_pos _).le) (bank_tol_pos d k).le).mpr he
  linarith only [ht,sq_nonneg (pix (contactPrecision d k))]

theorem contact_same_budget (hg : bright g) (r : ℕ) (online : Bool) (k : ℕ) :
    let h := contactPrecision d k
    Fintype.card (CueBefore g r online h)≤184320*2^bankBits g r online (h+8) ∧
    Fintype.card (CueKeys g h)≤184320*(2*2^presentBits g (h+8)) ∧
    Fintype.card CueEnds=6 ∧
    codedAt online (starWorld g r) (CueBefore g r online h) (CueKeys g h) CueEnds
      (2*h) (levelBill+bankTol d k^2) := by
  obtain ⟨ha,hb,hc,f,P,hf,hp,hu⟩ := contact_sizes hg r online (contactPrecision d k)
  exact ⟨ha,hb,hc,f,P,hf,hp,fun w => (hu w).trans (add_le_add le_rfl (contact_tight d k))⟩

end SingleBudget

end Feedback

#print axioms Feedback.keep_deficit
#print axioms Feedback.adaptive_le
#print axioms Feedback.adaptive_unit
#print axioms Feedback.saved_bits
#print axioms Feedback.saved_keys
#print axioms Feedback.slot_card
#print axioms Feedback.total_rec
#print axioms Feedback.total_weighted
#print axioms Feedback.cue_count
#print axioms Feedback.cue_estimate
#print axioms Feedback.before_estimate
#print axioms Feedback.keys_estimate
#print axioms Feedback.ends_card
#print axioms Feedback.full_bright
#print axioms Feedback.contact_sizes
#print axioms Feedback.no_finite_keys
#print axioms Feedback.contact_approach
#print axioms Feedback.finite_left
#print axioms Feedback.finite_middle
#print axioms Feedback.contact_tight
#print axioms Feedback.contact_same_budget

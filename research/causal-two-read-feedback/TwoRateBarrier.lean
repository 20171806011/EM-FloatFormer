import TwoContactCounts

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section SixPins

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {B : BallTables J M K L} {m n : M} {x : Action} {e E : ℝ}

def pinLoose (p q : SignPair → ℝ) (i : SignPair) :=
  (p i-levelA)^2+(q i-levelB)^2-tieTag p q i (2*levelHalf^2)

theorem pin_free (p q : SignPair → ℝ) (i : SignPair) : 0≤pinLoose p q i := by
  unfold pinLoose tieTag
  split
  · next he =>
    rw [he]
    unfold levelA levelB levelHalf
    linarith only [sq_nonneg (q i-2491/546)]
  rw [sub_zero]
  positivity

theorem released_cost (ha : rateDebit B m levelA≤levelBill+e^2)
    (hb : rateDebit B n levelB≤levelBill+e^2)
    (hc : Fintype.card (tiedSides (levelMark B m) (levelMark B n))=2) (i : SignPair) :
    pinLoose (levelMark B m) (levelMark B n) i≤8*e^2 := by
  apply (Finset.single_le_sum (f:=pinLoose (levelMark B m) (levelMark B n))
    (fun j _ => pin_free _ _ j) (Finset.mem_univ i)).trans
  unfold pinLoose
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,tie_sum,hc,debit_sum,debit_sum]
  norm_num
  unfold levelBill at ha hb
  linarith only [ha,hb]

theorem key_excludes (hm : ballWired B m) {i : SignPair} {p : ℝ} {l : L}
    (hl : B.book l=(i.1,i.2,p)) (hp : p≠levelMark B m i) (s : SignPair) :
    B.last (B.pick m s.1) s.2≠l := by
  intro he
  have hu := debit_choice hm s
  rw [he,hl] at hu
  simp only [Prod.mk.injEq] at hu
  have hs : i=s := Prod.ext hu.1 hu.2.1
  exact hp (hu.2.2.trans (congrArg _ hs.symm))

theorem active_choice [Fintype L] (hl : Fintype.card L=6)
    (hm : ballWired B m) (hn : ballWired B n)
    (hc : Fintype.card (tiedSides (levelMark B m) (levelMark B n))=2)
    {k : M} (hk : ballWired B k) (i : SignPair) :
    levelMark B k i=levelMark B m i ∨ levelMark B k i=levelMark B n i := by
  classical
  by_contra! h
  let l := B.last (B.pick k i.1) i.2
  let a (s : SignPair) : {v // v≠l} :=
    ⟨_,key_excludes hm (debit_choice hk i) h.1 s⟩
  let b (s : SignPair) : {v // v≠l} :=
    ⟨_,key_excludes hn (debit_choice hk i) h.2 s⟩
  have hh := side_count (fun v : {v // v≠l} => B.book v.val) a b
    (levelMark B m) (levelMark B n) (debit_choice hm) (debit_choice hn)
  rw [hc,Fintype.card_subtype_compl,hl] at hh
  simp at hh

theorem active_low {a b p : ℝ} (hp : 0≤e) (he : e≤1/64)
    (h : (a-levelA)^2+(b-levelB)^2≤8*e^2) (hu : p=a ∨ p=b) :
    levelHalf^2-2*e≤(p-levelMid)^2 := by
  have ha : |a-levelA|≤3*e := by
    rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith only [h,sq_nonneg (b-levelB),sq_nonneg e]
  have hb : |b-levelB|≤3*e := by
    rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith only [h,sq_nonneg (a-levelA),sq_nonneg e]
  have hx : levelHalf-3*e≤ |p-levelMid| := by
    unfold levelHalf levelMid
    unfold levelA at ha
    unfold levelB at hb
    rcases hu with hu|hu <;> rw [hu]
    · linarith only [(abs_le.mp ha).2,neg_le_abs (a-2491/546)]
    linarith only [(abs_le.mp hb).1,le_abs_self (b-2491/546)]
  unfold levelHalf at hx ⊢
  have hh := (sq_le_sq₀ (show 0≤125/546-3*e by linarith only [he]) (abs_nonneg _)).mpr hx
  rw [sq_abs] at hh
  linarith only [hh,hp,sq_nonneg e]

end SixPins

section LevelBarrier

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {B : BallTables J M K L} {m n : M} {x : Action} {e E : ℝ}

theorem debit_cross [Fintype L] (hl : Fintype.card L≤6) (hm : ballWired B m)
    (hn : ballWired B n) (he : e≤1/64) (hp : 0≤e)
    (ha : rateDebit B m levelA≤levelBill+e^2) (hb : rateDebit B n levelB≤levelBill+e^2)
    {u : M} (hu : ballWired B u) :
    levelBill-e≤rateDebit B u levelMid := by
  obtain ⟨hs,hc⟩ := locked_keys hl hm hn he hp ha hb
  have h (i : SignPair) :
      levelHalf^2-2*e-tieTag (levelMark B m) (levelMark B n) i (levelHalf^2-2*e)≤
      (levelMark B u i-levelMid)^2 := by
    by_cases hi : levelMark B m i=levelMark B n i
    · rw [tieTag,ite_eq_left hi,sub_self]
      exact sq_nonneg _
    rw [tieTag,ite_eq_right hi,sub_zero]
    have hh := released_cost ha hb hc i
    rw [pinLoose,tieTag,ite_eq_right hi,sub_zero] at hh
    exact active_low hp he hh (active_choice hs hm hn hc hu i)
  have hw := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    tie_sum,hc,debit_sum] at hw
  norm_num [SignPair] at hw
  unfold levelBill
  linarith only [hw]

theorem debit_line (B : BallTables J M K L) (m : M) (x y : ℝ) :
    (y-levelMid)*rateDebit B m x+(levelMid-x)*rateDebit B m y=
      (y-x)*(rateDebit B m levelMid+(y-levelMid)*(levelMid-x)) := by
  unfold rateDebit chordPenalty fair
  ring

theorem debit_limit {u v : ℝ} (hu : u<levelMid) (hv : levelMid<v)
    (hx : rateDebit B m u≤E) (hy : rateDebit B m v≤E) :
    rateDebit B m levelMid+(v-levelMid)*(levelMid-u)≤E := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hu.trans hv))
  rw [←debit_line]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hv.le),
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu.le)]

theorem rate_forbidden {x y : Action} (he : e^2≤1/64) (hp : 0<e)
    (hx : rateDebit B m (rateAmp x)≤levelBill+(e^2)^2)
    (hy : rateDebit B m (rateAmp y)≤levelBill+(e^2)^2)
    (hc : levelBill-e^2≤rateDebit B m levelMid)
    (hl : x.val<crossReal-8*e) (hr : crossReal+8*e<y.val) : False := by
  have hu : 2*e<levelMid-rateAmp x := by
    have hh := (amp_order (x:=x) (y:=crossRate) (by change x.val≤crossReal;linarith only [hl,hp])).1
    rw [level_c] at hh
    change (crossReal-x.val)/4≤_ at hh
    linarith only [hh,hl]
  have hv : 2*e<rateAmp y-levelMid := by
    have hh := (amp_order (x:=crossRate) (y:=y) (by change crossReal≤y.val;linarith only [hr,hp])).1
    rw [level_c] at hh
    change (y.val-crossReal)/4≤_ at hh
    linarith only [hh,hr]
  have hf := debit_limit (by linarith only [hu,hp] : rateAmp x<levelMid)
    (by linarith only [hv,hp] : levelMid<rateAmp y) hx hy
  linarith only [hf,hc,mul_le_mul hv.le hu.le (by positivity) (by linarith only [hv,hp]),
    mul_le_mul_of_nonneg_right he (sq_nonneg e),sq_pos_of_pos hp]

end LevelBarrier

section CrossArithmetic

theorem cross_quad : 187*(crossReal+2)^2=1228 := by
  rw [crossReal,sub_add_cancel,mul_pow,sq_sqrt (by norm_num)]
  norm_num

theorem nat_quad_impossible (n j : ℕ) (hn : 0<n) : 187*j^2≠1228*n^2 := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    intro h
    have prime : Nat.Prime 11 := by decide
    have hu : 11∣1228*n^2 := by
      rw [←h]
      exact dvd_mul_of_dvd_left (by decide) _
    have hv : 11∣n^2 := (prime.dvd_mul.mp hu).resolve_left (by decide)
    obtain ⟨a,ha⟩ := prime.dvd_of_dvd_pow hv
    rw [ha] at h
    have hh : 17*j^2=11*(1228*a^2) := by linarith only [h]
    have hw : 11∣17*j^2 := ⟨_,hh⟩
    obtain ⟨b,hb⟩ := prime.dvd_of_dvd_pow ((prime.dvd_mul.mp hw).resolve_left (by decide))
    rw [hb] at h
    exact ih a (by omega) b (by omega) (by linarith only [h])

theorem cross_irrational (n : ℕ) (j : ℤ) (hn : 0<n) :
    187*(j+2*(n:ℤ))^2-1228*(n:ℤ)^2≠0 := by
  intro he
  have h := congrArg Int.natAbs (sub_eq_zero.mp he)
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
  exact nat_quad_impossible n (j+2*(n:ℤ)).natAbs hn h

theorem cross_gap {n : ℕ} (hn : 0<n) (j : ℤ) :
    1≤2048*|(n:ℝ)*crossReal-j| *(n:ℝ) := by
  have hp : (1:ℝ)≤n := by exact_mod_cast hn
  by_cases hu : |(n:ℝ)*crossReal-j|<1
  · have hf : (1:ℝ)≤ |(((187*(j+2*(n:ℤ))^2-1228*(n:ℤ)^2:ℤ)):ℝ)| := by
      exact_mod_cast Int.one_le_abs (cross_irrational n j hn)
    push_cast at hf
    have he : 187*((j:ℝ)+2*n)^2-1228*(n:ℝ)^2=
        -187*(n*crossReal-j)*(j+n*(crossReal+4)) := by
      linarith only [congrArg (fun z => z*(n:ℝ)^2) cross_quad]
    rw [he,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<187)] at hf
    have hh : |(j:ℝ)+n*(crossReal+4)|≤7*(n:ℝ) := by
      rw [abs_le]
      constructor <;> linarith only [hp,abs_lt.mp hu,
        mul_le_mul_of_nonneg_left cross_range.1 (show 0≤(n:ℝ) by positivity),
        mul_le_mul_of_nonneg_left cross_range.2 (show 0≤(n:ℝ) by positivity)]
    linarith only [hf,mul_le_mul_of_nonneg_left hh (abs_nonneg ((n:ℝ)*crossReal-j)),
      mul_nonneg (abs_nonneg ((n:ℝ)*crossReal-j)) (show 0≤(n:ℝ) by positivity)]
  linarith only [mul_le_mul (le_of_not_gt hu) hp zero_le_one (abs_nonneg _)]

def crossSpace (m : ℕ) := pix (m+11)

theorem cross_digit {n m : ℕ} (hn : 0<n) (hm : n≤2^m) (j : ℤ) :
    crossSpace m≤ |(n:ℝ)*crossReal-j| := by
  have he : (n:ℝ)≤(2:ℝ)^m := by exact_mod_cast hm
  rw [crossSpace,pix,div_le_iff₀ (by positivity),pow_add]
  linarith only [cross_gap hn j,mul_le_mul_of_nonneg_left he (abs_nonneg ((n:ℝ)*crossReal-j))]

end CrossArithmetic

section CrossSteps

variable {i j m : ℕ}

theorem cross_inside (hi : i≤m) :
    crossSpace m≤stripDigit crossReal i ∧ stripDigit crossReal i≤1-crossSpace m := by
  let f := ⌊(2:ℝ)^i*crossReal⌋
  have ha := cross_digit (show 0<2^i by positivity)
    (pow_le_pow_right₀ (by norm_num) hi) f
  have hb := cross_digit (show 0<2^i by positivity)
    (pow_le_pow_right₀ (by norm_num) hi) (f+1)
  have hl := digit_bounds crossReal i
  push_cast at ha hb
  change crossSpace m≤ |stripDigit crossReal i| at ha
  rw [abs_of_nonneg hl.1] at ha
  rw [←sub_sub] at hb
  change crossSpace m≤ |stripDigit crossReal i-1| at hb
  rw [abs_of_neg (sub_neg.mpr hl.2)] at hb
  exact ⟨ha,by linarith only [hb]⟩

theorem cross_between (h : j< i) (hi : i≤m) :
    crossSpace m≤ |stripDigit crossReal i-stripDigit crossReal j| := by
  have hf : 2^j<(2:ℕ)^i := pow_lt_pow_right₀ (by norm_num) h
  have he : 2^i-2^j≤(2:ℕ)^m :=
    (Nat.sub_le _ _).trans (pow_le_pow_right₀ (by norm_num) hi)
  have hh := cross_digit (Nat.sub_pos_of_lt hf) he
    (⌊(2:ℝ)^i*crossReal⌋-⌊(2:ℝ)^j*crossReal⌋)
  rw [Nat.cast_sub hf.le,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sub] at hh
  have hz : stripDigit crossReal i-stripDigit crossReal j=
      ((2:ℝ)^i-2^j)*crossReal-(↑⌊(2:ℝ)^i*crossReal⌋-↑⌊(2:ℝ)^j*crossReal⌋) := by
    unfold stripDigit
    ring
  rwa [hz]

theorem cross_spaced (hi : i≤m) (hj : j≤m) (hn : i≠j) :
    crossSpace m≤ |stripDigit crossReal i-stripDigit crossReal j| := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [abs_sub_comm]
    exact cross_between h hj
  exact cross_between h hi


def crossTolerance (m : ℕ) := pix (2*m+18)

theorem cross_tol (m : ℕ) : 0<crossTolerance m ∧ crossTolerance m^2≤1/64 := by
  have hh : pix (2*m+18)≤1/8 := (pix_le (show 3≤2*m+18 by omega)).trans (by norm_num [pix])
  exact ⟨pix_pos _,by
    rw [show (1:ℝ)/64=(1/8)^2 by norm_num]
    exact (sq_le_sq₀ (pix_pos _).le (by norm_num)).mpr hh⟩

theorem level_width (hi : i≤m) : (2:ℝ)^i*(8*crossTolerance m)≤crossSpace m/16 := by
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
    (show 0≤8*crossTolerance m from mul_nonneg (by norm_num) (cross_tol m).1.le))
  have hh := pix_shift m (m+18)
  rw [show m+(m+18)=2*m+18 by omega] at hh
  have he : pix (m+18)*128=crossSpace m := by
    rw [show m+18=7+(m+11) by omega,crossSpace,mul_comm,show (128:ℝ)=2^7 by norm_num,
      pix_shift]
  unfold crossTolerance
  linarith only [hh,he]

def rateSep {d r : ℕ} {M : Type} (f : List (BankBits d r) → M) (x h : ℝ) :=
  ∀ u v,f u=f v → (bankAt u).rate.val<x-h → x+h<(bankAt v).rate.val → False

variable {d r : ℕ} {M : Type} {f : List (BankBits d r) → M} {h : ℝ}

theorem sep_extends (hw : writes true f) (hs : rateSep f crossReal h) (i : ℕ) :
    rateSep f (stripDigit crossReal i) (2^i*h) := by
  induction i with
  | zero =>
    rw [digit_zero (by linarith only [cross_range.1] : 0≤crossReal)
      (by linarith only [cross_range.2]),pow_zero,one_mul]
    exact hs
  | succ i ih =>
    obtain ⟨a,ha,_⟩ := step_preimage (digit_bounds crossReal i).1 (digit_bounds crossReal i).2
    rw [strip_twice] at ha
    intro u v he hl hr
    let b : BankBits d r := (fun _ _ => false,a)
    apply ih (b::u) (b::v) (write_extend hw he [b] (Or.inl rfl))
    · change step (bankAt u).rate.val a<_
      rw [pow_succ] at hl
      unfold step at ha ⊢
      linarith only [ha,hl]
    change _<step (bankAt v).rate.val a
    rw [pow_succ] at hr
    unfold step at ha ⊢
    linarith only [ha,hr]

end CrossSteps

section CrossCount

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {M K L : Type} {B : BallTables (Option (Fin d)) M K L}
variable {f : List (BankBits d r) → M} {E e : ℝ}

variable {m : ℕ}

theorem select_left_word (d r : ℕ) {i : ℕ} (hi : i≤m) :
    ∃ u : List (BankBits d r),
      stripDigit crossReal i-5*crossSpace m/16≤(bankAt u).rate.val ∧
      (bankAt u).rate.val≤stripDigit crossReal i-3*crossSpace m/16 := by
  have hp : 0<crossSpace m := pix_pos _
  have hh := cross_inside hi
  let x : Action := ⟨stripDigit crossReal i-crossSpace m/4,
    by constructor <;> linarith only [hh,hp]⟩
  obtain ⟨k,hk⟩ := pick_depth (show 0<crossSpace m/16 by positivity)
  obtain ⟨u,_,hu,_⟩ := bank_near (d:=d) (r:=r) ⟨fun _ _ => zeroCoordinate,x⟩ k
  change |stripDigit crossReal i-crossSpace m/4-(bankAt u).rate.val|≤pix k at hu
  exact ⟨u,by constructor <;> linarith only [hk,abs_le.mp hu]⟩

theorem active_cut_count [Fintype M] (hw : writes true f)
    (hs : rateSep f crossReal (8*crossTolerance m)) : m+1≤Fintype.card M := by
  choose w hh using fun i : Fin (m+1) => select_left_word d r (Nat.le_of_lt_succ i.isLt)
  have hp : 0<crossSpace m := pix_pos _
  have hj (i j : Fin (m+1)) (ht : f (w i)=f (w j))
      (h : crossSpace m≤stripDigit crossReal j.val-stripDigit crossReal i.val) : False := by
    have he := level_width (Nat.le_of_lt_succ i.isLt)
    exact sep_extends hw hs i.val _ _ ht (by linarith only [(hh i).2,he,hp])
      (by linarith only [(hh j).1,he,hp,h])
  have hi : Function.Injective (fun i => f (w i)) := by
    intro i j he
    by_contra hn
    have ha := cross_spaced (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
      (fun eq => hn (Fin.ext eq))
    rcases le_abs.mp ha with ha|ha
    · exact hj j i he.symm ha
    exact hj i j he (by linarith only [ha])
  simpa using Fintype.card_le_of_injective _ hi

theorem critical_must_split [Fintype M] [Fintype L] (hl : Fintype.card L≤6)
    (h : starRun g f B (levelBill+(crossTolerance m^2)^2)) :
    rateSep f crossReal (8*crossTolerance m) := by
  obtain ⟨a,ha,h₁⟩ := rate_represented h zeroCoordinate
  obtain ⟨b,hb,h₂⟩ := rate_represented h highRate
  rw [level_a] at h₁
  rw [level_b] at h₂
  intro u v he hu hv
  have hx := (debit_lower _ _ _ _).trans (h u).2
  have hy := (debit_lower _ _ _ _).trans (h v).2
  rw [←he] at hy
  exact rate_forbidden (cross_tol m).2 (cross_tol m).1 hx hy
    (debit_cross hl ha hb (cross_tol m).2 (sq_nonneg _) h₁ h₂ (h u).1) hu hv

theorem rate_memory [Fintype M] [Fintype L] (hl : Fintype.card L≤6)
    (h : fogFits true (starWorld g r) M K L (levelBill+pix (8*m+72))) :
    m+1≤Fintype.card M := by
  have he : pix (8*m+72)=(crossTolerance m^2)^2 := by
    rw [crossTolerance,←pix_squared,←pix_squared]
    congr 1
    omega
  rw [he] at h
  obtain ⟨f,B,hf,hb⟩ := (star_canonical (small_tolerance (cross_tol m).2 (sq_nonneg _))).mp h
  exact active_cut_count hf (critical_must_split hl hb)

theorem no_stream_at_floor [Fintype M] [Fintype L] (hl : Fintype.card L≤6) :
    ¬fogFits true (starWorld g r) M K L levelBill := by
  rintro ⟨f,P,hf,hp⟩
  have hh : fogFits true (starWorld g r) M K L (levelBill+pix (8*Fintype.card M+72)) :=
    ⟨f,P,hf,fun w => (hp w).trans (le_add_of_nonneg_right (pix_pos _).le)⟩
  exact Nat.not_succ_le_self _ (rate_memory hl hh)

end CrossCount

end Feedback

#print axioms Feedback.pin_free
#print axioms Feedback.released_cost
#print axioms Feedback.key_excludes
#print axioms Feedback.active_choice
#print axioms Feedback.active_low
#print axioms Feedback.debit_cross
#print axioms Feedback.debit_line
#print axioms Feedback.debit_limit
#print axioms Feedback.rate_forbidden
#print axioms Feedback.cross_quad
#print axioms Feedback.nat_quad_impossible
#print axioms Feedback.cross_irrational
#print axioms Feedback.cross_gap
#print axioms Feedback.cross_digit
#print axioms Feedback.cross_inside
#print axioms Feedback.cross_between
#print axioms Feedback.cross_spaced
#print axioms Feedback.cross_tol
#print axioms Feedback.level_width
#print axioms Feedback.sep_extends
#print axioms Feedback.select_left_word
#print axioms Feedback.active_cut_count
#print axioms Feedback.critical_must_split
#print axioms Feedback.rate_memory
#print axioms Feedback.no_stream_at_floor

import PrefixCapacity

open Finset
noncomputable section
namespace Active
open scoped Classical

section Plant
variable {U W G : Type} [Fintype G] [AddCommGroup G]

/-- Sub-probability of a terminal reading c and a truth b on a tape of mass p.
    A mass a is coupled by c = b + h. The rest is independent. -/
def channel (p a : ℝ) (h c b : G) : ℝ :=
  (if c - h = b then a / Fintype.card G else 0) +
    (p - a) / Fintype.card G / Fintype.card G

theorem channel_nonneg {a p : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (h c b : G) :
    0 ≤ channel p a h c b := by
  unfold channel
  have hp := sub_nonneg.mpr hap
  split <;> positivity

theorem reading_marginal (p a : ℝ) (h c : G) :
    ∑ b, channel p a h c b = p / Fintype.card G := by
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [channel,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn.ne']
  ring

theorem truth_marginal (p a : ℝ) (h b : G) :
    ∑ c, channel p a h c b = p / Fintype.card G := by
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [channel,sub_eq_iff_eq_add,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn.ne']
  ring

theorem channel_tv (p a : ℝ) (ha : 0 ≤ a) (h k : G) (hne : h ≠ k) :
    (∑ c, ∑ b, max (channel p a h c b - channel p a k c b) 0) = a := by
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 ≤ a / (Fintype.card G : ℝ) := div_nonneg ha hn.le
  have local_id (c b : G) :
      max (channel p a h c b - channel p a k c b) 0 =
      if c - h = b then a / Fintype.card G else 0 := by
    rw [channel,channel,add_sub_add_right_eq_sub]
    by_cases hh : c - h = b
    · have hk : c - k ≠ b := fun eq => hne (sub_right_inj.mp (hh.trans eq.symm))
      rw [ite_eq_left hh,ite_eq_right hk,sub_zero,max_eq_left hq]
    · rw [ite_eq_right hh]
      split
      · rw [max_eq_right (by linarith : 0 - a / (Fintype.card G : ℝ) ≤ 0)]
      · simp
  simp only [local_id,sum_ite_eq,mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn.ne']

variable [Fintype U]

def law (p a : U → ℝ) (h : G) (z : U × G × G) : ℝ :=
  channel (p z.1) (a z.1) h z.2.1 z.2.2

theorem law_mass (p a : U → ℝ) (h : G) :
    ∑ z, law p a h z = ∑ u, p u := by
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Fintype.sum_prod_type,law,reading_marginal,sum_const,card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ hn.ne']

theorem law_tv (p a : U → ℝ) (ha : ∀ u, 0 ≤ a u) (h k : G) (hne : h ≠ k) :
    tv (law p a h) (law p a k) = ∑ u, a u := by
  simp only [tv,Fintype.sum_prod_type,law]
  exact sum_congr rfl (fun u _ => channel_tv _ _ (ha u) h k hne)

end Plant


section Guess
variable {G U : Type} [Fintype G] [AddCommGroup G] [Fintype U]

def hit (p a : U → ℝ) (D : U → G → G → ℝ) (h : G) : ℝ :=
  ∑ z, law p a h z * D z.1 z.2.1 z.2.2

theorem hit_eq (p a : U → ℝ) (D : U → G → G → ℝ)
    (hD : ∀ u c, (∑ b, D u c b) = 1) (h : G) :
    hit p a D h =
      ∑ u, (a u / Fintype.card G * (∑ c, D u c (c - h)) +
      (p u - a u) / Fintype.card G) := by
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [hit,Fintype.sum_prod_type,law,channel,add_mul,ite_mul,zero_mul,
    sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,hD,mul_one,
    sum_const,card_univ,nsmul_eq_mul,div_mul_cancel₀ _ hn.ne']

theorem decoder_mass (D : G → G → ℝ) (hD : ∀ c, (∑ b, D c b) = 1)
    (c : G) : (∑ h, D c (c - h)) = 1 := by
  rw [← hD c]
  exact Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun _ => rfl)

theorem hit_upper (p a : U → ℝ) (hp : (∑ u, p u) = 1)
    (ha : ∀ u, 0 ≤ a u) (D : U → G → G → ℝ) (hD0 : ∀ u c b, 0 ≤ D u c b)
    (hD : ∀ u c, (∑ b, D u c b) = 1) (S : Finset G) :
    (∑ h ∈ S, hit p a D h) ≤
      (∑ u, a u) + S.card * ((1 - ∑ u, a u) / (Fintype.card G : ℝ)) := by
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have sub (u : U) (c : G) : (∑ h ∈ S, D u c (c - h)) ≤ 1 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun h _ _ => hD0 u c _))
      (decoder_mass (D u) (hD u) c).le
  have inner (u : U) :
      (∑ h ∈ S, (a u / Fintype.card G * (∑ c, D u c (c - h)) +
        (p u - a u) / Fintype.card G)) ≤
      a u + S.card * ((p u - a u) / Fintype.card G) := by
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_comm]
    apply add_le_add_left
    calc
      _ ≤ a u / Fintype.card G * (∑ _ : G, (1:ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun c _ => sub u c)) (div_nonneg (ha u) hn.le)
      _ = _ := by simp [div_mul_cancel₀ _ hn.ne']
  simp only [hit_eq p a D hD]
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun u _ => inner u))
  rw [sum_add_distrib,← mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, hp, le_refl]

theorem shift_lottery (p a : U → ℝ) (hp : (∑ u, p u) = 1)
    (m : G → ℝ) (hm : (∑ j, m j) = 1) (h : G) :
    hit p a (fun _ c b => m (c - b)) h =
      (∑ u, a u) * m h + (1 - ∑ u, a u) / Fintype.card G := by
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht (c : G) : (∑ b, m (c - b)) = 1 := by
    rw [← hm]
    exact Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun _ => rfl)
  rw [hit_eq _ _ _ (fun _ c => ht c)]
  simp only [sub_sub_cancel,sum_const,card_univ,nsmul_eq_mul,
    ← mul_assoc, sum_add_distrib,← sum_mul,div_eq_mul_inv,
    sum_sub_distrib,hp]
  field_simp

end Guess


section Tapes
variable {U W : Type} [Fintype U] [Fintype W] [Nonempty U]

/-- Allocate mass to one receipt tape for each selected word, then pad to probability one. -/
theorem allocate (f : U → W) (d : W → ℝ) (hd : ∀ w, 0 ≤ d w)
    (S : W → Prop) (hf : ∀ w, S w → ∃ u, f u = w) :
    let g := min 1 (∑ w, if S w then d w else 0)
    ∃ p a : U → ℝ, (∑ u, p u) = 1 ∧ (∑ u, a u) = g ∧
      (∀ u, 0 ≤ a u ∧ a u ≤ p u) ∧
      ∀ w, (∑ u, if f u = w then a u else 0) ≤ d w := by
  intro g
  let b (w : W) : ℝ := if S w then d w else 0
  have hb (w) : 0 ≤ b w := by unfold b; split <;> simp [hd w]
  let C : ℝ := ∑ w, b w
  let q (w : W) : ℝ := b w / max 1 C
  have dd : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq (w) : 0 ≤ q w := div_nonneg (hb w) dd.le
  have hm : (∑ w, q w) = g := by
    change _ = min 1 C
    have hsum : (∑ w, q w) = C / max 1 C := by
      simp only [q,C,div_eq_mul_inv,← sum_mul]
    rw [hsum]
    rcases le_total C 1 with hl|hl
    · rw [min_eq_right hl,max_eq_left hl,div_one]
    · rw [min_eq_left hl,max_eq_right hl,div_self (by linarith)]
  obtain ⟨u₀⟩ := (inferInstance : Nonempty U)
  let pick (w : W) := if hw : S w then Classical.choose (hf w hw) else u₀
  have hpick (w : W) (hw : S w) : f (pick w) = w := by
    simp [pick,hw,Classical.choose_spec (hf w hw)]
  let a (u : U) := ∑ w, if pick w = u then q w else 0
  have ha (u : U) : 0 ≤ a u := by
    exact sum_nonneg (fun w _ => by split <;> simp [hq w])
  have total : (∑ u, a u) = g := by
    unfold a
    rw [sum_comm]
    simpa only [sum_ite_eq,mem_univ,ite_true] using hm
  refine ⟨fun u => a u + if u₀ = u then 1-g else 0, a, ?_, total, ?_, ?_⟩
  · rw [sum_add_distrib,total,sum_ite_eq,ite_eq_left (mem_univ u₀)]
    ring
  · intro u
    refine ⟨ha u, le_add_of_nonneg_right ?_⟩
    split
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact le_rfl
  · intro w
    have hrow (v : W) :
        (if f (pick v) = w then q v else 0) = (if v = w then q v else 0) := by
      by_cases hv : S v
      · rw [hpick v hv]
      · simp [q,b,hv]
    have hsum (u : U) :
        (if f u = w then a u else 0) =
          ∑ v, if pick v = u then (if f (pick v) = w then q v else 0) else 0 := by
      by_cases hu : f u = w
      · rw [ite_eq_left hu]
        exact sum_congr rfl (fun v _ => by
          by_cases ht : pick v = u <;> simp [ht,hu])
      · rw [ite_eq_right hu]
        refine (sum_eq_zero ?_).symm
        intro v _
        by_cases ht : pick v = u <;> simp [ht,hu]
    simp only [hsum]
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true,hrow,sum_ite_eq']
    apply le_trans (div_le_self (hb w) (le_max_left 1 C))
    unfold b
    split <;> simp [hd w]
end Tapes


section Challenge

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {G U W : Type} [Fintype G] [AddCommGroup G] [Fintype U]

theorem nonempty_word (B : Type) [Nonempty B] (n : ℕ) : Nonempty (Word B n) := by
  induction n with
  | zero => exact ⟨()⟩
  | succ n ih =>
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    obtain ⟨w⟩ := ih
    exact ⟨(b,w)⟩

theorem build_plant (n : ℕ) (d : Word A n → ℝ) (hd : ∀ w, 0 ≤ d w) :
    let _u := wordFin B n
    ∃ (t : Tree A B n) (p a : Word B n → ℝ), (∑ u, p u) = 1 ∧
      (∑ u, a u) = min 1 (cap (Fintype.card B) n 1 d) ∧
      (∀ u, 0 ≤ a u ∧ a u ≤ p u) ∧
      ∀ w, (∑ u, if route n t u = w then a u else 0) ≤ d w := by
  intro _u
  let _w := wordFin A n
  have _ne := nonempty_word B n
  obtain ⟨t,S,hs,hg⟩ := selected_words B n d hd
  rw [weight_sum] at hg
  refine ⟨t,?_⟩
  rw [← hg]
  exact allocate (route n t) d hd S hs

def gate (f r : U → W) (a : U → ℝ) (u : U) :=
  if f u = r u then a u else 0

theorem fixed_test_tv (f : U → W) (a p : U → ℝ) (d : W → ℝ)
    (ha : ∀ u, 0 ≤ a u)
    (hbudget : ∀ w, (∑ u, if f u = w then a u else 0) ≤ d w)
    (h k : G) (hne : h ≠ k) (w : W) :
    tv (law p (gate f (fun _ => w) a) h) (law p (gate f (fun _ => w) a) k) ≤ d w := by
  rw [law_tv _ _ _ _ _ hne]
  · exact hbudget w
  · intro u
    unfold gate
    split <;> simp [ha u]

theorem routed_tv (f : U → W) (a p : U → ℝ) (ha : ∀ u, 0 ≤ a u)
    (h k : G) (hne : h ≠ k) :
    tv (law p (gate f f a) h) (law p (gate f f a) k) = ∑ u, a u := by
  have hg : gate f f a = a := by funext u; simp [gate]
  rw [hg]
  exact law_tv p a ha h k hne

theorem sharp_sum (p a : U → ℝ) (hp : (∑ u, p u) = 1)
    (ha : ∀ u, 0 ≤ a u) (f r : U → W)
    (D : U → G → G → ℝ) (hD0 : ∀ u c b, 0 ≤ D u c b)
    (hD : ∀ u c, (∑ b, D u c b) = 1) (S : Finset G) :
    let g := ∑ u, a u
    (∑ h ∈ S, hit p (gate f r a) D h) ≤
      g + S.card * ((1 - g) / (Fintype.card G : ℝ)) := by
  intro g
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h0 (u : U) : 0 ≤ gate f r a u := by unfold gate; split <;> simp [ha u]
  apply le_trans (hit_upper p _ hp h0 D hD0 hD S)
  let y := ∑ u, gate f r a u
  have hy : y ≤ g := by
    apply sum_le_sum
    intro u _
    unfold gate
    split <;> simp [ha u]
  have hk : (S.card : ℝ) ≤ Fintype.card G := Nat.cast_le.mpr (card_le_univ S)
  change y + _ ≤ _
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hk)]

omit [AddCommGroup G] in
/-- A lower bound in a form closed under mixtures of arbitrary routes and decoders. -/
theorem sharp_gap (s : G → ℝ) (S : Finset G) (hS : S.Nonempty) (g : ℝ)
    (hb : (∑ h ∈ S, s h) ≤ g + S.card * ((1-g) / (Fintype.card G : ℝ))) :
    ∃ h ∈ S, g * (1 - 1 / S.card) ≤
      (g + (1-g) / Fintype.card G) - s h := by
  have hk : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  let c := g / S.card + (1-g) / Fintype.card G
  have hh : (∑ h ∈ S, s h) ≤ ∑ _ ∈ S, c := by
    rw [sum_const,nsmul_eq_mul]
    unfold c
    rw [mul_add,mul_div_cancel₀ _ hk.ne']
    exact hb
  obtain ⟨h,hhS,hs⟩ := exists_le_of_sum_le hS hh
  refine ⟨h,hhS,?_⟩
  unfold c at hs
  simp only [div_eq_mul_inv] at hs ⊢
  linarith

end Challenge

end Active

#print axioms Active.channel_nonneg
#print axioms Active.reading_marginal
#print axioms Active.truth_marginal
#print axioms Active.channel_tv
#print axioms Active.law_mass
#print axioms Active.law_tv
#print axioms Active.hit_eq
#print axioms Active.decoder_mass
#print axioms Active.hit_upper
#print axioms Active.shift_lottery
#print axioms Active.allocate
#print axioms Active.nonempty_word
#print axioms Active.build_plant
#print axioms Active.fixed_test_tv
#print axioms Active.routed_tv
#print axioms Active.sharp_sum
#print axioms Active.sharp_gap

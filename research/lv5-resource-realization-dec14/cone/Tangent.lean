import Std

/-! Checked finite rectangle arguments for causal comparison. This module
    does not formalize stochastic-process limits or the physical device. -/
namespace Cone
set_option maxHeartbeats 2500000

structure Law (A : Type) where
  E : (A → Rat) → Rat
  const : ∀ c, E (fun _ => c) = c
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  mul : ∀ c f, E (fun x => c * f x) = c * E f
  mono : ∀ f g, (∀ x, f x ≤ g x) → E f ≤ E g

variable {A I J : Type}

def bits (f : J → A → Bool) (i : J × Bool) (x : A) := f i.1 x ^^ i.2

def Crossing (f : J → A → Bool) :=
  (∀ j a, ∃ x, f j x = a) ∧
  (∀ j k, j ≠ k → ∀ a b, ∃ x, f j x = a ∧ f k x = b)

def Anti (D : I → A → Bool) := ∀ i k, i ≠ k → ∃ x, D i x = true ∧ D k x = false

theorem crossing_anti (f : J → A → Bool) (h : Crossing f) : Anti (bits f) := by
  rintro ⟨j,u⟩ ⟨k,v⟩ ne
  by_cases eq : j = k
  · subst k
    obtain ⟨x,hx⟩ := h.1 j (!u)
    exact ⟨x,by cases u <;> cases v <;> simp_all [bits]⟩
  · obtain ⟨x,hx,hy⟩ := h.2 j k eq (!u) v
    exact ⟨x,by cases u <;> cases v <;> simp [bits,hx,hy]⟩

abbrev Sender (A : Type) := A → Bool
abbrev Decoder (I : Type) := Bool → I
def perfect (D : I → A → Bool) (s : Sender A) (q : Decoder I) :=
  ∀ x, D (q (s x)) x = s x

variable (D : I → A → Bool)

theorem separate (anti : Anti D) (i j : I) (he : D i = D j) : i = j := by
  apply Classical.byContradiction; intro ne
  obtain ⟨x,hx,hj⟩ := anti i j ne
  rw [he,hj] at hx; contradiction

theorem perfect_iff (anti : Anti D) (s : Sender A) (q : Decoder I) :
    perfect D s q ↔ s = D (q false) ∧ q = (fun _ => q false) := by
  constructor
  · intro h
    have eq : q false = q true := by
      apply Classical.byContradiction; intro ne
      obtain ⟨x,hx,hy⟩ := anti _ _ ne
      have r := h x
      cases h' : s x <;> simp [h',hx,hy] at r
    have hq : q = (fun _ => q false) := by
      funext m; cases m; rfl; exact eq.symm
    refine ⟨?_,hq⟩
    funext x
    have z := h x
    cases hm : s x <;> rw [hm] at z
    · exact z.symm
    · rw [eq]; exact z.symm
  · rintro ⟨hs,hq⟩ x
    rw [hq,hs]

open Classical

noncomputable def flag (p : Prop) : Rat := if p then 1 else 0
theorem flag_bounds (p : Prop) : 0 ≤ flag p ∧ flag p ≤ 1 := by
  unfold flag; split <;> decide
theorem flag_yes (p : Prop) (h : p) : flag p = 1 := by exact ite_eq_left h
theorem flag_no (p : Prop) (h : ¬p) : flag p = 0 := by exact ite_eq_right h

theorem least (f : I → Rat) (xs : List I) (h : ∃ x, x ∈ xs) :
    ∃ i ∈ xs, ∀ j ∈ xs, f i ≤ f j := by
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    by_cases h1 : ∃ x, x ∈ xs
    · obtain ⟨k,hk,hmin⟩ := ih h1
      rcases (Rat.le_total : f i ≤ f k ∨ f k ≤ f i) with ha | hb
      · refine ⟨i, by simp, ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with a | a
        · subst j; exact Rat.le_refl
        · exact Rat.le_trans ha (hmin _ a)
      · refine ⟨k, by simp [hk], ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with a | a
        · subst j; exact hb
        · exact hmin _ a
    · refine ⟨i, by simp, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with a | a
      · subst j; exact Rat.le_refl
      · exact False.elim (h1 ⟨j,a⟩)

variable (P : Law (Sender A)) (Q : Law (Decoder I))
noncomputable def misS (i : I) := P.E (fun s => flag (s ≠ D i))
noncomputable def misQ (i : I) := Q.E (fun q => flag (q ≠ (fun _ => i)))
def avg (g : Sender A → Decoder I → Rat) := Q.E (fun q => P.E (fun s => g s q))
noncomputable def bad := avg P Q (fun s q => flag (¬perfect D s q))

theorem avg_mono (f g : Sender A → Decoder I → Rat)
    (h : ∀ s q, f s q ≤ g s q) : avg P Q f ≤ avg P Q g :=
  Q.mono _ _ (fun q => P.mono _ _ (fun s => h s q))

theorem avg_const (c : Rat) : avg P Q (fun _ _ => c) = c := by
  simp only [avg,P.const,Q.const]

theorem avg_add (f g : Sender A → Decoder I → Rat) :
    avg P Q (fun s q => f s q + g s q) = avg P Q f + avg P Q g := by
  simp only [avg,P.add,Q.add]

theorem avg_product (f : Sender A → Rat) (g : Decoder I → Rat) :
    avg P Q (fun s q => g q * f s) = Q.E g * P.E f := by
  simp only [avg,P.mul]
  have h : (fun q => g q * P.E f) = (fun q => P.E f * g q) := by
    funext q; exact Rat.mul_comm _ _
  rw [h,Q.mul]; exact Rat.mul_comm _ _

theorem misS_pos (i : I) : 0 ≤ misS D P i := by
  have h := P.mono (fun _ => 0) (fun s => flag (s ≠ D i))
    (fun _ => (flag_bounds _).1)
  rw [P.const] at h; exact h

theorem pick (anti : Anti D) (xs : List I) (full : ∀ i, i ∈ xs) (first : I) :
    ∃ i, ∀ Q : Law (Decoder I), misS D P i ≤ bad D P Q := by
  obtain ⟨i,_,hi⟩ := least (misS D P) xs ⟨first,full first⟩
  refine ⟨i,?_⟩
  intro R
  have h := R.mono (fun _ => misS D P i)
    (fun q => P.E (fun s => flag (¬perfect D s q))) (by
      intro q
      apply Rat.le_trans (hi (q false) (full _))
      apply P.mono
      intro s
      by_cases h : perfect D s q
      · have eq := ((perfect_iff D anti s q).mp h).1
        rw [flag_no _ (not_not.mpr eq)]
        exact (flag_bounds _).1
      · rw [flag_yes _ h]; exact (flag_bounds _).2)
  rw [R.const] at h
  exact h

theorem misQ_bound (anti : Anti D) (i : I) :
    misQ Q i ≤ bad D P Q + misS D P i := by
  have h := avg_mono P Q (fun _ q => flag (q ≠ (fun _ => i)))
    (fun s q => flag (¬perfect D s q) + flag (s ≠ D i)) (by
      intro s q
      have e := flag_bounds (q ≠ (fun _ => i))
      have a := flag_bounds (¬perfect D s q)
      have b := flag_bounds (s ≠ D i)
      by_cases t : perfect D s q
      · by_cases z : s = D i
        · obtain ⟨eq,r⟩ := (perfect_iff D anti s q).mp t
          have ij := separate D anti i (q false) (z.symm.trans eq)
          have rq : q = (fun _ => i) := by rw [ij]; exact r
          rw [flag_no _ (not_not.mpr rq)]
          grind
        · rw [flag_yes _ z]; grind
      · rw [flag_yes _ t]; grind)
  rw [avg_add] at h
  simp only [avg,P.const,Q.const] at h
  exact h

theorem joint_bound (anti : Anti D) (i : I) (a : misS D P i ≤ bad D P Q) :
    avg P Q (fun s q => flag (q ≠ (fun _ => i)) * flag (s ≠ D i)) ≤
    2 * bad D P Q * bad D P Q := by
  rw [avg_product]
  change misQ Q i * misS D P i ≤ _
  have b := misQ_bound D P Q anti i
  have s := misS_pos D P i
  have u := Rat.mul_nonneg (show 0 ≤ 2*bad D P Q - misQ Q i by grind) s
  have v := Rat.mul_nonneg (show 0 ≤ bad D P Q - misS D P i by grind)
    (show 0 ≤ bad D P Q by grind)
  grind

/-- Cost indicator for a noncanonical triple or a noncanonical address.
    The hypotheses on the score are exactly global non-negativity and the
    two unilateral departure bounds, after averaging over the fresh input. -/
structure Envelope (i : I) (loss score : Sender A → Decoder I → Rat) : Prop where
  valid : ∀ s q, 0 ≤ loss s q ∧ loss s q ≤ 1
  center : loss (D i) (fun _ => i) = 0
  scorepos : ∀ s q, 0 ≤ score s q
  decoder : ∀ q, loss (D i) q ≤ score (D i) q
  sender : ∀ s, loss s (fun _ => i) ≤ score s (fun _ => i)

theorem approximation (anti : Anti D) (i : I) (a : misS D P i ≤ bad D P Q)
    (loss score : Sender A → Decoder I → Rat) (E : Envelope D i loss score) :
    avg P Q loss ≤ avg P Q score + 2 * bad D P Q * bad D P Q := by
  have h := avg_mono P Q loss
    (fun s q => score s q + flag (q ≠ (fun _ => i)) * flag (s ≠ D i)) (by
      intro s q
      by_cases hs : s = D i
      · subst s
        have t := E.decoder q
        rw [flag_no _ (show ¬ (D i ≠ D i) from not_not.mpr rfl)]
        grind
      · by_cases hq : q = (fun _ => i)
        · subst q
          have t := E.sender s
          rw [flag_no _ (show ¬ ((fun _ : Bool => i) ≠ (fun _ => i)) from not_not.mpr rfl)]
          grind
        · rw [flag_yes _ hq,flag_yes _ hs]
          have l := E.valid s q; have t := E.scorepos s q
          grind)
  rw [avg_add] at h
  have z := joint_bound D P Q anti i a
  grind

theorem union_bound (anti : Anti D) (i : I) (a : misS D P i ≤ bad D P Q)
    (loss score : Sender A → Decoder I → Rat) (E : Envelope D i loss score) :
    avg P Q loss ≤ 3 * bad D P Q := by
  have h := avg_mono P Q loss (fun s q => flag (q ≠ (fun _ => i)) + flag (s ≠ D i)) (by
    intro s q
    have l := E.valid s q; have f := flag_bounds (q ≠ (fun _ => i))
    have g := flag_bounds (s ≠ D i)
    by_cases hs : s = D i
    · by_cases hq : q = (fun _ => i)
      · subst s; subst q; rw [E.center]; grind
      · rw [flag_yes _ hq]; grind
    · rw [flag_yes _ hs]; grind)
  rw [avg_add] at h
  have r : avg P Q (fun _ q => flag (q ≠ (fun _ => i))) = misQ Q i := by
    simp only [avg,misQ,P.const]
  have s : avg P Q (fun s _ => flag (s ≠ D i)) = misS D P i := by
    simp only [avg,misS,Q.const]
  rw [r,s] at h
  have z := misQ_bound D P Q anti i
  grind

theorem crossing_rounding (anti : Anti D) (xs : List I) (full : ∀ i, i ∈ xs)
    (first : I) :
    ∃ i, ∀ (Q : Law (Decoder I)) (loss score : Sender A → Decoder I → Rat),
      Envelope D i loss score →
      avg P Q loss ≤ 3 * bad D P Q ∧
      avg P Q loss ≤ avg P Q score + 2 * bad D P Q * bad D P Q := by
  obtain ⟨i,hi⟩ := pick D P anti xs full first
  exact ⟨i, fun R l s E =>
    ⟨union_bound D P R anti i (hi R) l s E, approximation D P R anti i (hi R) l s E⟩⟩

def keepNum (H L : Rat) := (H+9*L)/2
def resetNum (H L : Rat) := (8*H*L)/(H+L)

theorem separation_identity (H L : Rat) (a : 0 < L) (b : 3*L < H) :
    2*(H+L)*(keepNum H L - resetNum H L) = (H-3*L)*(H-3*L) := by
  have t : 8*H*L/(H+L)*(H+L) = 8*H*L := Rat.div_mul_cancel (show H+L ≠ 0 by grind)
  unfold keepNum resetNum; grind

theorem strict_example (H L : Rat) (a : 0 < L) (b : 3*L < H) :
    resetNum H L < keepNum H L := by
  have z := separation_identity H L a b
  have q := Rat.mul_pos (show 0 < H-3*L by grind) (show 0 < H-3*L by grind)
  apply Classical.byContradiction; intro e
  have r := Rat.mul_nonneg (show 0 ≤ H+L by grind)
    (show 0 ≤ resetNum H L - keepNum H L by grind)
  grind

end Cone

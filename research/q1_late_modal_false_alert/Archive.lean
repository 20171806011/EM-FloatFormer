import CellLaw

namespace Q1LateModal
open Finset Real
variable {I C A B J P S : Type*}
variable [Fintype I] [DecidableEq I] [Fintype C] [Fintype A] [Fintype B] [Fintype J]

noncomputable def nullFromHistories (T : (I → A) → I → A → Prop) : ℝ :=
    (∑ x, ∑ i, (Fintype.card I : ℝ)⁻¹ *
       ((acceptSet T x i).card / (Fintype.card A : ℝ))) / (Fintype.card (I → A) : ℝ)

theorem null_depends_only_on_decisions (E : (I → A) → C) (D : C → I → A → Prop) :
    nullAlert E D = nullFromHistories (fun x i y => D (E x) i y) := by
  classical
  let f (c : C) : ℝ := ∑ i : I, (Fintype.card I : ℝ)⁻¹ *
      ((acceptSet D c i).card / (Fintype.card A : ℝ))
  let H : ℝ := Fintype.card (I → A)
  change (∑ c, ((encoderFiber E c).card / H) * f c) = (∑ x, f (E x)) / H
  have e := sum_fiberwise' (univ : Finset (I → A)) E f
  rw [← e, sum_div]
  apply sum_congr rfl
  intro c _
  change ((encoderFiber E c).card / H) * f c = (∑ _ ∈ encoderFiber E c, f c) / H
  simp [div_mul_eq_mul_div]

/-- The theoretical full cache contains each hypothetical read, not a claim
that the practical protocol actually queried all modes. This is permitted
only when each auxiliary read is fixed by input and mode before the new word. -/
def allModeLabels (E : (I → A) → C) (W : (I → A) → I → B) (x : I → A) : C × (I → B) :=
  ⟨E x,W x⟩

def oneModeDecision (D : C → B → I → A → Prop) (x : C × (I → B)) (i : I) (y : A) : Prop :=
  D x.1 (x.2 i) i y

theorem hypothetical_read_table_exact (E : (I → A) → C) (W : (I → A) → I → B)
    (D : C → B → I → A → Prop) :
    nullAlert (allModeLabels E W) (oneModeDecision D) =
      nullFromHistories (fun x i y => D (E x) (W x i) i y) := by
  exact null_depends_only_on_decisions _ _

theorem candidate_local_archival_tradeoff [Nonempty I] [Nonempty C] [Nonempty A] [Nonempty B]
    (E : (I → A) → C) (W : (I → A) → I → B) (D : C → B → I → A → Prop)
    (noMiss : ∀ x i, D (E x) (W x i) i (x i)) :
    ((Fintype.card C : ℝ) * (Fintype.card B : ℝ) ^ (Fintype.card I : ℕ))⁻¹ ^
      ((Fintype.card I : ℝ)⁻¹) ≤
      nullFromHistories (fun x i y => D (E x) (W x i) i y) := by
  have w := finite_zero_miss_slot (allModeLabels E W) (oneModeDecision D) noMiss
  rw [hypothetical_read_table_exact E W D,Fintype.card_prod,Nat.cast_mul,Fintype.card_pi,
      prod_const,card_univ,Nat.cast_pow] at w
  exact w

theorem pooled_expected_false_alerts
    (a : J → ℝ) (d : ℝ) (h : ∀ j, d ≤ a j) :
    (Fintype.card J : ℝ)*d ≤ ∑ j, a j := by
  calc
    _ = ∑ _ : J, d := by simp
    _ ≤ _ := sum_le_sum (fun j _ => h j)

theorem whole_record_archival_tradeoff [Nonempty I] [Nonempty C] [Nonempty A] [Nonempty B]
    (E : (I → A) → C) (W : (I → A) → I → B) (D : J → C → B → I → A → Prop)
    (noMiss : ∀ j x i, D j (E x) (W x i) i (x i)) :
    (Fintype.card J : ℝ) *
        (((Fintype.card C : ℝ) * (Fintype.card B : ℝ) ^ (Fintype.card I : ℕ))⁻¹ ^
          ((Fintype.card I : ℝ)⁻¹)) ≤
      ∑ j, nullFromHistories (fun x i y => D j (E x) (W x i) i y) := by
  exact pooled_expected_false_alerts _ _ (fun j => candidate_local_archival_tradeoff E W (D j) (noMiss j))

theorem mixed_context_keeps_floor {H : Type*} [Fintype H]
    (w v : H → ℝ) (hw : ∀ h, 0 ≤ w h) (hs : ∑ h, w h = 1)
    (a : ℝ) (hv : ∀ h, a ≤ v h) :
    a ≤ ∑ h, w h * v h := by
  calc
    _ = ∑ h, w h * a := by rw [← sum_mul,hs,one_mul]
    _ ≤ _ := sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (hv h) (hw h))

/-- Boolean payload widths can be substituted for arbitrary finite alphabets. -/
theorem bit_word_card (k : ℕ) :
    Fintype.card (Fin k → Bool) = 2^k := by simp

section Fingerprints
variable [Fintype P] [Fintype S]

omit [Fintype I] [DecidableEq I] in
theorem prefix_accept_card (p : P) (i : I) :
    (acceptSet (fun (p' : P) (_ : I) (y : P × S) => y.1=p') p i).card = Fintype.card S := by
  classical
  let f : {y : P × S // y ∈ acceptSet (fun p' (_ : I) y => y.1=p') p i} ≃ S :=
    { toFun := fun x => x.val.2
      invFun := fun s => ⟨(p,s),mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨q,s⟩,h⟩
        have e : q=p := (mem_filter.mp (show (q,s) ∈ univ.filter _ from h)).2
        subst q
        rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe]
  exact Fintype.card_congr f

omit [Fintype I] [DecidableEq I] [Fintype P] [Fintype S] in
theorem prefix_fingerprint_no_miss (x : I → P × S) (i : I) :
    (x i).1 = (fun j => (x j).1) i := rfl

theorem prefix_fingerprint_exact_null [Nonempty I] [Nonempty P] [Nonempty S] :
    nullFromHistories (fun (x : I → P × S) i y => y.1=(x i).1) =
      (Fintype.card P : ℝ)⁻¹ := by
  have hs : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (Fintype.card P : ℝ) := by exact_mod_cast Fintype.card_pos
  classical
  unfold nullFromHistories
  have sc (x : I → P × S) (i : I) :
      (acceptSet (fun (x' : I → P × S) (i' : I) (y : P × S) => y.1=(x' i').1) x i).card = Fintype.card S := by
    change (acceptSet (fun (p' : P) (_ : I) (y : P × S) => y.1=p') (x i).1 i).card = _
    exact prefix_accept_card (x i).1 i
  simp only [sc,Fintype.card_prod,Nat.cast_mul]
  have E : (Fintype.card S : ℝ) / ((Fintype.card P : ℝ)*(Fintype.card S : ℝ)) =
      (Fintype.card P : ℝ)⁻¹ := by field_simp
  simp only [E,← sum_mul,sum_const,card_univ,nsmul_eq_mul]
  have h : ((Fintype.card (I → P × S) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

end Fingerprints
#print axioms null_depends_only_on_decisions
#print axioms hypothetical_read_table_exact
#print axioms candidate_local_archival_tradeoff
#print axioms pooled_expected_false_alerts
#print axioms whole_record_archival_tradeoff
#print axioms mixed_context_keeps_floor
#print axioms bit_word_card
#print axioms prefix_accept_card
#print axioms prefix_fingerprint_no_miss
#print axioms prefix_fingerprint_exact_null
end Q1LateModal

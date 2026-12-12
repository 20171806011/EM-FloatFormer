import Orient
noncomputable section
namespace Transcript

-- Counts of words having at least j ones, and their first-action imbalance.
def tailCount : ℕ → ℕ → ℕ
  | 0,j => if j=0 then 1 else 0
  | n+1,j => tailCount n (j-1) + tailCount n j

def imbalance : ℕ → ℕ → ℝ
  | 0,_ => 0
  | n+1,j => (tailCount n (j-1):ℝ)-tailCount n j

theorem all_words (n : ℕ) : tailCount n 0=2^n := by
  induction n with
  | zero => simp [tailCount]
  | succ n ih => simp [tailCount,ih,pow_succ];ring

theorem empty_tail (n j : ℕ) (v : n < j) : tailCount n j=0 := by
  induction n generalizing j with
  | zero => simp [tailCount,Nat.ne_of_gt v]
  | succ n ih =>
    rw [tailCount,ih _ (by omega),ih _ (by omega)]

theorem tails_decrease (n i j : ℕ) (v : i ≤ j) : tailCount n j ≤ tailCount n i := by
  induction n generalizing i j with
  | zero =>
    simp only [tailCount]
    split <;> split <;> omega
  | succ n ih =>
    rw [tailCount,tailCount]
    exact Nat.add_le_add (ih _ _ (by omega)) (ih _ _ v)

theorem bracket (n K : ℕ) (p : 0<K) (v : K ≤ 2^n) :
    ∃ j, tailCount n (j+1) ≤ K ∧ K ≤ tailCount n j := by
  have h (m : ℕ) : K ≤ tailCount n m ∨ ∃ j, tailCount n (j+1) ≤ K ∧ K ≤ tailCount n j := by
    induction m with
    | zero => exact Or.inl ((all_words n).symm ▸ v)
    | succ m ih =>
      rcases ih with w|w
      · by_cases t : K ≤ tailCount n (m+1)
        · exact Or.inl t
        exact Or.inr ⟨m,le_of_not_ge t,w⟩
      exact Or.inr w
  have e := h (n+1)
  rw [empty_tail _ _ (by omega)] at e
  exact e.resolve_left (not_le.mpr p)

theorem imb_nonneg (n j : ℕ) : 0 ≤ imbalance n j := by
  cases n with
  | zero => simp [imbalance]
  | succ n =>
    rw [imbalance]
    exact sub_nonneg.mpr (by exact_mod_cast tails_decrease n (j-1) j (by omega))

theorem imb_rec (n j : ℕ) :
    imbalance (n+2) j = imbalance (n+1) (j-1) + imbalance (n+1) j := by
  simp only [imbalance,tailCount,Nat.cast_add]
  ring

theorem imb_sum (n j : ℕ) :
    imbalance n (j-1) + imbalance n j ≤ imbalance (n+1) j := by
  cases n with
  | zero => simpa only [imbalance,add_zero] using imb_nonneg 1 j
  | succ n => exact (imb_rec n j).symm.le

theorem layer_identity (n j : ℕ) :
    (tailCount (n+1) j:ℝ) = tailCount (n+1) (j+1)+imbalance (n+1) (j+1)+imbalance (n+1) j := by
  simp only [imbalance,tailCount,Nat.cast_add,Nat.add_sub_cancel]
  ring

variable {Ω : Type} (s : Finset Ω)

theorem unit_mass : mass (fun _ => 1) s=s.card := by simp [mass]

theorem exact_split (p q : ℕ) (e : s.card=p+q) :
    ∃ f : Ω → Bool, (cut s f true).card=p ∧ (cut s f false).card=q := by
  classical
  obtain ⟨t,h,c⟩ := Finset.exists_subset_card_eq (s:=s) (n:=p) (by omega)
  let f := fun i => decide (i∈t)
  have v : cut s f true=t := by
    simp [cut,f,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h]
  have a := split_mass (fun _ => 1) s f
  rw [unit_mass,unit_mass,unit_mass,v,c,e] at a
  have b : p+(cut s f false).card=p+q := by exact_mod_cast a
  exact ⟨f,by rw [v,c],by omega⟩

-- One distinct atom for each word in the tail, plus R copies of all ones.
theorem padded_plan (n j R : ℕ) (e : s.card=tailCount n j+R) :
    ∃ P : Plan Ω n, charge (fun _ => 1) s P ≤ imbalance n j+R := by
  induction n generalizing j R s with
  | zero => exact ⟨.done,by simp [charge,imbalance]⟩
  | succ n ih =>
    rw [tailCount] at e
    obtain ⟨f,a,b⟩ := exact_split s (tailCount n (j-1)+R) (tailCount n j) (by omega)
    obtain ⟨P,c⟩ := ih (cut s f true) (j-1) R a
    obtain ⟨Q,d⟩ := ih (cut s f false) j 0 (by omega)
    refine ⟨.act (fun _ => f) (fun _ x _ => if x then P else Q),?_⟩
    rw [charge]
    apply max_le
    · have v : bias (fun _ => 1) s f=imbalance (n+1) j+R := by
        rw [bias,unit_mass,unit_mass,a,b,imbalance,Nat.cast_add]
        ring
      rw [v]
      exact (abs_of_nonneg (add_nonneg (imb_nonneg _ _) (Nat.cast_nonneg _))).le
    simp only [mix,Bool.false_eq_true,ite_false,ite_true]
    simp only [Nat.cast_zero] at d
    linarith only [c,d,imb_sum n j]

end Transcript
end

#print axioms Transcript.all_words
#print axioms Transcript.empty_tail
#print axioms Transcript.tails_decrease
#print axioms Transcript.bracket
#print axioms Transcript.imb_nonneg
#print axioms Transcript.imb_rec
#print axioms Transcript.imb_sum
#print axioms Transcript.layer_identity
#print axioms Transcript.unit_mass
#print axioms Transcript.exact_split
#print axioms Transcript.padded_plan

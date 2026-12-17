import Std

namespace UnknownDuration

theorem end_witness_after_short_end
    (tau estimate len h r : Int) (he : -h≤estimate-tau ∧ estimate-tau≤h)
    (hr : 0≤r) :
    tau+len ≤ estimate+len+h ∧ estimate+len+h≤estimate+len+h+r ∧
    estimate+len+h+r ≤ tau+len+(h+h+r) := by omega

theorem same_witness_before_every_longer_end
    (tau estimate l next actual h r : Int)
    (he : -h≤estimate-tau ∧ estimate-tau≤h)
    (hgap : h+h+r≤next-l) (hnext : next≤actual) :
    estimate+l+h+r ≤ tau+actual := by omega

theorem strictly_early_maximum_length_certificate
    (tau estimate l next h r : Int)
    (he : -h≤estimate-tau ∧ estimate-tau≤h) (hgap : h+h+r<next-l) :
    estimate+l+h+r < tau+next := by omega

theorem short_and_long_prefix_diff_cap (d gap : Nat) :
    min d gap ≤ d ∧ min d gap ≤ gap :=
  ⟨Nat.min_le_left ..,Nat.min_le_right ..⟩

theorem no_extra_signal_truth_before_short_end (tau l t : Int)
    (h : t≤tau+l) :
    max 0 (t-(tau+l))=0 := by omega

theorem separated_answer_events
    (rj rk y e : Int) (gap : e+e<rk-rj) :
    ¬(rj-e≤y ∧ y≤rj+e ∧ rk-e≤y ∧ y≤rk+e) := by omega

theorem rounded_means_keep_separation
    (u v a b q e : Int)
    (hu : -e≤a-u ∧ a-u≤e) (hv : -e≤b-v ∧ b-v≤e)
    (gap : q+e+e<v-u) :
    q<b-a := by omega

theorem nested_mean_filler_bound
    (len exactS exactT roundedS roundedT : Int)
    (h1 : -len+2≤exactT-exactS ∧ exactT-exactS≤len-2)
    (hs : -1≤roundedS-exactS ∧ roundedS-exactS≤1)
    (ht : -1≤roundedT-exactT ∧ roundedT-exactT≤1) :
    -len≤roundedT-roundedS ∧ roundedT-roundedS≤len := by omega

theorem signed_sum_realized_by_two_counts (n k : Int)
    (hk : 0≤k ∧ k≤n) :
    ∃ plus minus : Int, 0≤plus ∧ 0≤minus ∧ plus+minus=n ∧ plus-minus=k+k-n := by
  exact ⟨k,n-k,by omega,by omega,by omega,by omega⟩

def intSum : List Int → Int
  | [] => 0
  | a::as => a+intSum as

theorem all_large_force_total (xs : List Int) (k : Int)
    (h : ∀ x∈xs, k≤x) : k*(xs.length:Int)≤intSum xs := by
  induction xs with
  | nil => simp [intSum]
  | cons a as ih =>
    have ha := h a (by simp)
    have hb := ih (by intro x hx; exact h x (by simp [hx]))
    simp only [List.length_cons, Int.ofNat_add, Int.ofNat_one, Int.mul_add, Int.mul_one, intSum]
    omega

theorem timeout_budget_some_small (xs : List Int) (k : Int)
    (h : intSum xs < k*(xs.length:Int)) :
    ∃ x∈xs, x<k := by
  classical
  by_cases hv : ∃ x∈xs, x<k
  · exact hv
  · have hl : ∀ x∈xs, k≤x := by
      intro x hx
      by_cases ht : x<k
      · exact False.elim (hv ⟨x,hx,ht⟩)
      · omega
    have hb := all_large_force_total xs k hl
    omega

def geometric (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n+1 => geometric n+2^n

theorem dyadic_budget (n : Nat) : geometric n+1=2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [geometric,Nat.pow_succ] at *
    omega

end UnknownDuration

#print axioms UnknownDuration.end_witness_after_short_end
#print axioms UnknownDuration.same_witness_before_every_longer_end
#print axioms UnknownDuration.strictly_early_maximum_length_certificate
#print axioms UnknownDuration.short_and_long_prefix_diff_cap
#print axioms UnknownDuration.no_extra_signal_truth_before_short_end
#print axioms UnknownDuration.separated_answer_events
#print axioms UnknownDuration.rounded_means_keep_separation
#print axioms UnknownDuration.nested_mean_filler_bound
#print axioms UnknownDuration.signed_sum_realized_by_two_counts
#print axioms UnknownDuration.all_large_force_total
#print axioms UnknownDuration.timeout_budget_some_small
#print axioms UnknownDuration.dyadic_budget

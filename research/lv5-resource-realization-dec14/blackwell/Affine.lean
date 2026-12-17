import Std

/-! Saturating the annihilator of an arbitrary list of rational rows.
    No LP solver, compactness theorem, or matrix library is assumed. -/
namespace Reset
set_option maxHeartbeats 2000000

abbrev V := Nat → Rat
def sumR (is : List Nat) (f : V) := (is.map f).sum
def dot (is : List Nat) (r v : V) := sumR is (fun i => r i * v i)
def step (v : V) (t : Rat) (d : V) : V := fun i => v i + t*d i
def nulls (is : List Nat) (rs : List V) (v : V) := ∀ r ∈ rs, dot is r v = 0
def box (is : List Nat) (v : V) := ∀ i ∈ is, -1 ≤ v i ∧ v i ≤ 1
def inner (v : V) (i : Nat) := decide (-1 < v i ∧ v i < 1)

theorem dot_zero (is : List Nat) (r : V) : dot is r (fun _ => 0) = 0 := by
  induction is <;> simp_all [dot,sumR,Rat.mul_zero,Rat.add_zero]

theorem dot_step (is : List Nat) (r v d : V) (t : Rat) :
    dot is r (step v t d) = dot is r v + t * dot is r d := by
  induction is with
  | nil => simp [dot,sumR,Rat.mul_zero,Rat.add_zero]
  | cons i is ih =>
    simp only [dot,sumR,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp only [step]
    grind

theorem kernel_direction (is : List Nat) (rs : List V) (free : List Nat)
    (hn : free.Nodup) (hl : rs.length < free.length) :
    ∃ d : V, nulls is rs d ∧ (∀ i, i ∉ free → d i = 0) ∧
      ∃ j ∈ free, d j ≠ 0 := by
  induction rs generalizing free with
  | nil =>
    obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos hl
    refine ⟨fun i => if i=j then 1 else 0, by simp [nulls], ?_, j,hj, by simp⟩
    intro i hi
    have : i ≠ j := by intro h; subst i; contradiction
    simp [this]
  | cons r rs ih =>
    obtain ⟨v,hv,hvs,j,hj,hvj⟩ := ih free hn (by simp at hl; omega)
    by_cases hz : dot is r v = 0
    · exact ⟨v,by simpa [nulls] using And.intro hz hv,hvs,j,hj,hvj⟩
    obtain ⟨w,hw,hws,k,hk,hwk⟩ := ih (free.erase j) (hn.erase j)
      (by rw [List.length_erase_of_mem hj]; simp at hl; omega)
    let t := -(dot is r w) / dot is r v
    refine ⟨step w t v,?_,?_,?_⟩
    · intro l h
      rw [dot_step]
      rcases List.mem_cons.mp h with h|h
      · subst l
        rw [show t * dot is r v = -(dot is r w) from Rat.div_mul_cancel hz]
        grind
      · rw [hw l h,hv l h]; grind
    · intro i hi
      have hw' := hws i (fun h => hi (List.erase_subset h))
      simp [step,hw',hvs i hi,Rat.mul_zero,Rat.add_zero]
    · by_cases ht : t = 0
      · exact ⟨k,List.erase_subset hk,by simp [step,ht,hwk,Rat.zero_mul,Rat.add_zero]⟩
      refine ⟨j,hj,?_⟩
      simp only [step,hws j hn.not_mem_erase]
      grind

theorem inner_iff (v : V) (i : Nat) :
    inner v i = true ↔ -1 < v i ∧ v i < 1 := by simp [inner]

def hit (v d : V) (i : Nat) : Rat :=
  if 0 < d i then (1-v i) / d i else (-1-v i) / d i

theorem first_hit (v d : V) (i : Nat) (hi : inner v i) (hd : d i ≠ 0) :
    0 < hit v d i ∧ ¬ inner (step v (hit v d i) d) i ∧
    ∀ t : Rat, 0 ≤ t → t ≤ hit v d i →
      -1 ≤ step v t d i ∧ step v t d i ≤ 1 := by
  have hb := (inner_iff v i).mp hi
  have eq : hit v d i * d i = (if 0 < d i then 1-v i else -1-v i) := by
    unfold hit
    split <;> exact Rat.div_mul_cancel hd
  by_cases hp : 0 < d i
  · simp only [ite_eq_left hp] at eq
    have hh : 0 < hit v d i := by
      rw [hit,ite_eq_left hp]
      exact (Rat.lt_div_iff hp).mpr (by grind)
    refine ⟨hh,?_,?_⟩
    · simp only [inner_iff,step]; grind
    · intro t ht h
      have ht' := Rat.mul_nonneg ht (Rat.le_of_lt hp)
      have ht'' := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
      simp only [step]; grind
  · simp only [ite_eq_right hp] at eq
    have h' : 0 < -d i := by grind
    have hh : 0 < hit v d i := by
      apply Classical.byContradiction; intro n
      have hnn : 0 ≤ -hit v d i := by grind
      have hn := Rat.mul_nonneg hnn (Rat.le_of_lt h')
      rw [Rat.neg_mul,Rat.mul_neg] at hn
      grind
    refine ⟨hh,?_,?_⟩
    · simp only [inner_iff,step]; grind
    · intro t ht h
      have ht' := Rat.mul_nonneg ht (Rat.le_of_lt h')
      have ht'' := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt h')
      simp only [Rat.mul_neg] at ht' ht''
      simp only [step]; grind

theorem least (f : V) (xs : List Nat) (h : ∃ x, x ∈ xs) :
    ∃ i ∈ xs, ∀ j ∈ xs, f i ≤ f j := by
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    by_cases h1 : ∃ x, x ∈ xs
    · obtain ⟨k,hk,hmin⟩ := ih h1
      rcases (Rat.le_total : f i ≤ f k ∨ f k ≤ f i) with ha | hb
      · refine ⟨i,by simp,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with a|a
        · subst j; exact Rat.le_refl
        · exact Rat.le_trans ha (hmin _ a)
      · refine ⟨k,by simp [hk],?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with a|a
        · subst j; exact hb
        · exact hmin _ a
    · refine ⟨i,by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with a|a
      · subst j; exact Rat.le_refl
      · exact False.elim (h1 ⟨j,a⟩)

theorem advance (is : List Nat) (rs : List V) (hn : is.Nodup)
    (v : V) (h0 : nulls is rs v) (hb : box is v)
    (h : rs.length < (is.filter (inner v)).length) :
    ∃ w : V, nulls is rs w ∧ box is w ∧
      (is.filter (inner w)).length < (is.filter (inner v)).length := by
  obtain ⟨d,hz,hs,j,hj,hd⟩ := kernel_direction is rs _
    (hn.sublist List.filter_sublist) h
  let moved := is.filter (fun i => decide (d i ≠ 0))
  have hm : ∃ x, x ∈ moved := ⟨j,List.mem_filter.mpr
    ⟨(List.mem_filter.mp hj).1, by simpa using hd⟩⟩
  obtain ⟨k,hk,hmin⟩ := least (hit v d) moved hm
  obtain ⟨hki,hkd⟩ := List.mem_filter.mp hk
  have hkd' : d k ≠ 0 := by simpa using hkd
  have free : ∀ i ∈ is, d i ≠ 0 → inner v i := by
    intro i hi hi'
    by_cases hfi : inner v i
    · exact hfi
    · exact False.elim <| hi' (hs i (by simp [hi,hfi]))
  obtain ⟨ht,hnk,_⟩ := first_hit v d k (free k hki hkd') hkd'
  let t := hit v d k
  let w := step v t d
  refine ⟨w,?_,?_,?_⟩
  · intro l hl
    unfold w
    rw [dot_step,h0 l hl,hz l hl]; grind
  · intro i hi
    by_cases hd0 : d i = 0
    · simpa [w,step,hd0,Rat.mul_zero,Rat.add_zero] using hb i hi
    exact (first_hit v d i (free i hi hd0) hd0).2.2 t (Rat.le_of_lt ht)
      (hmin i (List.mem_filter.mpr ⟨hi,by simpa using hd0⟩))
  · have hfilter : (is.filter (inner v)).filter (inner w) = is.filter (inner w) := by
      rw [List.filter_filter]
      have hh : ∀ i ∈ is, (inner w i && inner v i) = inner w i := by
        intro i hi
        by_cases hd0 : d i = 0
        · simp [w,step,inner,hd0,Rat.mul_zero,Rat.add_zero]
        · simp [free i hi hd0]
      exact List.filter_congr hh
    have hneq : is.filter (inner w) ≠ is.filter (inner v) := by
      intro he
      have k' : k ∈ is.filter (inner v) := List.mem_filter.mpr ⟨hki,free k hki hkd'⟩
      rw [← he] at k'
      exact hnk (List.mem_filter.mp k').2
    have sub : (is.filter (inner w)).Sublist (is.filter (inner v)) := by
      rw [← hfilter]; exact List.filter_sublist
    by_cases hle : (is.filter (inner v)).length ≤ (is.filter (inner w)).length
    · exact False.elim (hneq (sub.eq_of_length_le hle))
    · omega

theorem saturation (is : List Nat) (rs : List V) (hn : is.Nodup) :
    ∃ v : V, nulls is rs v ∧ box is v ∧
      (is.filter (inner v)).length ≤ rs.length := by
  suffices ∀ n : Nat, ∀ v : V, nulls is rs v → box is v →
      (is.filter (inner v)).length ≤ n →
      ∃ w : V, nulls is rs w ∧ box is w ∧
        (is.filter (inner w)).length ≤ rs.length from
    this is.length (fun _ => 0) (fun r _ => dot_zero is r)
      (fun _ _ => by grind) (List.length_filter_le _ _)
  intro n
  induction n with
  | zero => intro v h hb hl; exact ⟨v,h,hb,by omega⟩
  | succ n ih =>
    intro v h hb hl
    by_cases hstop : (is.filter (inner v)).length ≤ rs.length
    · exact ⟨v,h,hb,hstop⟩
    obtain ⟨w,hw,hbw,hm⟩ := advance is rs hn v h hb (by omega)
    exact ih w hw hbw (by omega)

end Reset

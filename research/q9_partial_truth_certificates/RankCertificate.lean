import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

namespace Q9Rank
variable {n : ℕ} {κ : ℕ}

def Valid (u : Fin n → ℕ) (K : ℕ) : Prop := Monotone u ∧ ∀ i, u i ≤ K

/-- Run endpoint data, relative to the maximal alphabet label K. -/
def Critical (u : Fin n → ℕ) (K : ℕ) (i : Fin n) : Prop :=
  (0 < u i ∧ ∀ j, j < i → u j < u i) ∨
  (u i < K ∧ ∀ j, i < j → u i < u j)

/-- Integer minima and maxima give the two sides of every constant run. -/
theorem plateau (u : Fin n → ℕ) (hu : Monotone u) (i : Fin n) :
    ∃ l r : Fin n, l ≤ i ∧ i ≤ r ∧ u l = u i ∧ u r = u i ∧
      (∀ j, j < l → u j < u i) ∧ (∀ j, r < j → u i < u j) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j => u j = u i
  have hi : i ∈ S := by simp [S]
  let l := S.min' ⟨i, hi⟩
  let r := S.max' ⟨i, hi⟩
  have hl : l ∈ S := Finset.min'_mem S _
  have hr : r ∈ S := Finset.max'_mem S _
  have hl' : l ≤ i := Finset.min'_le S i hi
  have hr' : i ≤ r := Finset.le_max' S i hi
  have hvalL : u l = u i := (Finset.mem_filter.mp hl).2
  have hvalR : u r = u i := (Finset.mem_filter.mp hr).2
  refine ⟨l,r,hl',hr',hvalL,hvalR,?_,?_⟩
  · intro j hj
    have hmono := hu (le_trans hj.le hl')
    refine lt_of_le_of_ne hmono ?_
    intro he
    have hj' : j ∈ S := by simp [S,he]
    exact (not_le_of_gt hj) (Finset.min'_le S j hj')
  · intro j hj
    have hmono := hu (le_trans hr' hj.le)
    refine lt_of_le_of_ne hmono ?_
    intro he
    have hj' : j ∈ S := by simp [S,←he]
    exact (not_le_of_gt hj) (Finset.le_max' S j hj')

/-- Checking all critical indices suffices for an exact sorted match. -/
theorem critical_suffices {u v : Fin n → ℕ} {K : ℕ}
    (hu : Valid u K) (hv : Valid v K)
    (h : ∀ i, Critical u K i → v i = u i) : v=u := by
  funext i
  obtain ⟨l,r,hli,hir,hl,hr,hl₂,hr₂⟩ := plateau u hu.1 i
  have hlo : u i ≤ v i := by
    by_cases hp : 0 < u i
    · have hc : Critical u K l := Or.inl ⟨by rwa [hl], by simpa only [hl] using hl₂⟩
      have := hv.1 hli
      rwa [h l hc, hl] at this
    · omega
  have hhi : v i ≤ u i := by
    by_cases hp : u i < K
    · have hc : Critical u K r := Or.inr ⟨by rwa [hr], by simpa only [hr] using hr₂⟩
      have := hv.1 hir
      rwa [h r hc, hr] at this
    · have := hv.2 i
      omega
  exact le_antisymm hhi hlo

/-- A critical entry really admits a legal adversarial one-coordinate change. -/
theorem critical_witness {u : Fin n → ℕ} {K : ℕ} {i : Fin n}
    (hu : Valid u K) (h : Critical u K i) :
    ∃ v, Valid v K ∧ v i ≠ u i ∧ ∀ j, j ≠ i → v j = u j := by
  rcases h with ⟨hp,hs⟩|⟨hp,hs⟩
  · let v : Fin n → ℕ := fun j => if j=i then u i-1 else u j
    refine ⟨v,⟨?_,?_⟩,?_,?_⟩
    · intro a b hab
      by_cases ha : a=i
      · by_cases hb : b=i
        · simp [v,ha,hb]
        · have hi : i≤b := by simpa [ha] using hab
          have hh := hu.1 hi
          simp only [v,ha,hb,ite_true,ite_false]
          omega
      · by_cases hb : b=i
        · have hi : a<i := lt_of_le_of_ne (by simpa [hb] using hab) ha
          have hh := hs a hi
          simp only [v,ha,hb,ite_true,ite_false]
          omega
        · simpa [v,ha,hb] using hu.1 hab
    · intro j
      have hj := hu.2 j
      by_cases hj0 : j=i
      · subst j
        simp only [v,ite_true]
        omega
      · simpa [v,hj0] using hj
    · simp only [v,ite_true]; omega
    · intro j hj; simp [v,hj]
  · let v : Fin n → ℕ := fun j => if j=i then u i+1 else u j
    refine ⟨v,⟨?_,?_⟩,?_,?_⟩
    · intro a b hab
      by_cases ha : a=i
      · by_cases hb : b=i
        · simp [v,ha,hb]
        · have hi : i<b := lt_of_le_of_ne (by simpa [ha] using hab) (Ne.symm hb)
          have hh := hs b hi
          simp only [v,ha,hb,ite_true,ite_false]
          omega
      · by_cases hb : b=i
        · have hi : a≤i := by simpa [hb] using hab
          have hh := hu.1 hi
          simp only [v,ha,hb,ite_true,ite_false]
          omega
        · simpa [v,ha,hb] using hu.1 hab
    · intro j
      have hj := hu.2 j
      by_cases hj0 : j=i
      · subst j
        simp only [v,ite_true]
        omega
      · simpa [v,hj0] using hj
    · simp [v]
    · intro j hj; simp [v,hj]

def diffScore {I : Type} [DecidableEq I] (old new truth : I) : Int :=
  (if truth=new then 1 else 0) - (if truth=old then 1 else 0)

/-- Either candidate classifies its own truth differently from every
other truth when the candidate actually changed. -/
theorem old_distinguished {I : Type} [DecidableEq I] {a b y : I} (hab : a≠b) (hay : y≠a) :
    diffScore a b a ≠ diffScore a b y := by
  unfold diffScore
  simp only [ite_true, hab, ite_false, hay]
  split_ifs <;> decide

theorem new_distinguished {I : Type} [DecidableEq I] {a b y : I} (hab : a≠b) (hby : y≠b) :
    diffScore a b b ≠ diffScore a b y := by
  unfold diffScore
  simp only [ite_true, Ne.symm hab, ite_false, hby]
  split_ifs <;> decide

/-- A finite realized grade-query protocol; q nodes contain a finite list of
possible continuation trees indexed by the allowed oracle answer. -/
inductive Ask (ι : Type) where
  | stop (result : Int)
  | query (i : ι) (next : ℕ → Ask ι)
def run {ι : Type} : Ask ι → (ι → ℕ) → Int
  | .stop z, _ => z
  | .query i f, x => run (f (x i)) x
def visits {ι : Type} : Ask ι → (ι → ℕ) → List ι
  | .stop _, _ => []
  | .query i f, x => i :: visits (f (x i)) x

theorem same_trace {ι : Type} (d : Ask ι) (x y : ι → ℕ)
    (h : ∀ i ∈ visits d x, x i=y i) : run d x=run d y := by
  induction d with
  | stop _ => rfl
  | query i f ih =>
    dsimp [visits] at h
    have hi := h i (List.mem_cons_self)
    dsimp [run]
    rw [←hi]
    exact ih (x i) (fun j hj => h j (List.mem_cons_of_mem i hj))

/-- The first discriminating probe is paid on both candidate paths. -/
theorem both_pay_split {ι : Type} (d : Ask ι) (x y : ι → ℕ)
    (h : run d x≠run d y) :
    ∃ i, i ∈ visits d x ∧ i ∈ visits d y ∧ x i≠y i := by
  induction d with
  | stop _ => exact (h rfl).elim
  | query i f ih =>
    by_cases hi : x i=y i
    · dsimp [run] at h
      rw [←hi] at h
      obtain ⟨j,hx,hy,hne⟩ := ih (x i) h
      refine ⟨j,List.mem_cons_of_mem i hx,List.mem_cons_of_mem i ?_,hne⟩
      rw [←hi]
      exact hy
    · exact ⟨i,List.mem_cons_self,List.mem_cons_self,hi⟩

/-- In a correct realized comparison, every critical rank of either true
candidate must be visited. -/
theorem critical_visit {K : ℕ} {a b : Fin n → ℕ}
    (ha : Valid a K) (hb : Valid b K) (hne : a≠b)
    (d : Ask (Fin n)) (hd : ∀ x, Valid x K → run d x=diffScore a b x) :
    (∀ i, Critical a K i → i ∈ visits d a) ∧
    (∀ i, Critical b K i → i ∈ visits d b) := by
  classical
  constructor
  · intro i hi
    by_contra hn
    obtain ⟨y,hy,hyne,hj⟩ := critical_witness ha hi
    have hne' : y≠a := fun h => hyne (by rw [h])
    have htrace : run d a=run d y := same_trace d a y (fun j hm =>
      (hj j (fun he => hn (he ▸ hm))).symm)
    rw [hd a ha, hd y hy] at htrace
    exact (old_distinguished hne hne') htrace
  · intro i hi
    by_contra hn
    obtain ⟨y,hy,hyne,hj⟩ := critical_witness hb hi
    have hne' : y≠b := fun h => hyne (by rw [h])
    have htrace : run d b=run d y := same_trace d b y (fun j hm =>
      (hj j (fun he => hn (he ▸ hm))).symm)
    rw [hd b hb, hd y hy] at htrace
    exact (new_distinguished hne hne') htrace

/-- Full cardinal lower-side minimax certificate: a single discriminating
position appears on both paths, in addition to every critical position. -/
theorem adaptive_card_lower {K : ℕ} {a b : Fin n → ℕ}
    (ha : Valid a K) (hb : Valid b K) (hne : a≠b)
    (d : Ask (Fin n)) (hd : ∀ x, Valid x K → run d x=diffScore a b x)
    (A B : Finset (Fin n))
    (hA : ∀ i, i∈A ↔ Critical a K i) (hB : ∀ i, i∈B ↔ Critical b K i) :
    ∃ i, a i≠b i ∧ (insert i A).card≤(visits d a).length ∧
      (insert i B).card≤(visits d b).length := by
  classical
  have hdiff : run d a≠run d b := by
    rw [hd a ha, hd b hb]
    exact old_distinguished hne (Ne.symm hne)
  obtain ⟨i,hia,hib,hi⟩ := both_pay_split d a b hdiff
  obtain ⟨hva,hvb⟩ := critical_visit ha hb hne d hd
  refine ⟨i,hi,?_,?_⟩
  · refine le_trans (Finset.card_le_card (t:=(visits d a).toFinset) ?_) ?_
    · intro j hj
      have hh := Finset.mem_insert.mp hj
      rcases hh with he|he
      · subst j; exact List.mem_toFinset.mpr hia
      · exact List.mem_toFinset.mpr (hva j ((hA j).mp he))
    · exact List.toFinset_card_le (visits d a)
  · refine le_trans (Finset.card_le_card (t:=(visits d b).toFinset) ?_) ?_
    · intro j hj
      have hh := Finset.mem_insert.mp hj
      rcases hh with he|he
      · subst j; exact List.mem_toFinset.mpr hib
      · exact List.mem_toFinset.mpr (hvb j ((hB j).mp he))
    · exact List.toFinset_card_le (visits d b)

/-- A rank certificate for one frozen candidate is exactly the requirement
to include every critical endpoint; no isolated noncritical query can replace it. -/
theorem static_match_iff {K : ℕ} {a : Fin n → ℕ} (ha : Valid a K)
    (Q : Finset (Fin n)) :
    (∀ y, Valid y K → (∀ i ∈ Q, y i=a i) → y=a) ↔
      ∀ i, Critical a K i → i∈Q := by
  constructor
  · intro h i hi
    by_contra hn
    obtain ⟨y,hy,hyne,hq⟩ := critical_witness ha hi
    have he := h y hy (fun j hj => hq j (fun hji => hn (hji ▸ hj)))
    exact hyne (by rw [he])
  · intro h y hy he
    exact critical_suffices ha hy (fun i hi => he i (h i hi))

end Q9Rank
#print axioms Q9Rank.plateau
#print axioms Q9Rank.critical_suffices
#print axioms Q9Rank.critical_witness
#print axioms Q9Rank.old_distinguished
#print axioms Q9Rank.new_distinguished
#print axioms Q9Rank.same_trace
#print axioms Q9Rank.both_pay_split

#print axioms Q9Rank.critical_visit
#print axioms Q9Rank.adaptive_card_lower

#print axioms Q9Rank.static_match_iff

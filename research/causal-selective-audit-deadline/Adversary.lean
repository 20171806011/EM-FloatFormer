import Order
namespace Patch
open Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
variable {e T : ℕ} {A : I → Finset J} {P : Policy I J} {f : Target I J}

def old (x : Bits J) (j : J) := ∀ b, x j b=false

omit [DecidableEq J] in
theorem unresolved (deps : Support A f) (ok : Works e T f P) {i : I} {j : J} {t : ℕ}
    (h : j∈A i) (lim : t≤T) (few : P.reads (hard I e) t i < need e) :
    old (P.bits (hard I e) t) j := by
  have eq : P.bits (hard I e) t=P.bits (shadow i e) t := by
    apply ok.blind
    intro k r hit
    have no : ¬(k=i ∧ 2*e≤r) := by
      rintro ⟨rfl,lt⟩
      unfold need at few
      omega
    simp [shadow,no]
  have a := ok.protect _ _ (hard_legal I e) t lim j
  have b := ok.protect _ _ (shadow_legal i e) t lim j
  rw [← eq] at b
  have c := deps.sensitive i j h
  intro v
  cases aa : f (blank I) j <;> cases ab : f (single i) j <;>
    cases v <;> simp_all only [Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false]

omit [DecidableEq J] in
theorem all_due (deps : Support A f) (ok : Works e T f P) (i : I) :
    need e ≤ P.reads (hard I e) T i := by
  by_contra! few
  obtain ⟨j,m⟩ := deps.touched i
  have bad := unresolved deps ok m (le_refl _) few (f (blank I) j)
  have hit := ok.finish _ _ (hard_legal I e) j
  rw [hit] at bad
  contradiction

omit [DecidableEq I] [DecidableEq J] in
theorem polling_floor (ok : Works e T f P) (due : ∀ i, need e ≤ P.reads (hard I e) T i) :
    Fintype.card I * need e ≤ T := by
  have h := (sum_le_sum (s:=univ) (f:=fun _ : I => need e) (fun i _ => due i)).trans
    (ok.cap (hard I e) T)
  simpa using h

variable [Fintype J]

open scoped Classical in
noncomputable def unfilled (x : Bits J) := univ.filter (old x)

omit [DecidableEq I] in
theorem remaining (ok : Works e T f P) (t : ℕ) (h : t≤T) :
    t + (unfilled (P.bits (hard I e) t)).card ≤ T := by
  classical
  induction h using Nat.decreasingInduction with
  | self =>
    have eq : unfilled (P.bits (hard I e) T)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j m
      have a := (mem_filter.mp m).2 (f (blank I) j)
      rw [ok.finish _ _ (hard_legal I e)] at a
      contradiction
    simp [eq]
  | of_succ t h ih =>
    let x := P.bits (hard I e) t
    let y := P.bits (hard I e) (t+1)
    have up : (unfilled x).card ≤ (unfilled y).card + 1 := by
      by_cases diff : ∃ j, x j≠y j
      · obtain ⟨j,d⟩ := diff
        apply le_trans _ (card_insert_le j (unfilled y))
        apply card_le_card
        intro k m
        by_cases eq : j=k
        · exact mem_insert.mpr (Or.inl eq.symm)
        · have same : x k=y k := by
            by_contra no
            exact eq (ok.one _ _ j k d no)
          refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))
          intro b
          rw [← same]
          exact (mem_filter.mp m).2 b
      · have eq : x=y := funext fun j => by by_contra no;exact diff ⟨j,no⟩
        rw [eq];omega
    change t + (unfilled x).card ≤ T
    change t+1 + (unfilled y).card ≤ T at ih
    omega

theorem necessary (deps : Support A f) (ok : Works e T f P) :
    Achievable A e T := by
  classical
  let u := hard I e
  have due (i : I) : ∃ t, need e ≤ P.reads u t i := ⟨T,all_due deps ok i⟩
  let ends := fun i => Nat.find (due i)
  obtain ⟨p,sorted⟩ := ordered ends
  refine ⟨p,?_⟩
  intro k small
  let ticks := (k+1)*need e
  have pos : 0<ticks := Nat.mul_pos (by omega) (by unfold need; omega)
  have fits : ticks≤T := (Nat.mul_le_mul_right _ small).trans
    (polling_floor ok (all_due deps ok))
  have pending : debt A p k ⊆ unfilled (P.bits u (ticks-1)) := by
    intro j m
    obtain ⟨i,h,g⟩ := mem_biUnion.mp m
    have after := (mem_late _ _ _).mp h
    have few : P.reads u (ticks-1) i<need e := by
      by_contra! enough
      have stop : ends i ≤ ticks-1 := Nat.find_min' (due i) enough
      have full (a : I) (l : a∈early p (k+1)) : need e ≤ P.reads u (ticks-1) a := by
        have prior : ends a ≤ ends i := sorted a i (by rw [mem_early] at l; omega)
        exact (Nat.find_spec (due a)).trans (ok.mono u _ _ (prior.trans stop) a)
      have many := sum_le_sum (s:=early p (k+1)) (f:=fun _ : I => need e) full
      have sub : early p (k+1) ⊆ univ := subset_univ _
      have count := many.trans ((sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => Nat.zero_le _)).trans (ok.cap u (ticks-1)))
      rw [sum_const,early_size p small] at count
      have bad : ticks ≤ ticks-1 := by simpa [ticks] using count
      omega
    exact mem_filter.mpr ⟨mem_univ _,unresolved deps ok g (by omega) few⟩
  have one := card_le_card pending
  have rest := remaining ok (ticks-1) (by omega)
  change ticks-1 + (unfilled (P.bits u (ticks-1))).card ≤ T at rest
  change ticks + _ ≤ _
  omega

#print axioms unresolved
#print axioms all_due
#print axioms polling_floor
#print axioms remaining
#print axioms necessary
end Patch

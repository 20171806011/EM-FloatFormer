import Witness

noncomputable section
namespace Rare
variable {H A : Type} [Fintype A] {O : A → Type} [∀ a, Fintype (O a)]
variable (R : ∀ a, Read H (O a)) {S : Finset H} {ε : ℝ}

inductive Offer {A : Type} (O : A → Type)
  | halt (d : ℝ)
  | buy (a : A) (f : O a → ℝ)

def saving (c : A → ℝ) : Option A → ℝ
  | none => 0
  | some a => (R a).U-c a

def best (c : A → ℝ) := Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Option A)).Nonempty) (saving R c)

def bill (h : H) (c : A → ℝ) : Offer O → ℝ
  | .halt d => score 0 d
  | .buy a f => loss (R a) h (c a) (.take f)

def over (h : H) (c : A → ℝ) (p : Offer O) := bill R h c p-(1/4-best R c)

def oneMenu (S : Finset H) (ε : ℝ) :=
  ∀ c, (∀ a, 0 ≤ c a) → ∃ p, ∀ h ∈ S, over R h c p ≤ ε

def menuLottery (S : Finset H) (ε : ℝ) :=
  ∀ c, (∀ a, 0 ≤ c a) → ∃ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → Offer O),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j=1) ∧ ∀ h ∈ S, ∑ j, w j*over R h c (p j) ≤ ε

theorem best_ge (c : A → ℝ) (a : Option A) : saving R c a ≤ best R c :=
  Finset.le_sup' (saving R c) (Finset.mem_univ a)

theorem over_nonneg (c : A → ℝ) (h : H) (p : Offer O) : 0 ≤ over R h c p := by
  cases p with
  | halt d =>
    have q : 0 ≤ best R c := best_ge R c none
    rw [over,bill,proper]
    linarith [sq_nonneg d]
  | buy a f =>
    have q : (R a).U-c a ≤ best R c := best_ge R c (some a)
    rw [over,bill,pay]
    linarith [radius_nonneg (R a) h f]

theorem assemble (c : A → ℝ) (x : 0 ≤ ε) (h : ∀ a, feasible (R a) S ε) :
    ∃ p, ∀ i ∈ S, over R i c p ≤ ε := by
  obtain ⟨a,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (saving R c)
  change best R c=saving R c a at e
  cases a with
  | none =>
    refine ⟨.halt 0,?_⟩
    intro i _
    rw [over,bill,proper,e,saving];linarith
  | some a =>
    obtain ⟨f,q⟩ := h a
    refine ⟨.buy a f,?_⟩
    intro i m
    rw [over,bill,pay,e,saving];linarith [q i m]

theorem menu_informed (c : A → ℝ) (h : H) : ∃ p, over R h c p = 0 := by
  have f (a : A) : feasible (R a) {h} 0 := by
    refine ⟨(R a).μ h,?_⟩
    intro i m
    rw [Finset.mem_singleton.mp m]
    simp [radius]
  obtain ⟨p,b⟩ := assemble R c le_rfl f
  exact ⟨p,le_antisymm (b h (Finset.mem_singleton_self _)) (over_nonneg R c h p)⟩

theorem menu_mixed (p : oneMenu R S ε) : menuLottery R S ε := by
  intro c a
  obtain ⟨f,h⟩ := p c a
  refine ⟨1,fun _ => 1,fun _ => f,fun _ => zero_le_one,by simp,?_⟩
  intro i m
  simpa using h i m

variable [DecidableEq A]
def isolate (a b : A) := if a=b then (0:ℝ) else 1

omit [Fintype A] [DecidableEq A] in
theorem bounded_value (a : A) (h : H) : (R a).U ≤ 1/4 := by
  rw [← (R a).common h]
  have v := Finset.sum_le_sum (s:=Finset.univ) (fun o _ =>
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((R a).bounded h o |>.trans (le_abs_self _)))
      ((R a).prob h o))
  rw [← Finset.sum_mul,(R a).total] at v
  linarith

theorem projection (a : A) (p : Offer O) :
    ∃ q : Plan (O a), ∀ h : H, regret (R a) h 0 q ≤ over R h (isolate a) p := by
  have e : (R a).U ≤ best R (isolate a) := by
    have t := best_ge R (isolate a) (some a)
    simpa [saving,isolate] using t
  have s (h : H) : regret (R a) h 0 (.stop 0)=(R a).U := by
    rw [regret,halt,oracle,min_eq_right (by linarith [value_nonneg (R a) h])];ring
  cases p with
  | halt d =>
    refine ⟨.stop 0,fun h => ?_⟩
    rw [s,over,bill,proper];linarith [sq_nonneg d]
  | buy b f =>
    by_cases u : a=b
    · subst b
      refine ⟨.take f,fun h => ?_⟩
      rw [regret,oracle,min_eq_right (by linarith [value_nonneg (R a) h]),over,bill,
        show isolate a a=0 by simp [isolate]]
      linarith
    refine ⟨.stop 0,fun h => ?_⟩
    rw [s,over,bill,pay,show isolate a b=1 by simp [isolate,u]]
    linarith [bounded_value R b h,radius_nonneg (R b) h f]

theorem isolate_lower (p : menuLottery R S ε) (a : A) : feasible (R a) S ε := by
  obtain ⟨n,w,f,v,u,g⟩ := p (isolate a) (by intro b;unfold isolate;split <;>norm_num)
  let q (j : Fin n) := Classical.choose (projection R a (f j))
  let L : Mix (O a) := ⟨n,w,q,v,u⟩
  refine ⟨bary L,?_⟩
  intro h m
  apply (derandomize (R a) L h).trans
  apply le_trans _ (g h m)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Classical.choose_spec (projection R a (f j)) h) (v j)

theorem menu_iff (z : 0 ≤ ε) :
    (oneMenu R S ε ↔ ∀ a, feasible (R a) S ε) ∧
    (menuLottery R S ε ↔ ∀ a, feasible (R a) S ε) := by
  have e : (∀ a, feasible (R a) S ε) → oneMenu R S ε :=
    fun q c _ => assemble R c z q
  exact ⟨⟨fun h => isolate_lower R (menu_mixed R h),e⟩,
    ⟨isolate_lower R,fun h => menu_mixed R (e h)⟩⟩

theorem menu_dimension [DecidableEq H] (k : ℕ) (r : ∀ a, Fintype.card (O a) ≤ k)
    (p : S.Nonempty) (z : 0 ≤ ε)
    (h : ∀ i ∈ S, ∀ j ∈ S, i≠j → menuLottery R {i,j} ε) :
    oneMenu R S (k*ε) := by
  rw [(menu_iff R (mul_nonneg (Nat.cast_nonneg k) z)).1]
  intro a
  apply weaken (R a) _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (r a)) z)
  exact by_column _ p (fun i x j y u => isolate_lower R (h i x j y u) a) z

theorem menu_witness (k : ℕ) (r : ∀ a, Fintype.card (O a) ≤ k) (z : 0 ≤ ε) :
    menuLottery R S ε ↔ ∀ T ⊆ S, T.card ≤ k+1 → oneMenu R T ε := by
  constructor
  · intro p T u _
    rw [(menu_iff R z).1]
    exact fun a => restrictCell _ u (isolate_lower R p a)
  intro g
  rw [(menu_iff R z).2]
  intro a
  rw [witness_iff]
  intro T u t
  exact (menu_iff R z).1.mp (g T u (t.trans (Nat.add_le_add_right (r a) _))) a

end Rare
end

#print axioms Rare.best_ge
#print axioms Rare.over_nonneg
#print axioms Rare.assemble
#print axioms Rare.menu_informed
#print axioms Rare.menu_mixed
#print axioms Rare.bounded_value
#print axioms Rare.projection
#print axioms Rare.isolate_lower
#print axioms Rare.menu_iff
#print axioms Rare.menu_dimension
#print axioms Rare.menu_witness

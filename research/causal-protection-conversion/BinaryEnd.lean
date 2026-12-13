import RichOrders
namespace Reveal
open Finset
open scoped Classical
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {P : Process S X O} {U V : Supply} {t T : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K}

omit [DecidableEq J] in
theorem terminal_identifies (ok : SoftOn P U T q) {x y : X}
    (e : same P T x y) : P.goal x=P.goal y := by
  have g := ok.causal T x y e
  rw [ok.done,ok.done] at g
  funext j
  have a := congrFun g j
  cases h : P.goal x j <;> cases k : P.goal y j <;>
    norm_num [target,signBit,h,k] at a <;> rfl

omit [DecidableEq J] in
theorem gap_signs (a b : Truth J) :
    gap (target (K:=K) a) (target b)=2*((diff a b).card:K) := by
  have identity (j : J) :
      |target (K:=K) a j-target b j|=if a j≠b j then (2:K) else 0 := by
    cases h : a j <;> cases k : b j <;> norm_num [target,signBit,h,k]
  rw [gap]
  simp only [identity]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm,diff]

theorem spanned_size (ok : SoftOn P U T q) (le : t≤T) (x : X)
    (bridge : Bridge (cell P x t)) :
    width (cell P x t)≤U T-U t := by
  obtain ⟨u,h,v,g,bounds⟩ := bridge
  have sub : pending P x t ⊆ diff u v := by
    intro j m
    apply (in_diff _ _ _).mpr
    intro eq
    apply (mem_sdiff.mp m).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro w hit
    exact (bounds _ hit j eq).trans (bounds _ (member P x t) j eq).symm
  rw [←pending_size]
  apply (card_le_card sub).trans
  obtain ⟨y,fy,rfl⟩ := (mem_filter.mp h).2
  obtain ⟨z,fz,rfl⟩ := (mem_filter.mp g).2
  have one := soft_future ok y le
  have two := soft_future ok z le
  have a := gap_triangle (target (P.goal y)) (q x t) (target (P.goal z))
  have left : gap (target (P.goal y)) (q x t)=cost (q y t) (P.goal y) := by
    rw [ok.causal _ _ _ fy,←target_gap (ok.within y t le)]
    unfold gap
    exact sum_congr rfl (fun j _ => abs_sub_comm _ _)
  rw [gap_signs,left,ok.causal _ _ _ fz,target_gap (ok.within z t le)] at a
  exact (Nat.cast_le (α:=K)).mp (by linarith)

theorem last_binary (two : Paired O) (ok : SoftOn P U T q)
    (le : t≤T) (soon : T≤t+1) (x : X) : width (cell P x t)≤U T-U t := by
  apply spanned_size ok le
  have tree : Triple (cell P x t) := by
    intro u hu v hv w hw
    obtain ⟨i,hi,rfl⟩ := (mem_filter.mp hu).2
    obtain ⟨j,hj,rfl⟩ := (mem_filter.mp hv).2
    obtain ⟨k,hk,rfl⟩ := (mem_filter.mp hw).2
    have sameGoal {a b : X} (pa : same P t x a) (pb : same P t x b)
        (eq : P.signal a t=P.signal b t) : P.goal a=P.goal b := by
      apply terminal_identifies ok
      intro r hr
      by_cases e : r=t
      · rwa [e]
      exact (pa r (by omega)).symm.trans (pb r (by omega))
    rcases two (P.signal i t) (P.signal j t) (P.signal k t) with e|e|e
    · exact Or.inr (Or.inl (by rw [sameGoal hi hj e];exact fun _ _ => rfl))
    · exact Or.inl (by rw [sameGoal hi hk e];exact fun _ _ => rfl)
    exact Or.inl (by rw [sameGoal hj hk e];exact fun _ h => h.symm)
  exact diameter tree _ (Subset.refl _) ⟨_,member P x t⟩

theorem short_soft (short : T≤2) (h : Covers U V T) : SoftSafe K U V T Bool := by
  intro I Y fi de C R live z ok
  obtain ⟨w,m⟩ := live
  obtain ⟨x,_⟩ := R.full _ m
  have budget := h 0 (by omega)
  rw [U.zero,V.zero] at budget
  have count := soft_size ok x
  apply schedule_achieved
  constructor
  · omega
  intro y i le
  have base := h i le
  have cap : U i≤U T := U.mono le
  by_cases e : i=0
  · subst i
    rw [V.zero]
    unfold width
    omega
  have z := last_binary paired_bool ok le (by omega) y
  omega

theorem short_hard_iff (short : T≤2) : HardSafe U V T Bool ↔ Covers U V T := by
  constructor
  · intro ok s le
    have a := base_obligation (tag:=id) Function.injective_id ok le
    omega
  exact fun h => soft_implies_hard (short_soft (K:=ℚ) short h)

theorem short_soft_iff (short : T≤2) : SoftSafe K U V T Bool ↔ Covers U V T := by
  exact ⟨fun h => (short_hard_iff short).mp (soft_implies_hard h),short_soft short⟩

/-- Same capacities, binary signals pass both universal tests at T=2.
    With four symbols both tests fail: U_1=3, U_2=6, three slots left. -/
theorem alphabet_separates (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    let U := flatSupply 3
    HardSafe U U 2 Bool ∧ SoftSafe F U U 2 Bool ∧
    ¬ HardSafe U U 2 (Fin 4) ∧ ¬ SoftSafe F U U 2 (Fin 4) := by
  let U := flatSupply 3
  have cov : Covers U U 2 := by intro s _; omega
  have no : ¬HardSafe U U 2 (Fin 4) := by
    intro ok
    let tag := (id : Fin 4 → Fin 4)
    let P := flash 1 tag 0
    have h : Hard P U 2 := flash_hard Function.injective_id 0 (by decide) (by decide)
    have g := flash_obligation (by decide) (by decide : 1≤2)
      (ok _ _ _ P ⟨_,P.inside 0⟩ h)
    exact (by decide : ¬ (flatSupply 3) 1+4≤(flatSupply 3) 2) g
  exact ⟨(short_hard_iff (by decide)).mpr cov,short_soft (by decide) cov,no,
    fun h => no (soft_implies_hard h)⟩

/-- Two writes, then three. General lemma for all source dimensions:
    hard sources convert at unchanged capacity, fractional ones need not. -/
def twoThenThree : Supply where
  atTime i := 2*i+i/2
  zero := by decide
  mono := by intro i j h; exact Nat.add_le_add (Nat.mul_le_mul_left 2 h) (Nat.div_le_div_right h)

theorem fraction_separates (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    HardSafe twoThenThree twoThenThree 2 (Fin 4) ∧
    ¬ SoftSafe F twoThenThree twoThenThree 2 (Fin 4) := by
  have wide : Rich (Fin 4) (twoThenThree 2) := ⟨id,Function.injective_id⟩
  constructor
  · apply hard_windows
    intro i le
    have a : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases a with e|e|e <;> subst i <;> decide
  intro ok
  have bad := (fractional_exact wide).mp ok 1 (by decide)
  exact (by decide : ¬twoThenThree 1+
     fractionNeed (twoThenThree 1) (twoThenThree 2-twoThenThree 1)≤twoThenThree 2) bad

#print axioms terminal_identifies
#print axioms gap_signs
#print axioms spanned_size
#print axioms last_binary
#print axioms short_soft
#print axioms short_hard_iff
#print axioms short_soft_iff
#print axioms alphabet_separates
#print axioms fraction_separates
end Reveal

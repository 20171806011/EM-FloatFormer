import HalfFlash
namespace Reveal
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {O : Type} {U V : Supply} {s T p r d : ℕ}

def Rich (O : Type) (n : ℕ) :=
  ∃ tag : Fin (max 2 (n-1)) → O, Function.Injective tag

theorem rich_tags (wide : Rich O p) (small : d+1≤p) :
    ∃ tag : Fin d → O, Function.Injective tag := by
  obtain ⟨tag,inj⟩ := wide
  have le : d≤max 2 (p-1) := by omega
  exact ⟨_,inj.comp (Fin.castLE_injective le)⟩

theorem rich_pair (wide : Rich O p) :
    ∃ tag : Bool → O, Function.Injective tag := by
  obtain ⟨tag,inj⟩ := wide
  let enc : Bool → Fin (max 2 (p-1)) := fun b => ⟨b.toNat,by cases b <;> simp⟩
  have g : Function.Injective enc := by
    intro x y h
    have f := congrArg Fin.val h
    cases x <;> cases y <;> simp_all [enc]
  exact ⟨_,inj.comp g⟩

theorem base_obligation {tag : Bool → O} (inj : Function.Injective tag)
    (ok : HardSafe U V T O) (le : s≤T) : V s+(U T-U s)≤V T := by
  let n := U T-U s
  have cover : U s+n≤U T := by have := U.mono le;unfold n;omega
  obtain ⟨q,h,_⟩ := switch_upper (L:=0) (s:=s) (n:=n) inj cover
  let P := switchAt tag n s
  obtain ⟨z,g,_⟩ := ok _ _ _ P ⟨_,P.inside true⟩ ⟨q,h⟩
  exact switch_lower (tag:=tag) le ⟨z,g⟩

theorem hard_obligation (wide : Rich O (U T)) (ok : HardSafe U V T O) (le : s≤T)
    (big : 2≤d) (enough : U s≤d) (pay : d+2≤U T) :
    V s+d≤V T := by
  obtain ⟨tag,inj⟩ := rich_tags wide (d:=d) (by omega)
  let i : Fin d := ⟨0,by omega⟩
  let P := flash s tag (tag i)
  exact flash_obligation big le
    (ok _ _ _ P ⟨_,P.inside i⟩ (flash_hard inj _ enough pay))

theorem soft_obligation (wide : Rich O (U T)) (ok : SoftSafe K U V T O) (le : s≤T)
    (big : 2≤d) (pos : 0<U s) (enough : 2*U s≤d) (pay : d+1≤U T) :
    V s+d≤V T := by
  obtain ⟨tag,inj⟩ := rich_tags wide (d:=d) pay
  let i : Fin d := ⟨0,by omega⟩
  let P := flash s tag (tag i)
  obtain ⟨q,h⟩ := flash_soft K inj (tag i) pos enough pay
  exact flash_obligation big le (ok _ _ _ P ⟨_,P.inside i⟩ q h)

theorem physical_exact (wide : Rich O (U T)) :
    HardSafe U V T O ↔ Window physicalNeed U V T := by
  refine ⟨?_,hard_windows⟩
  intro ok i le
  obtain ⟨_,pair⟩ := rich_pair wide
  have base := base_obligation pair ok le
  have h : U i≤U T := U.mono le
  by_cases yes : 2≤U T-U i ∧ 2<U i
  · apply hard_obligation wide ok le
    all_goals unfold physicalNeed; split <;> omega
  unfold physicalNeed
  split <;> omega

theorem fractional_exact (wide : Rich O (U T)) :
    SoftSafe K U V T O ↔ Window fractionNeed U V T := by
  refine ⟨?_,soft_windows⟩
  intro ok i le
  have base := (physical_exact wide).mp (soft_implies_hard ok) i le
  have h : U i≤U T := U.mono le
  by_cases yes : 2≤U T-U i ∧ 0<U i ∧ U i<U T-U i
  · apply soft_obligation wide ok le
    all_goals first | omega | (unfold fractionNeed;split_ifs <;> omega)
  unfold physicalNeed at base
  unfold fractionNeed
  split_ifs at * <;> omega

#print axioms rich_tags
#print axioms rich_pair
#print axioms base_obligation
#print axioms hard_obligation
#print axioms soft_obligation
#print axioms physical_exact
#print axioms fractional_exact
end Reveal

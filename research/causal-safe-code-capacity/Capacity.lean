import Models
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

def ExactAt (J O : Type) [Fintype J] [DecidableEq J] (d n : ℕ) :=
  (∀ C : Book J, C.Nonempty → width C=d → NoPrice C O → C.card≤n) ∧
  ∃ C : Book J, C.Nonempty ∧ width C=d ∧ NoPrice C O ∧ C.card=n

def Maximum (J O : Type) [Fintype J] [DecidableEq J] (n : ℕ) :=
  (∀ C : Book J, C.Nonempty → NoPrice C O → C.card≤n) ∧
  ∃ C : Book J, C.Nonempty ∧ NoPrice C O ∧ C.card=n

theorem small3 (d : ℕ) (h : d≤2) : capacity3 d=2^d := by
  have le := Nat.pow_le_pow_right (by decide : 0<2) h
  exact min_eq_left (by omega)

theorem large3 (d : ℕ) (h : 3≤d) : capacity3 d=d+1 := by
  have g := Nat.lt_two_pow_self (n:=d)
  unfold capacity3
  omega

theorem large2 (d : ℕ) (h : 5≤d) : capacity2 d=d+1 := by
  unfold capacity2
  split_ifs <;> omega

theorem realize2 (d : ℕ) : ∃ C : Book (Fin d), C.Nonempty ∧ width C=d ∧
    Wide C ∧ C.card=capacity2 d := by
  by_cases sm : d≤3
  · have e : width (univ : Book (Fin d))=d := by rw [cube_width,Fintype.card_fin]
    exact ⟨_,univ_nonempty,e,atMostThree (e.le.trans sm),
      by rw [cube_size,Fintype.card_fin,capacity2,ite_eq_left sm]⟩
  by_cases four : d=4
  · subst d
    exact ⟨face6,face_model.1,face_model.2.1,face_model.2.2.2,face_model.2.2.1⟩
  exact ⟨prefixes d,⟨_,cut_mem d 0 (by omega)⟩,prefixes_width d,
    includes_three (chain_rule (prefixes_chain d)),by rw [prefixes_size,large2 d (by omega)]⟩

theorem realize3 (d : ℕ) : ∃ C : Book (Fin d), C.Nonempty ∧ width C=d ∧
    Triple C ∧ C.card=capacity3 d := by
  by_cases sm : d≤2
  · have e : width (univ : Book (Fin d))=d := by rw [cube_width,Fintype.card_fin]
    exact ⟨_,univ_nonempty,e,atMostTwo (e.le.trans sm),
      by rw [cube_size,Fintype.card_fin,small3 d sm]⟩
  exact ⟨prefixes d,⟨_,cut_mem d 0 (by omega)⟩,prefixes_width d,
    chain_rule (prefixes_chain d),by rw [prefixes_size,large3 d (by omega)]⟩

theorem exact2 {d : ℕ} (fits : d≤Fintype.card J) :
    ExactAt J Bool d (capacity2 d) := by
  constructor
  · intro C live eq ok
    rw [←eq]
    exact binary_cap live (bool_frontier.1.mp ok)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d)≤Fintype.card J by rwa [Fintype.card_fin])
  obtain ⟨C,live,dim,ok,n⟩ := realize2 d
  exact ⟨C.image (pad f),live.image _,(pad_width f.injective live).trans dim,
    bool_frontier.1.mpr (padded_wide f.injective ok),
    by rw [card_image_of_injective _ (pad_inj f.injective),n]⟩

theorem exact3 {d : ℕ} (fits : d≤Fintype.card J) :
    ExactAt J (Fin 3) d (capacity3 d) := by
  constructor
  · intro C live eq ok
    rw [←eq]
    exact rich_cap live (ternary_frontier.1.mp ok)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d)≤Fintype.card J by rwa [Fintype.card_fin])
  obtain ⟨C,live,dim,ok,n⟩ := realize3 d
  exact ⟨C.image (pad f),live.image _,(pad_width f.injective live).trans dim,
    ternary_frontier.1.mpr (maps_triples (keeps_pad f.injective) ok),
    by rw [card_image_of_injective _ (pad_inj f.injective),n]⟩

def ambient2 (m : ℕ) := min (2^m) (max (m+1) 8)

theorem room (C : Book J) : width C≤Fintype.card J := Nat.sub_le _ _

theorem top3 (J : Type) [Fintype J] [DecidableEq J] :
    Maximum J (Fin 3) (capacity3 (Fintype.card J)) := by
  constructor
  · intro C live h
    have le := room C
    have k := Nat.pow_le_pow_right (by decide : 0<2) le
    have upper := rich_cap live (ternary_frontier.1.mp h)
    unfold capacity3 at *
    omega
  obtain ⟨C,n,_,ok,e⟩ := (exact3 (le_refl (Fintype.card J))).2
  exact ⟨C,n,ok,e⟩

theorem pick_dim (m : ℕ) : ∃ d≤m, capacity2 d=ambient2 m := by
  by_cases small : m≤3
  · have e := Nat.pow_le_pow_right (by decide : 0<2) small
    exact ⟨m,le_refl _,by rw [capacity2,ite_eq_left small,ambient2];omega⟩
  by_cases mid : m≤7
  · have e := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤m by omega)
    exact ⟨3,by omega,by rw [show capacity2 3=8 by decide,ambient2];omega⟩
  have e := Nat.lt_two_pow_self (n:=m)
  exact ⟨m,le_refl _,by rw [large2 m (by omega),ambient2];omega⟩

theorem top2 (J : Type) [Fintype J] [DecidableEq J] :
    Maximum J Bool (ambient2 (Fintype.card J)) := by
  constructor
  · intro C live h
    have le := room C
    have k := Nat.pow_le_pow_right (by decide : 0<2) le
    have bound := binary_cap live (bool_frontier.1.mp h)
    apply le_min ((size_bound live).trans k)
    unfold capacity2 at bound
    split at bound
    · rename_i low
      have high := Nat.pow_le_pow_right (by decide : 0<2) low
      omega
    · split at bound <;> omega
  obtain ⟨d,fit,g⟩ := pick_dim (Fintype.card J)
  obtain ⟨C,n,_,ok,e⟩ := (exact2 fit).2
  exact ⟨C,n,ok,e.trans g⟩

#print axioms small3
#print axioms large3
#print axioms large2
#print axioms realize2
#print axioms realize3
#print axioms exact2
#print axioms exact3
#print axioms room
#print axioms top3
#print axioms pick_dim
#print axioms top2
end Reveal

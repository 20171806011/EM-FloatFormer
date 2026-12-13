import Service
namespace Reset
open Finset
open scoped Classical

variable {L X : Type} [DecidableEq L]
variable {U A D : Finset L} {s z r c : ℕ} {cs : List ℕ} {x : X}

theorem combine (S P : Finset X) {j : L} (fresh : j∈U) (outside : j∉A) (dark : j∉D)
    (ones : 0<s) (fund : 0<min r (c+cs.sum))
    {Y N : Finset L} (y : Y⊆insert j D) (n : N⊆D) (yprice : Y.card≤c) (nprice : N.card≤c)
    (yes : Make P (U.erase j) (insert j A) (insert j D \ Y) (s-1) (min r (c+cs.sum)-1) cs)
    (no : Make (S \ P) (U.erase j) A (D \ N) s (min r (c+cs.sum)) cs) :
    Make S U A D s r (c::cs) := by
  obtain ⟨E,p,hit⟩ := yes
  obtain ⟨F,v,miss⟩ := no
  let code := fun x => if x∈P then insert j (E x) else F x
  let rep := fun b : Bool => if b then Y else N
  let child := fun b : Bool => if b then p else v
  refine ⟨code,.tick (some j) rep child,?_⟩
  intro a m
  unfold code
  by_cases h : a∈P
  · rw [ite_eq_left h]
    obtain ⟨sub,size,run⟩ := hit a h
    have ne : j∉E a := fun t => notMem_erase _ _ (sub t)
    refine ⟨insert_subset fresh (sub.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem ne,size];omega
    apply assemble (b:=true) (by simp [answer,dark]) y yprice fund
    rw [union_insert,←insert_union]
    exact run
  rw [ite_eq_right h]
  obtain ⟨sub,size,run⟩ := miss a (mem_sdiff.mpr ⟨m,h⟩)
  have ne : j∉F a := fun t => notMem_erase _ _ (sub t)
  refine ⟨sub.trans (erase_subset _ _),size,?_⟩
  exact assemble (b:=false) (by simp [answer,outside,ne]) n nprice (Nat.zero_le _) run

theorem pack [Nonempty X] (S : Finset X) (U A D : Finset L)
    (s z r : ℕ) (cs : List ℕ)
    (space : U.card=s+z) (separate : Disjoint U A)
    (debt : D⊆A) (room : D.card+min r cs.sum≤cs.sum)
    (limit : S.card≤capacity s z r cs) : Make S U A D s r cs := by
  induction cs generalizing S U A D s z r with
  | nil => exact singleton S U A D s r [] limit (by omega) (by omega)
  | cons c cs ih =>
    rw [List.sum_cons] at room
    by_cases live : 0<s ∧ 0<z ∧ 0<min r (c+cs.sum)
    · obtain ⟨one,zero,fund⟩ := live
      rw [split _ _ _ _ _ one zero fund] at limit
      obtain ⟨j,m⟩ := card_pos.mp (show 0<U.card by omega)
      have outside := disjoint_left.mp separate m
      have dark : j∉D := fun h => outside (debt h)
      obtain ⟨P,hp,sz⟩ := exists_subset_card_eq
        (min_le_right (capacity (s-1) z (min r (c+cs.sum)-1) cs) S.card)
      obtain ⟨Y,sy,py,cy⟩ := service (insert j D) c cs.sum (min r (c+cs.sum)-1)
        (by rw [card_insert_of_notMem dark];omega)
      obtain ⟨N,sn,pn,cn⟩ := service D c cs.sum (min r (c+cs.sum)) room
      apply combine S P m outside dark one fund sy sn py pn
      · apply ih P (U.erase j) (insert j A) _ _ z
        · rw [card_erase_of_mem m];omega
        · apply disjoint_left.mpr
          intro a h g
          obtain ⟨ne,u⟩ := mem_erase.mp h
          exact disjoint_left.mp separate u ((mem_insert.mp g).resolve_left ne)
        · exact sdiff_subset.trans (insert_subset_insert j debt)
        · exact cy
        omega
      apply ih _ _ _ _ _ (z-1)
      · rw [card_erase_of_mem m];omega
      · exact disjoint_left.mpr fun _ h => disjoint_left.mp separate (mem_erase.mp h).2
      · exact sdiff_subset.trans debt
      · exact cn
      rw [card_sdiff_of_subset hp]
      omega
    have e : capacity s z r (c::cs)=1 := by rw [capacity];exact ite_eq_right live
    rw [e] at limit
    exact singleton S U A D s r (c::cs) limit (by omega) (by rw [List.sum_cons];omega)

#print axioms combine
#print axioms pack
end Reset

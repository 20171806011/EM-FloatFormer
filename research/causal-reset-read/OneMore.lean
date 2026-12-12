import Twin
namespace Reset
open Finset
open scoped Classical

variable {d n w : ℕ}

def shortSites (d n : ℕ) := sites d true ((univ : Finset (Fin (n+1))).erase 0)

def shortDecode (m : Tag d) (R : Finset (Lamp d n)) : Source d n :=
  (m.1,fun j => if j=0 then m.2 else decide (askLamp d true j∈R))

theorem literal (x : Source d n) :
    shortDecode (x.1,x.2 0) (shortSites d n ∩ stored x)=x := by
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  change (if j=0 then x.2 0 else decide (askLamp d true j∈shortSites d n ∩ stored x))=x.2 j
  by_cases h : j=0
  · simp [h]
  simp [h,shortSites,site_member,stored_signal]

theorem short_build (d n : ℕ) (room : n≤w) :
    Readable (stored (d:=d) (n:=n)) (Tag d) n w := by
  let tag := fun x : Source d n => (x.1,x.2 0)
  let T := shortSites d n
  have size : T.card=n := by
    rw [show T=sites d true (univ.erase (0 : Fin (n+1))) from rfl,site_count,
        card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel]
  refine ⟨tag,fun m => scan (shortDecode m) T.toList ∅,?_⟩
  intro x
  have u : (T ∩ stored x).card≤w := (card_le_card inter_subset_left).trans (size.le.trans room)
  have h := fixed_list (shortDecode (tag x)) T (stored x) w x u (literal x)
  rwa [size] at h

def orientation (x : Source d n) :=
  decide ((univ.filter fun i => x.2 i=true).card≤(n+1)/2)

def longDecode (m : Tag d) (R : Finset (Lamp d n)) : Source d n :=
  (m.1,fun j => if askLamp d m.2 j∈R then m.2 else !m.2)

theorem minority (x : Source d n) :
    (sites d (orientation x) univ ∩ stored x).card≤(n+1)/2 := by
  rw [split_count]
  by_cases few : (univ.filter fun i => x.2 i=true).card≤(n+1)/2
  · rw [show orientation x=true from decide_eq_true few]
    exact few
  rw [show orientation x=false from decide_eq_false few]
  have e := card_filter_add_card_filter_not (s:=univ) (fun i => x.2 i=true)
  simp only [Bool.not_eq_true,card_univ,Fintype.card_fin] at e
  omega

theorem oriented (x : Source d n) (b : Bool) :
    longDecode (x.1,b) (sites d b univ ∩ stored x)=x := by
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  change (if askLamp d b j∈sites d b univ ∩ stored x then b else !b)=x.2 j
  simp only [mem_inter,site_member,mem_univ,true_and,stored_signal]
  by_cases h : x.2 j=b
  · simp [h]
  rw [ite_eq_right h]
  exact (Bool.eq_not_of_ne h).symm

theorem long_build (d n : ℕ) (room : (n+1)/2≤w) :
    Readable (stored (d:=d) (n:=n)) (Tag d) (n+1) w := by
  let tag := fun x : Source d n => (x.1,orientation x)
  let T := fun b => sites d b (univ : Finset (Fin (n+1)))
  refine ⟨tag,fun m => scan (longDecode m) (T m.2).toList ∅,?_⟩
  intro x
  have h := fixed_list (longDecode (tag x)) (T (orientation x)) (stored x) w x
    ((minority x).trans room) (oriented x (orientation x))
  unfold T at h
  rwa [site_count,card_univ,Fintype.card_fin] at h

theorem minimum_read_exact : Readable (stored (d:=d) (n:=n)) (Tag d) n w ↔ n≤w :=
  ⟨short_money,short_build d n⟩

theorem one_more_exact : Readable (stored (d:=d) (n:=n)) (Tag d) (n+1) w ↔ (n+1)/2≤w :=
  ⟨long_money,long_build d n⟩

#print axioms literal
#print axioms short_build
#print axioms minority
#print axioms oriented
#print axioms long_build
#print axioms minimum_read_exact
#print axioms one_more_exact
end Reset

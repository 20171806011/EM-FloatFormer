import Selector
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {k R L : ℕ} {M : Calendar k} {p : Choice (World k) (Gate k)}
variable {i : Addr k}

def quiet (i : Addr k) : World k := (i,false,false)

theorem header_read (ok : Deploy M R L p) (i : Addr k) (j : Fin k) :
    charge (p (quiet i) j.val)=1 := by
  let i' : Addr k := fun z => if z=j then !(i z) else i z
  cases h : p (quiet i) j.val with
  | some G => rfl
  | none =>
    have e : quiet i=quiet i' := by
      apply own_tests_identify ok
      intro t _
      by_cases hit : t=j.val
      · subst t;rw [h];rfl
      cases g : p (quiet i) t with
      | none => rfl
      | some G =>
        by_cases early : t<k
        · have ne : (⟨t,early⟩ : Fin k)≠j := fun h => hit (congrArg Fin.val h)
          simp [value,apparatus,sample,quiet,early,i',ne]
        simp [value,apparatus,sample,quiet,early]
    have bad := congrFun (congrArg Prod.fst e) j
    simp [quiet,i'] at bad

theorem header_total (ok : Deploy M R L p) (i : Addr k) :
    (∑ t∈range k,charge (p (quiet i) t))=k := by
  calc
    _ = ∑ _t∈range k,(1:ℕ) := sum_congr rfl
      (fun t h => header_read ok i ⟨t,mem_range.mp h⟩)
    _ = k := by simp

theorem final_read (ok : Deploy M R L p) (i : Addr k) :
    charge (p (quiet i) (close M+1))=1 := by
  cases h : p (quiet i) (close M+1) with
  | some G => rfl
  | none =>
    have e : quiet i=(i,false,true) := by
      apply own_tests_identify ok
      intro t _
      by_cases hit : t=close M+1
      · subst t;rw [h];rfl
      cases g : p (quiet i) t with
      | none => rfl
      | some G => simp [value,apparatus,sample,quiet,hit]
    simp [quiet] at e

theorem masked_until (miss : ¬sees M (extract p (quiet i)) i)
    (z : Payload) (t : ℕ) (le : t<close M) :
    value (apparatus M) t (quiet i) (p (quiet i) t)=
    value (apparatus M) t (i,z) (p (quiet i) t) := by
  cases h : p (quiet i) t with
  | none => rfl
  | some G =>
    by_cases e : t<k
    · simp [value,apparatus,sample,e,quiet]
    have absent : i∉G := by
      intro m
      apply miss
      refine ⟨t-k,by unfold close at le;omega,G,?_,m⟩
      unfold extract
      rwa [show k+(t-k)=t by omega]
    simp [value,apparatus,sample,e,le,quiet,absent]

theorem pay_first (ok : Deploy M R L p) (i : Addr k) :
    sees M (extract p (quiet i)) i ∨ charge (p (quiet i) (close M))=1 := by
  by_cases hit : sees M (extract p (quiet i)) i
  · exact Or.inl hit
  right
  cases h : p (quiet i) (close M) with
  | some G => rfl
  | none =>
    have e : quiet i=(i,true,false) := by
      apply own_tests_identify ok
      intro t _
      rcases lt_trichotomy t (close M) with early|now|late
      · exact masked_until hit (true,false) t early
      · subst t;rw [h];rfl
      cases g : p (quiet i) t with
      | none => rfl
      | some G =>
        have stop := close_time M
        simp [value,apparatus,sample,quiet,show ¬t<k by omega,
          show ¬t<close M by omega,show t≠close M by omega]
    simp [quiet] at e

theorem reads_of_quiet (ok : Deploy M R L p) (i : Addr k) :
    k+gates M (extract p (quiet i))+charge (p (quiet i) (close M))+1≤R := by
  have h := ok.1.reads (quiet i) (mem_univ _)
  rw [split_bill,header_total ok,final_read ok] at h
  omega

theorem total_floor (ok : Deploy M R L p) : k+2≤R := by
  let i : Addr k := fun _ => false
  have g := reads_of_quiet ok i
  rcases pay_first ok i with h|h
  · have a := any_gate h
    omega
  omega

#print axioms header_read
#print axioms header_total
#print axioms final_read
#print axioms masked_until
#print axioms pay_first
#print axioms reads_of_quiet
#print axioms total_floor
end Reveal.Acquire

import QuietReads
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical
variable {D : Type} {k f T R L : ℕ} {M : Sensorium D k}
variable {p : Control D k f} {i : Addr k} {F : Loss D f}

theorem split_cost (M : Sensorium D k) (p : Control D k f) (x : Scene D k f) :
    bill p x 0 (H M)=(∑ j∈range k,charge (p x j))+
      (∑ j∈range M.length,charge (p x (k+j)))+charge (p x (C M))+
        charge (p x (C M+1))+charge (p x (C M+2)) := by
  simp only [bill,horizon,Nat.zero_add]
  rw [sum_range_succ,sum_range_succ,sum_range_succ,cutTime,sum_range_add]

theorem actual_cost (ok : AtTime M T R L p) (long : H M≤T) (i : Addr k) (F : Loss D f) :
    k+count M (path p (silent i F))+charge (p (silent i F) (C M))+1≤R := by
  let x := silent i F
  have sub : bill p x 0 (H M)≤bill p x 0 T :=
    sum_le_sum_of_subset (range_mono long)
  have b := sub.trans (ok.1.budget x)
  have head : (∑ j∈range k,charge (p x j))=k := by
    calc
      _ = ∑ _j∈range k,(1:ℕ) := sum_congr rfl
        (fun j m => address_cost ok i F ⟨j,mem_range.mp m⟩)
      _ = k := by simp
  have gates : count M (path p x)≤∑ j∈range M.length,charge (p x (k+j)) := by
    apply sum_le_sum
    intro j _
    unfold path
    cases p x (k+j) with
    | none => exact le_rfl
    | some d => cases d <;> simp [charge]
  rw [split_cost,head,c_cost ok] at b
  unfold x at *
  omega

theorem late_required (ok : AtTime M T R L p) (long : H M≤T)
    (lost : domains M i (path p (silent i F)) M.length⊆F.val) :
    charge (p (silent i F) (C M))=1 := by
  cases e : p (silent i F) (C M) with
  | some d => rfl
  | none =>
    have eq : quiet i=(i,true,false) := by
      apply separates (x:=silent i F) (y:=((i,true,false),F)) ok
      intro t m
      rcases lt_trichotomy t (C M) with before|now|after
      · exact masked ok.1 long le_rfl lost _ t before
      · subst t;rw [e];rfl
      cases a : p (silent i F) t with
      | none => rfl
      | some test =>
        cases test with
        | some d =>
          have h := ok.1.allowed (silent i F) _ m
          rw [a] at h
          exact False.elim ((Nat.not_le.mpr h.2.1) after.le)
        | none =>
          have large : k≤C M := close_time _
          unfold C at after large
          simp [receipt,sample,silent,quiet,show ¬t<k by omega,
            show ¬t<close (clock M) by omega,show t≠close (clock M) by omega]
    simp [quiet] at eq

theorem read_floor (ok : AtTime M T R L p) (long : H M≤T) : k+2≤R := by
  let i : Addr k := fun _ => false
  let F := clear D f
  have b := actual_cost ok long i F
  by_cases lost : domains M i (path p (silent i F)) M.length⊆F.val
  · rw [late_required ok long lost] at b
    omega
  have g := domain_price M i (path p (silent i F))
  have pos : (domains M i (path p (silent i F)) M.length).card≠0 := by
    intro m
    apply lost
    rw [card_eq_zero.mp m]
    exact empty_subset _
  omega

theorem unmasked (ok : Works M R 0 p) (i : Addr k) (F : Loss D f) :
    ¬domains M i (path p (silent i F)) M.length⊆F.val := by
  intro lost
  let P := receive M p
  have openCell (z : Payload) : word (i,z)∈cell P (silent i F) (C M) := by
    refine (in_cell _ _ _ _).mpr ⟨((i,z),F),?_,rfl⟩
    exact compare ok.1 (by rw [horizon];omega) (masked ok.1 le_rfl le_rfl lost z)
  let put : Payload → Wire k := Sum.inr
  have sub : univ.image put ⊆ univ \ ready P (silent i F) (C M) := by
    intro j m
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    have agree := (mem_filter.mp h).2
    let y : Payload := (!z.1,z.2)
    have eq := (agree _ (openCell z)).trans (agree _ (openCell y)).symm
    have ne : z≠y := by
      intro e
      have no := congrArg Prod.fst e
      simp [y] at no
    simp [word,put,ne] at eq
  have h := card_le_card sub
  have inj : Function.Injective put := fun _ _ e => Sum.inr.inj e
  rw [card_image_of_injective _ inj,card_univ,
    show Fintype.card Payload=4 by decide,←directions] at h
  have live : (portion (apparatus (clock M)) univ).Nonempty :=
    ⟨_,P.inside (silent i F)⟩
  have b := (schedule_floor live ok.2).2 (silent i F) (C M) (by rw [horizon];omega)
  simp only [horizon,flatSupply,one_mul] at b
  unfold P at h
  omega

#print axioms split_cost
#print axioms actual_cost
#print axioms late_required
#print axioms read_floor
#print axioms unmasked
end Reveal.Acquire.Outage

import ProtectedSlots
namespace Reveal
open Finset
variable {k T L : ℕ} {V : Supply}

/-- Either wait for the auxiliary sign or pay for speculation. -/
def TimedPrice (k : ℕ) (V : Supply) (T L : ℕ) :=
  V (3*k)+(8*k+1)≤V T ∨
    (V (3*k)+(6*k+1)≤V T ∧ V k+(10*k+1)≤V T ∧ k≤L)

theorem cost_of_wrong {Q : Board (Rows k)} (e : Case k)
    (sub : e.err⊆guesses Q e.major) :
    e.err.card≤(Q \ ideal (direction e)).card := by
  let f := fun j : Main k => ((Sum.inl j : Rows k),e.major)
  have inj : Function.Injective f := fun _ _ h => Sum.inl.inj (congrArg Prod.fst h)
  have inside : e.err.image f⊆Q \ ideal (direction e) := by
    intro p a
    obtain ⟨j,m,rfl⟩ := mem_image.mp a
    refine mem_sdiff.mpr ⟨(mem_filter.mp (sub m)).2.1,?_⟩
    simp [f,belongs,direction,m]
  exact (card_image_of_injective _ inj).symm.le.trans (card_le_card inside)

theorem tight_obligations {s : Bool} {Q : Board (Rows k)} {B : ℕ}
    (close : ∀ e : Case k, e.major=s →
      dist Q (ideal (direction e))≤B ∧ (Q \ ideal (direction e)).card≤L)
    (tight : B<8*k+1) :
    6*k+1≤B ∧ dist Q (ideal (direction (cleanCase k s)))+2*k≤B ∧ k≤L := by
  obtain ⟨d,h⟩ := adverse_aux Q
  by_cases enough : k≤(guesses Q s).card
  · obtain ⟨E,sub,n⟩ := exists_subset_card_eq enough
    have a := (close ⟨s,d,E,n.le⟩ rfl).1
    obtain ⟨b,c⟩ := close ⟨s,s,E,n.le⟩ rfl
    have harm := cost_of_wrong (Q := Q) ⟨s,s,E,n.le⟩ sub
    change E.card≤_ at harm
    simp only [bill,cleanCase,target_errors Q s sub,n] at a b ⊢
    omega
  have a := (close ⟨s,d,guesses Q s,by omega⟩ rfl).1
  rw [bill] at a
  have m := no_gain Q s
  change mainBill Q s (guesses Q s)+auxBill Q d≤B at a
  omega

theorem timed_floor (time : 3*k≤T) (ok : Limited (stream k) V T L) :
    TimedPrice k V T L := by
  rcases ok with ⟨q,h,safe⟩
  obtain ⟨s,g⟩ := adverse (q (cleanCase k true) k)
  let u := cleanCase k s
  rw [h.causal _ _ u (same_start _ _)] at g
  change 8*k+1≤dist (q u k) (ideal (direction u)) at g
  let Q := q u (3*k)
  let B := V T-V (3*k)
  have inc : V (3*k)≤V T := V.mono time
  apply or_iff_not_imp_left.mpr
  intro bad
  have close : ∀ e : Case k, e.major=s →
      dist Q (ideal (direction e))≤B ∧ (Q \ ideal (direction e)).card≤L := by
    intro e m
    have a := remaining h e time
    have b := safe e _ time
    rw [h.causal _ _ u (same_group m)] at a b
    exact ⟨Nat.le_sub_of_add_le a,b⟩
  obtain ⟨room,res,harm⟩ := tight_obligations close (by unfold B; omega)
  have move := timed_travel h u (show k≤3*k by omega) time
  have via := triangle (q u k) Q (ideal (direction u))
  change dist Q (ideal (direction u))+2*k≤B at res
  unfold B at room res
  unfold Q at via res
  omega

#print axioms cost_of_wrong
#print axioms tight_obligations
#print axioms timed_floor
end Reveal

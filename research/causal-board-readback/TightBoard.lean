import Machine
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical
variable {k m R Q t s : ℕ} {d : Machine k m} {x y : World k}

/-- Even allowing arbitrary flips and idles cannot enlarge the tight
uncontaminated trajectory set: each transition inserts a fresh lamp. -/
theorem tight_insert {J X O : Type} [Fintype J] [DecidableEq J]
    {B : Book J} {P : Process B X O} {q : Policy X J}
    (ok : Terminal P (Fintype.card J) q) (x : X) (h : t<Fintype.card J) :
    ∃ a, a∉q x t ∧ q x (t+1)=insert a (q x t) := by
  have size_at (n : ℕ) (le : n≤Fintype.card J) : (q x n).card=n := by
    have a := bounded_path (q x) (ok.speed x) (Nat.zero_le n) le
    simp [ok.init,dist] at a
    have b := residual ok x n le
    have g := accounting (q x n) (ideal (P.goal x))
    rw [size] at g
    omega
  have price := ok.speed x t h
  have one := size_at t h.le
  have two := size_at (t+1) h
  have eq := accounting (q x t) (q x (t+1))
  have sub : q x t⊆q x (t+1) :=
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have miss : ¬q x (t+1)⊆q x t := fun s => by have := card_le_card s;omega
  obtain ⟨a,g⟩ := sdiff_nonempty.mpr miss
  obtain ⟨m,b⟩ := mem_sdiff.mp g
  exact ⟨a,b,(eq_of_subset_of_card_le (insert_subset m sub)
    (by rw [card_insert_of_notMem b,one,two])).symm⟩

theorem size_growth (ok : Runs d R Q) (x : World k) (a : s≤t) (le : t≤k+4) :
    (d.board x t).card+s≤(d.board x s).card+t := by
  induction t,a using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have b := ih (by omega)
    rw [ok.write _ _ le]
    have h := card_insert_le (d.emit x j) (d.board x j)
    omega

theorem tight_size (ok : Runs d R Q) (x : World k) (le : t≤k+4) :
    (d.board x t).card=t := by
  have a := size_growth ok x (Nat.zero_le _) le
  have b := size_growth ok x le le_rfl
  rw [ok.initial,card_empty] at a
  rw [ok.terminal _ _ le_rfl,size,wire_count] at b
  omega

theorem new_lamp (ok : Runs d R Q) (x : World k) (le : t<k+4) :
    d.emit x t∉d.board x t := by
  intro hit
  have a := tight_size ok x le
  rw [ok.write _ _ le,insert_eq_of_mem hit,tight_size ok x le.le] at a
  omega

theorem lit (ok : Runs d R Q) (x : World k) (le : t<k+4) :
    d.emit x t∈d.board x (t+1) := by
  rw [ok.write _ _ le]
  exact mem_insert_self _ _

theorem true_lamp (ok : Runs d R Q) (x : World k) (le : t<k+4) :
    d.emit x t∈ideal (word x) := clean ok x le (lit ok x le)

theorem same_at_gate (ok : Runs d R Q) (e : x.1=y.1) :
    d.board x k=d.board y k ∧ d.state x k=d.state y k := by
  apply histories ok (by omega)
  apply compare_answers (deploy ok).1 (by rw [clock_exact];omega)
  intro t h
  cases a : d.action x t with
  | none => rfl
  | some G => simp [value,apparatus,sample,h,e]

theorem same_before_c (ok : Runs d R Q) (e : x.1=y.1) (b : x.2.1=y.2.1) :
    d.board x (k+2)=d.board y (k+2) := by
  apply (histories ok (t:=k+2) (x:=x) (y:=y) (by omega) ?_).1
  apply compare_answers (deploy ok).1 (by rw [clock_exact];omega)
  intro t h
  cases a : d.action x t with
  | none => rfl
  | some G =>
    have late : t≠close (clash k)+1 := by change t≠k+2;omega
    simp [value,apparatus,sample,e,b,late]

theorem at_gate (ok : Runs d R Q) (x : World k) : d.board x k=segment x k := by
  apply eq_of_subset_of_card_le _ (by rw [tight_size ok x (by omega),segment_size,min_self])
  rintro ⟨j,b⟩ h
  have g := (belongs _ _ _).mp (clean ok x (show k≤k+4 by omega) h)
  cases j with
  | inl j =>
    exact (segment_row _ _ _).mpr ⟨j,j.isLt,Prod.ext rfl g⟩
  | inr w =>
    have all (z : Payload) : word (x.1,z) (Sum.inr w)=b := by
      have e := (same_at_gate (x:=x) (y:=(x.1,z)) ok rfl).1
      rw [e] at h
      exact (belongs _ _ _).mp (clean ok _ (by omega) h)
    let u : Payload := (!w.1,w.2)
    have ne : w≠u := by
      intro e
      have v := congrArg Prod.fst e
      simp [u] at v
    have no := (all w).trans (all u).symm
    simp [word,ne] at no

#print axioms tight_insert
#print axioms size_growth
#print axioms tight_size
#print axioms new_lamp
#print axioms lit
#print axioms true_lamp
#print axioms same_at_gate
#print axioms same_before_c
#print axioms at_gate
end Reveal.Acquire.Feedback

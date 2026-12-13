import Stream
namespace Select
open Finset
variable {I U : Type} [DecidableEq I]

variable (a : I)

abbrev Store := Bool × {S : Finset I // a∉S}

def write (x : World I) : Store a :=
  (x.1,⟨x.2.erase a,notMem_erase a x.2⟩)

def clear (q : Store a) (j : I) : Store a :=
  (q.1,⟨q.2.val.erase j,fun h => q.2.property (mem_erase.mp h).2⟩)

/-- Any live non-reserve address; fall back to the reserve only if none. -/
noncomputable def chooseLive (q : Store a) : Report I :=
  (q.1, if h : q.2.val.Nonempty then Classical.choose h else a)

noncomputable def always : Machine I (Store a) := ⟨write a,clear a,chooseLive a⟩

def cost (q t : Store a) : ℕ :=
  (if q.1=t.1 then 0 else 1) + (q.2.val \ t.2.val).card + (t.2.val \ q.2.val).card

theorem store_size [Fintype I] : Fintype.card (Store a)=2^Fintype.card I := by
  have eq : (univ.filter (fun S : Finset I => a∉S)) = (univ.erase a).powerset := by
    ext S
    simp only [mem_filter,mem_univ,true_and,mem_powerset]
    constructor
    · intro h i m
      exact mem_erase.mpr ⟨fun e => h (e ▸ m),mem_univ _⟩
    · intro h t
      exact notMem_erase a univ (h t)
  have pos : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_subtype,eq,card_powerset,
    card_erase_of_mem (mem_univ _),card_univ,Nat.mul_comm,←Nat.pow_succ,
    Nat.succ_eq_add_one,Nat.sub_add_cancel pos]

theorem update_cost : paid (always a) (cost a) 1 := by
  intro q i
  have sub : q.2.val \ q.2.val.erase i⊆{i} := by
    intro j e
    obtain ⟨m,ne⟩ := mem_sdiff.mp e
    exact mem_singleton.mpr (by by_contra t;exact ne (mem_erase.mpr ⟨t,m⟩))
  have z : q.2.val.erase i \ q.2.val=∅ := sdiff_eq_empty_iff_subset.mpr (erase_subset ..)
  simpa [cost,always,clear,z] using card_le_card sub

theorem commute (x : World I) (j : I) : clear a (write a x) j=write a (dropAt x j) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact erase_right_comm ..

theorem read_good (x : World I) (g : active x) : honest x (chooseLive a (write a x)) := by
  refine ⟨rfl,?_⟩
  by_cases h : (x.2.erase a).Nonempty
  · have yes : (write a x).2.val.Nonempty := h
    simp only [chooseLive,dite_eq_left yes]
    exact (mem_erase.mp (Classical.choose_spec h)).2
  · have no : ¬(write a x).2.val.Nonempty := h
    simp only [chooseLive,dite_eq_right no]
    obtain ⟨i,m⟩ := g
    have q : i=a := by by_contra ne;exact h ⟨i,mem_erase.mpr ⟨ne,m⟩⟩
    exact q ▸ m

theorem stores (x : World I) (w : List I) :
    run (always a) x w=write a (after x w) := by
  induction w using List.reverseRecOn with
  | nil => rw [empty_word];rfl
  | append_singleton w i ih =>
    rw [next_state,ih,after_append,after_one]
    exact commute a _ _

theorem forever : reusable (always a) := by
  intro x w g
  rw [stores]
  exact read_good a _ g

#print axioms store_size
#print axioms update_cost
#print axioms commute
#print axioms read_good
#print axioms stores
#print axioms forever
end Select

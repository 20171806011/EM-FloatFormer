import Ascending
namespace Revise.Replay
open Finset Choice
noncomputable section
variable {d t r k m : ℕ} {U : Type}

/-- Compile a finite set read into a binary tree; only one path is used. -/
def gather : List (Fin d) → (Bits d → U) → Choice d U
  | [],f => done (f ∅)
  | i::l,f => ask i (gather l f) (gather l (fun X => f (insert i X)))

theorem gather_cost (l : List (Fin d)) (f : Bits d → U) (X : Bits d) :
    cost (gather l f) X=l.length := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => simp [gather,cost,ih]

theorem gather_touch (l : List (Fin d)) (f : Bits d → U) (X : Bits d) :
    touches (gather l f) X=l.toFinset := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => simp [gather,touches,ih]

theorem gather_result (l : List (Fin d)) (f : Bits d → U) (X : Bits d) :
    result (gather l f) X=f (l.toFinset∩X) := by
  induction l generalizing f with
  | nil => simp [gather,result]
  | cons i l ih =>
    by_cases m : i∈X
    · have ins : insert i l.toFinset∩X=insert i (l.toFinset∩X) := by ext j;simp;grind
      simp [gather,result,ih,m,ins]
    · have del : insert i l.toFinset∩X=l.toFinset∩X := by ext j;simp;grind
      simp [gather,result,ih,m,del]

def keep (d k : ℕ) : Bits d := univ.filter (fun i => i.val<k)

theorem keep_size (h : k≤d) : (keep d k).card=k := by
  have e : keep d k=(univ : Bits k).map (Fin.castLEEmb h) := by
    ext i
    simp only [keep,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro small; exact ⟨⟨i.val,small⟩,rfl⟩
    · rintro ⟨j,rfl⟩;exact j.isLt
  rw [e,card_map,card_fin]

def finish (d k : ℕ) (finalBit : U → Bool) (u : U) : Tree d :=
  scan (finalBit u) (keep d k)ᶜ.toList

theorem finish_cost (finalBit : U → Bool) : budget (finish d (d-r) finalBit) r := by
  intro u
  rw [finish,depth_scan,length_toList,card_compl,Fintype.card_fin,keep_size (Nat.sub_le ..)]
  omega

theorem finish_result (k : ℕ) (finalBit : U → Bool) (u : U) (X : Bits d)
    (h : finalBit u=true ↔ (keep d k∩X).Nonempty) :
    read (finish d k finalBit u) X=true ↔ X.Nonempty := by
  exact probe_rest _ _ _ (by simpa using h)

def block (d k t j : ℕ) : Bits d := univ.filter fun i => i.val<k ∧ i.val/t=j

theorem block_mem (k t j : ℕ) (i : Fin d) :
    i∈block d k t j ↔ i.val<k ∧ i.val/t=j := by simp [block]

theorem block_size (d k j : ℕ) (pos : 0<t) : (block d k t j).card≤t := by
  have f : Set.MapsTo (fun i : Fin d => i.val%t) ↑(block d k t j) ↑(range t) :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ pos)
  have inj : Set.InjOn (fun i : Fin d => i.val%t) ↑(block d k t j) := by
    intro a A b B e
    have u := ((block_mem ..).mp A).2
    have v := ((block_mem ..).mp B).2
    apply Fin.ext
    calc
      _ = t*(a.val/t)+a.val%t := (Nat.div_add_mod ..).symm
      _ = t*(b.val/t)+b.val%t := by rw [u,v];exact congrArg (_+·) e
      _ = _ := Nat.div_add_mod ..
  simpa using card_le_card_of_injOn _ f inj

/-- On the inactive suffix a singleton read serves only the own-on-clear
condition. Its value is ignored. -/
def patch (k t : ℕ) (i : Fin d) :=
  if i.val<k then block d k t (i.val/t) else ({i} : Bits d)

theorem patch_here (k t : ℕ) (i : Fin d) : i∈patch k t i := by
  by_cases a : i.val<k <;> simp [patch,block_mem,a]

theorem patch_size (k : ℕ) (i : Fin d) (pos : 0<t) : (patch k t i).card≤t := by
  unfold patch
  split
  · exact block_size _ _ _ pos
  · rw [card_singleton];omega

#print axioms gather_cost
#print axioms gather_touch
#print axioms gather_result
#print axioms keep_size
#print axioms finish_cost
#print axioms finish_result
#print axioms block_mem
#print axioms block_size
#print axioms patch_here
#print axioms patch_size
end
end Revise.Replay

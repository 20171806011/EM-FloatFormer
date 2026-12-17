import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace QueryFrontier

abbrev Triple := Bool × Bool × Bool

structure QueryTree3 where
  first : Bool
  second : Bool → Bool
  third : Bool → Bool → Bool

def wordFlip (T : QueryTree3) (h : Triple) : Triple :=
  (h.1 ^^ T.first,h.2.1 ^^ T.second h.1,h.2.2 ^^ T.third h.1 h.2.1)

def wordReply (T : QueryTree3) (z : Triple) : Triple :=
  let h0 := z.1 ^^ T.first
  let h1 := z.2.1 ^^ T.second h0
  let h2 := z.2.2 ^^ T.third h0 h1
  (h0,h1,h2)

theorem undo_flip (T : QueryTree3) (h : Triple) : wordReply T (wordFlip T h)=h := by
  obtain ⟨x,y,z⟩ := h
  simp [wordReply,wordFlip]

theorem undo_reply (T : QueryTree3) (h : Triple) : wordFlip T (wordReply T h)=h := by
  obtain ⟨x,y,z⟩ := h
  simp [wordReply,wordFlip]

def flipEquiv (T : QueryTree3) : Triple ≃ Triple :=
  ⟨wordFlip T,wordReply T,undo_flip T,undo_reply T⟩

def truthCount (z : Triple) :
    ℕ := (!z.1).toNat+(!z.2.1).toNat+(!z.2.2).toNat

def agreeCount (T : QueryTree3) (h : Triple) : ℕ := truthCount (wordFlip T h)

def countFibre (T : QueryTree3) (k : ℕ) := (Finset.univ : Finset Triple).filter (fun h => agreeCount T h=k)

def plainFibre (k : ℕ) := (Finset.univ : Finset Triple).filter (fun h => truthCount h=k)

theorem flip_fibre (T : QueryTree3) (k : ℕ) :
    (countFibre T k).card=(plainFibre k).card := by
  classical
  let e := flipEquiv T
  have hf : (countFibre T k).map e.toEmbedding = plainFibre k := by
    ext z
    simp only [Finset.mem_map,countFibre,plainFibre,Finset.mem_filter,Finset.mem_univ,
      true_and,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨h,hh,rfl⟩
      exact hh
    · intro hz
      exact ⟨e.symm z, by simpa only [agreeCount,show wordFlip T=e from rfl,Equiv.apply_symm_apply] using hz,
        e.apply_symm_apply z⟩
  rw [←hf,Finset.card_map]

theorem noisy_path_occupancy (T : QueryTree3) :
    (countFibre T 0).card=1 ∧ (countFibre T 1).card=3 ∧
    (countFibre T 2).card=3 ∧ (countFibre T 3).card=1 := by
  simp only [flip_fibre]
  decide

end QueryFrontier


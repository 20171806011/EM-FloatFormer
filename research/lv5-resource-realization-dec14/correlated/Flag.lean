import Spectrum

namespace Correlated.Flag
set_option maxHeartbeats 4000000
open Correlated.Spectrum

abbrev Edge (V : Type) := V × V

inductive Connected {V : Type} (G : List (Edge V)) : V → V → Prop where
  | same (u : V) : Connected G u u
  | edge {u v : V} (h : (u,v) ∈ G) : Connected G u v
  | reverse {u v : V} (h : Connected G u v) : Connected G v u
  | step {u v z : V} (h : Connected G u v) (k : Connected G v z) : Connected G u z

def edgeRead {V : Type} (x : V → Bool) (e : Edge V) := x e.1 ^^ x e.2
def agree {V : Type} (G : List (Edge V)) (x y : V → Bool) :=
  ∀ e ∈ G, edgeRead x e = edgeRead y e

variable {V : Type}

theorem graph_mono {G H : List (Edge V)} (h : G ⊆ H) {u v} (c : Connected G u v) :
    Connected H u v := by
  induction c with
  | same x => exact Connected.same x
  | edge a => exact Connected.edge (h a)
  | reverse a b => exact Connected.reverse b
  | step a b c d => exact Connected.step c d

theorem recover_path {G : List (Edge V)} {u v : V} (h : Connected G u v)
    (x y : V → Bool) (a : agree G x y) : edgeRead x (u,v) = edgeRead y (u,v) := by
  induction h with
  | same u => simp [edgeRead]
  | edge h => exact a _ h
  | reverse h ih =>
    simp only [edgeRead] at ih ⊢
    rw [Bool.xor_comm,ih,Bool.xor_comm]
  | @step u v z hu hv i j =>
    simp only [edgeRead] at i j ⊢
    have h : ((x u ^^ x v) ^^ (x v ^^ x z)) = ((y u ^^ y v) ^^ (y v ^^ y z)) := by
      rw [i,j]
    simpa [Bool.xor_assoc] using h

noncomputable def cut (G : List (Edge V)) (u : V) : V → Bool :=
  open Classical in fun v => if Connected G u v then true else false

theorem cut_edge (G : List (Edge V)) (u : V) (e : Edge V) (he : e ∈ G) :
    edgeRead (cut G u) e = false := by
  have f : Connected G e.1 e.2 := Connected.edge he
  have bi : Connected G u e.1 ↔ Connected G u e.2 :=
    ⟨fun h => Connected.step h f,fun h => Connected.step h (Connected.reverse f)⟩
  unfold edgeRead cut
  by_cases a : Connected G u e.1
  · simp [a,bi.mp a]
  · have b : ¬ Connected G u e.2 := fun h => a (bi.mpr h)
    simp [a,b]

theorem recovered_iff (G : List (Edge V)) (u v : V) :
    (∀ x y, agree G x y → edgeRead x (u,v) = edgeRead y (u,v)) ↔ Connected G u v := by
  constructor
  · intro h
    apply Classical.byContradiction; intro neq
    have a : agree G (fun _ => false) (cut G u) := by
      intro e he
      simp only [edgeRead,Bool.xor_false]
      exact (cut_edge G u e he).symm
    have z := h (fun _ => false) (cut G u) a
    have uu := Connected.same (G:=G) u
    simp [edgeRead,cut,uu,neq] at z
  · intro h x y a
    exact recover_path h x y a

noncomputable def storeEdges (known : List (Edge V)) (tasks : List (Edge V)) : List (Edge V) :=
  open Classical in
  match tasks with
  | [] => []
  | e::es =>
    if Connected known e.1 e.2 then storeEdges known es
    else e::storeEdges (e::known) es

theorem known_plus (A B : List (Edge V)) (x y : V → Bool) :
    agree (A++B) x y ↔ agree A x y ∧ agree B x y := by
  simp only [agree,List.mem_append]
  constructor
  · intro h
    exact ⟨fun e a => h e (Or.inl a),fun e b => h e (Or.inr b)⟩
  · rintro ⟨a,b⟩ e (c|d)
    · exact a _ c
    · exact b _ d

theorem store_reconstruct (known tasks : List (Edge V)) (x y : V → Bool)
    (ha : agree known x y) (hb : agree (storeEdges known tasks) x y) : agree tasks x y := by
  induction tasks generalizing known with
  | nil => simp [agree]
  | cons e es ih =>
    rw [storeEdges] at hb
    split at hb
    · rename_i h
      have head := recover_path h x y ha
      have tail := ih known ha hb
      intro f hf
      rcases List.mem_cons.mp hf with z|z
      · subst f; exact head
      · exact tail f z
    · have head := hb e (by simp)
      have new : agree (e::known) x y := by
        intro f hf
        rcases List.mem_cons.mp hf with z|z
        · subst f; exact head
        · exact ha f z
      have tail := ih (e::known) new (fun f hf => hb f (by simp [hf]))
      intro f hf
      rcases List.mem_cons.mp hf with z|z
      · subst f; exact head
      · exact tail f z

structure Stage (V : Type) where
  readers : List (Edge V)
  questions : List (Edge V)

abbrev Schedule (V : Type) := List (Stage V)

def nested (base : List (Edge V)) : Schedule V → Prop
  | [] => True
  | r::rs => base ⊆ r.readers ∧ nested r.readers rs

noncomputable def compilation (past : List (Edge V)) :
    Schedule V → List (Edge V)
  | [] => []
  | r::rs => storeEdges (r.readers ++ past) r.questions ++ compilation (r.questions ++ past) rs

theorem reader_mono (base : List (Edge V)) (rs : Schedule V) (ctx : Stage V)
    (h : nested base rs) (a : ctx ∈ rs) : base ⊆ ctx.readers := by
  induction rs generalizing base with
  | nil => simp at a
  | cons r rs ih =>
    obtain ⟨m,n⟩ := h
    rcases List.mem_cons.mp a with eq|rest
    · subst ctx; exact m
    · exact fun _ t => ih r.readers n rest (m t)

theorem compile_decodes (past base : List (Edge V)) (rs : Schedule V)
    (fin : nested base rs) (x y : V → Bool)
    (hcode : agree (compilation past rs) x y)
    (ctx : Stage V) (mem : ctx ∈ rs)
    (hr : agree ctx.readers x y) (hpast : agree past x y) : agree ctx.questions x y := by
  induction rs generalizing past base with
  | nil => simp at mem
  | cons r rs ih =>
    obtain ⟨_,hn⟩ := fin
    have code := (known_plus _ _ _ _).mp hcode
    have chain : r.readers ⊆ ctx.readers := by
      rcases List.mem_cons.mp mem with eq|rest
      · subst ctx; exact fun _ h => h
      · exact reader_mono r.readers rs ctx hn rest
    have read : agree r.readers x y := fun e he => hr e (chain he)
    have know := (known_plus _ _ _ _).mpr ⟨read,hpast⟩
    have q := store_reconstruct (r.readers ++ past) r.questions x y know code.1
    rcases List.mem_cons.mp mem with eq|later
    · subst ctx; exact q
    · exact ih (r.questions ++ past) r.readers hn code.2 later
        ((known_plus _ _ _ _).mpr ⟨q,hpast⟩)

end Correlated.Flag

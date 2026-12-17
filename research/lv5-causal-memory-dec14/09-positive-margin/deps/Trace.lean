import Frontier

/-!
Common extension lower bound and exact sign-writer construction.
These work with arbitrary d, without the reset/ordinary restrictions.
-/
noncomputable section
namespace Twin
namespace Trace

variable {I M K L D : Type} {d : Hist I → ℝ} {e : ℝ}

def fits (d : Hist I → ℝ) (M K L : Type) (e : ℝ) :=
  ∃ C : Machine I M K L, ∀ w, passes (d w) (C.row w) e

theorem run_same (C : Machine I M K L) {w v : Hist I} (h : C.run w = C.run v) (u : Hist I) :
    C.run (u ++ w) = C.run (u ++ v) := by
  induction u with
  | nil => exact h
  | cons a u ih => rw [List.cons_append,List.cons_append,Machine.run,Machine.run,ih]

def need (x e : ℝ) (b : Bool) := if b then e < 3/256*x else e < 3/256*(-x)

theorem forced {x : ℝ} (hx : mild x) (he : e < 1/16) {R : Row} (hp : passes x R e)
    {b : Bool} (hb : need x e b) (z : Bool) : R.cmd z = (z,b) := by
  have hc := normalized hx he hp
  have hh := (exact_formula hc x).2.symm.trans_le (hp true)
  apply Prod.ext (hc.1 z)
  change (R.cmd z).2 = b
  cases b <;> cases z <;> cases h₀ : (R.cmd false).2 <;> cases h₁ : (R.cmd true).2 <;>
    norm_num [h₀,h₁,need,fee] at hb hh ⊢ <;>
    linarith only [hb,hh,le_abs_self x,neg_le_abs x,le_max_left x 0,le_max_left (-x) 0,le_max_right x 0,le_max_right (-x) 0]

theorem distinguish [Fintype M] [Fintype D] (hd : ∀ w, mild (d w)) (he : e < 1/16)
    (h : fits d M K L e) (encode : D → Hist I)
    (separate : ∀ i j, i ≠ j → ∃ u b,
      need (d (u ++ encode i)) e b ∧ need (d (u ++ encode j)) e (!b)) :
    Fintype.card D ≤ Fintype.card M := by
  obtain ⟨C,hC⟩ := h
  apply Fintype.card_le_of_injective (fun i => C.run (encode i))
  intro i j hij
  by_contra hn
  obtain ⟨u,b,hb,hb'⟩ := separate i j hn
  have hi := forced (hd _) he (hC _) hb false
  have hj := forced (hd _) he (hC _) hb' false
  have hh : C.run (u ++ encode i) = C.run (u ++ encode j) := run_same C hij u
  unfold Machine.row at hi hj
  rw [hh] at hi
  have hg : b = !b := congrArg Prod.snd (hi.symm.trans hj)
  cases b <;> contradiction

theorem libraries [Fintype M] [Fintype K] [Fintype L]
    (hd : ∀ w, mild (d w)) (he : e < 1/16) (h : fits d M K L e)
    (extremes : ∀ b, ∃ w, need (d w) e b) :
    4 ≤ Fintype.card K ∧ 4 ≤ Fintype.card L := by
  obtain ⟨C,hC⟩ := h
  choose v hv using extremes
  let f (p : Pair) := C.send (C.run (v p.2)) p.1
  have hl : Function.LeftInverse C.act f :=
    fun p => forced (hd _) he (hC _) (hv p.2) p.1
  exact ⟨by simpa [Pair] using Fintype.card_le_of_injective f hl.injective,
    (machine_slots (normalized (hd []) he (hC []))).2.2⟩

structure SignWriter (I D : Type) where
  init : D
  step : D → Option I → D
  bit : D → Bool

def SignWriter.run (W : SignWriter I D) : Hist I → D
  | [] => W.init
  | a :: w => W.step (W.run w) a

def SignWriter.good (W : SignWriter I D) (d : Hist I → ℝ) :=
  ∀ w, fee (d w) (W.bit (W.run w)) = 0

theorem realize (W : SignWriter I D) (hg : W.good d)
    (i : D ↪ M) (j : Cmd ↪ K) (k : Pair ↪ L) (he : 0 ≤ e) : fits d M K L e := by
  let _ : Nonempty D := ⟨W.init⟩
  let C : Machine I M K L := {
    init := i W.init
    step := fun m a => i (W.step (Function.invFun i m) a)
    send := fun m z => j (z,W.bit (Function.invFun i m))
    act := Function.invFun j
    save := fun a y => k ((Function.invFun j a).1,y)
    read := fun r q => bit q (Function.invFun k r).1 (Function.invFun k r).2 }
  have hi := Function.leftInverse_invFun i.injective
  have hj := Function.leftInverse_invFun j.injective
  have hk := Function.leftInverse_invFun k.injective
  have hr (w : Hist I) : C.run w = i (W.run w) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [Machine.run,ih,SignWriter.run]
      change i (W.step (Function.invFun i (i (W.run w))) a) = _
      rw [hi]
  refine ⟨C,fun w => ?_⟩
  have hs : C.row w = completeRow (fun _ => W.bit (W.run w)) := by
    unfold Machine.row
    rw [hr]
    simp only [C,hi _,hj _,hk _]
    rfl
  rw [hs]
  obtain ⟨h₁,h₂⟩ := exact_formula (complete_correct fun _ => W.bit (W.run w)) (d w)
  intro q
  cases q
  · exact h₁.trans_le he
  rw [h₂]
  simp [completeRow,hg w,he]

theorem exact_resources [Fintype M] [Fintype K] [Fintype L] [Fintype D]
    (hd : ∀ w, mild (d w)) (he : e < 1/16) (hn : 0 ≤ e)
    (W : SignWriter I D) (hg : W.good d)
    (extremes : ∀ b, ∃ w, need (d w) e b) (encode : D → Hist I)
    (separate : ∀ i j, i ≠ j → ∃ u b,
      need (d (u ++ encode i)) e b ∧ need (d (u ++ encode j)) e (!b)) :
    fits d M K L e ↔ Fintype.card D ≤ Fintype.card M ∧
    4 ≤ Fintype.card K ∧ 4 ≤ Fintype.card L := by
  constructor
  · exact fun h => ⟨distinguish hd he h encode separate,libraries hd he h extremes⟩
  rintro ⟨hm,hk,hl⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hm
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Cmd ≤ Fintype.card K by simpa [Cmd])
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Pair ≤ Fintype.card L by simpa [Pair])
  exact realize W hg i j k hn

end Trace
end Twin

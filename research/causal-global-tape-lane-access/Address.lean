import Duty
namespace Probe
open TapeGap Weave
noncomputable section
variable {U : Type} {d n t : ℕ}

/-- This address is a proof device; the stationary machine only sees the queue. -/
def laneAt (t : ℕ) (i : Fin d) : Fin d :=
  ⟨(t+i.val)%d,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem lane_period (i : Fin d) (h : d≤t) : laneAt (t-d) i=laneAt t i := by
  apply Fin.ext
  change (t-d+i.val)%d=(t+i.val)%d
  calc
    _ = (t-d+i.val+d)%d := (Nat.add_mod_right _ _).symm
    _ = _ := by rw [show t-d+i.val+d=t+i.val by omega]

theorem queue_after (D : Rule U) (z : Queue U d) (a : Fin d → Letter) (_l : t≤d) :
    List.ofFn (walk (rotateOne D) z ((List.ofFn a).take t)) =
    (List.ofFn z).drop t ++ List.zipWith D ((List.ofFn z).take t) ((List.ofFn a).take t) :=
  unroll _ _ _ _ _ (by simp) (List.take_append_drop ..).symm

theorem slot (D : Rule U) (z : Queue U d) (a : Fin d → Letter) (l : t≤d) (i : Fin d) :
    walk (rotateOne D) z ((List.ofFn a).take t) i =
    if i.val<d-t then z (laneAt t i) else D (z (laneAt t i)) (a (laneAt t i)) := by
  let q := walk (rotateOne D) z ((List.ofFn a).take t)
  have read : q i=(List.ofFn q)[i.val]'(by simp) := by rw [List.getElem_ofFn]
  change q i=_
  rw [read]
  unfold q
  have e := queue_after D z a l
  generalize_proofs pr
  simp only [e]
  split
  · rename_i h
    rw [List.getElem_append_left (by simp;omega),List.getElem_drop,List.getElem_ofFn]
    apply congrArg z
    exact Fin.ext (Nat.mod_eq_of_lt (by omega : t+i.val<d)).symm
  · rename_i h
    rw [List.getElem_append_right (by simp;omega),List.getElem_zipWith,List.getElem_take,
      List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    have le : d≤t+i.val := by omega
    have b : (t+i.val)%d=i.val-((List.ofFn z).drop t).length := by
      rw [List.length_drop,List.length_ofFn,Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by omega)]
      omega
    exact congrArg₂ D (congrArg z (Fin.ext b.symm)) (congrArg a (Fin.ext b.symm))

theorem address (D : Rule U) (xs ys : Rows d) (nxy : xs.length=ys.length)
    (z w : Queue U d) (i : Fin d) (t : ℕ) (l : t≤xs.length*d)
    (start : z (laneAt t i)=w (laneAt t i)) (same : col xs (laneAt t i)=col ys (laneAt t i)) :
    walk (rotateOne D) z ((serial xs).take t) i =
      walk (rotateOne D) w ((serial ys).take t) i := by
  induction xs generalizing ys z w t with
  | nil =>
    have a : t=0 := by simpa using l
    have b : laneAt 0 i=i := Fin.ext (by simp [laneAt,Nat.mod_eq_of_lt i.isLt])
    subst t;simpa [b,walk] using start
  | cons a xs ih =>
    cases ys with
    | nil => simp at nxy
    | cons b ys =>
      have h : a (laneAt t i)=b (laneAt t i) ∧
          col xs (laneAt t i)=col ys (laneAt t i) := List.cons.inj same
      change walk (rotateOne D) z ((List.ofFn a++serial xs).take t) i=
        walk (rotateOne D) w ((List.ofFn b++serial ys).take t) i
      by_cases q : t≤d
      · rw [List.take_append_of_le_length (by simpa using q),
          List.take_append_of_le_length (by simpa using q),slot _ _ _ q,slot _ _ _ q,start,h.1]
      · rw [List.take_append,List.take_append,
          List.take_of_length_le (l:=List.ofFn a) (by simp;omega),List.take_of_length_le (l:=List.ofFn b) (by simp;omega),
          List.length_ofFn,List.length_ofFn,walk_join,walk_join,round_done,round_done]
        rw [List.length_cons,Nat.succ_mul] at l
        apply ih _ (Nat.succ.inj nxy) _ _ _ (by omega)
        · rw [lane_period i (by omega),start,h.1]
        · rw [lane_period i (by omega)];exact h.2

#print axioms lane_period
#print axioms queue_after
#print axioms slot
#print axioms address
end
end Probe

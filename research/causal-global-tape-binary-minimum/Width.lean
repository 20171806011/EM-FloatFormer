import Mathlib.Tactic.IntervalCases
import Bound
import Gap
import Mathlib.Data.Fintype.Pi

namespace Separation
open Letter Name Dimension
noncomputable section

variable {U : Type} {j r L n : ℕ} {h : 4≤L} {f : Fin L → Bool}

theorem apart_of_saturated [Fintype U] {P : Script U} (pos : 0<j) (sat : saturated P j r) :
    apart P r := by
  obtain ⟨w,len,dist⟩ := sat
  let g (z : U) := loc P (w z)
  have inj : Function.Injective g := by
    intro a b eq
    by_contra ne
    obtain ⟨x,_,q⟩ := dist a b ne
    apply q
    unfold target
    rw [loc_join _ (by rw [len];omega),loc_join _ (x:=w b) (by rw [len];omega)]
    exact congrArg (fun z => P.out (walk P.next z x)) eq
  have surj := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩).2
  intro a b ne
  obtain ⟨c,rfl⟩ := surj a
  obtain ⟨d,rfl⟩ := surj b
  obtain ⟨x,l,q⟩ := dist c d (fun e => ne (congrArg g e))
  unfold target at q
  rw [loc_join _ (by rw [len];omega),loc_join _ (x:=w d) (by rw [len];omega)] at q
  exact ⟨x,l,q⟩

def moves : Word → ℕ
  | [] => 0
  | C::w => moves w+1
  | S::w => moves w

theorem moves_le (w : Word) : moves w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a t ih => cases a <;> simp [moves] <;> omega

theorem local_walk (i : Fin L) (x : Word) (pos : 0 < i.val) (room : i.val+x.length<L) :
    walk base (clock i) x=clock (rot i (moves x)) := by
  induction x generalizing i with
  | nil =>
    have eq : rot i 0=i := Fin.ext (by simp [rot,Nat.mod_eq_of_lt i.isLt])
    rw [moves,eq];rfl
  | cons a t ih =>
    rw [List.length_cons] at room
    cases a with
    | C =>
      have ri : (rot i 1).val=i.val+1 := Nat.mod_eq_of_lt (by omega)
      rw [walk,base,ih (rot i 1) (by omega) (by omega),rotate,moves,Nat.add_comm 1]
    | S =>
      rw [walk,base,ite_eq_right pos.ne',moves]
      exact ih i pos (by omega)

/-- No marking or minimum code assumption on the ring. -/
theorem capacity (sep : apart (script h f) r) : L≤2^(r+1)+(r+1) := by
  let i (z : Fin (L-(r+1))) : Fin L := ⟨z.val+1,by omega⟩
  let g (z : Fin (L-(r+1))) (k : Fin (r+1)) := f (rot (i z) k.val)
  have inj : Function.Injective g := by
    intro a b eq
    by_contra ne
    have q : (clock (i a) : Name L)≠clock (i b) := by
      intro e
      exact ne (Fin.ext (Nat.succ.inj (congrArg Fin.val (Name.clock.inj e))))
    obtain ⟨w,l,diff⟩ := sep _ _ q
    have t (z : Fin (L-(r+1))) := local_walk (i z) w (by simp [i])
      (by change z.val+1+w.length<L;omega)
    apply diff
    change (script h f).out (walk base (clock (i a)) w)=(script h f).out (walk base (clock (i b)) w)
    rw [t a,t b]
    exact congrFun eq ⟨moves w,by have m := moves_le w;omega⟩
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
  omega

theorem gate (len : 2≤n) (cap : L≤2^(n-2+1)+(n-2+1))
    (ratio : 11392*n<15*L) : 15≤n ∧ 11393≤L := by
  have z : 15≤n := by
    by_contra! sm
    interval_cases n <;> norm_num at cap <;> omega
  exact ⟨z,by omega⟩

/-- Within this exact ring/reset model, only the third saturated layer
    is needed for the lower bound, even if the decoder colors are arbitrary. -/
theorem minimum {p : ℝ} {lo : 0≤p} {hi : p≤1} (len : 2≤n)
    (sat : saturated (script h f) (L+3) (n-2))
    (good : 99/100 ≤ mass (law p lo hi) (L+1+n) (global h f)) :
    15≤n ∧ 11395≤Fintype.card (Name L) := by
  have cap := capacity (apart_of_saturated (by omega) sat)
  rw [probability] at good
  have z := gate len cap (necessary_ratio (by linarith) (by linarith) good)
  rw [count_names]
  omega

#print axioms apart_of_saturated
#print axioms moves_le
#print axioms local_walk
#print axioms capacity
#print axioms gate
#print axioms minimum
end
end Separation

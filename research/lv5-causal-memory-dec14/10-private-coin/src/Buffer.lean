import Probe

/-! Online compiler. One finite private startup seed is charged within
the same old label. No hidden clock; there is no word argument to push,
readBack, issue, save or decode. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring
variable {b t n : ℕ} {S J : Type}

abbrev Digits (b : ℕ) := Fin b → Bool

structure Code (b : ℕ) (S J : Type) where
  enc : S → Digits b → J
  dec : S → J → Digits b

abbrev State (b t : ℕ) (S J : Type) := S × Fin b × Digits b × (Fin t → J)

theorem budget [Fintype S] [Fintype J] (b t : ℕ) :
    Fintype.card (State b t S J) =
      Fintype.card S * (b * (2^b * Fintype.card J ^ t)) := by simp [State,Digits]

def slice (w : Word) (start : ℕ) : Digits b := fun i => mark w (start + i.val)

def raw (w : Word) : Digits b := fun i => mark w i.val

def snapshot (C : Code b S J) (hb : 0 < b) (s : S) (w : Word) : State b t S J :=
  (s, ⟨w.length % b, Nat.mod_lt _ hb⟩, raw w,
    fun k => C.enc s (slice w (w.length % b + k.val*b)))

def shunt {A : Type} {l : ℕ} (x : A) (v : Fin l → A) : Fin l → A :=
  fun i => if i.val = 0 then x else v ⟨i.val-1,by omega⟩

def push (C : Code b S J) (hb : 0 < b) (g : State b t S J) (a : Option Unit) :
    State b t S J :=
  let (s,j,r,h) := g
  let r' := shunt a.isSome r
  (s, ⟨(j.val+1) % b,Nat.mod_lt _ hb⟩,r',
    if j.val+1 = b then shunt (C.enc s r') h else h)

theorem raw_next (a : Option Unit) (w : Word) :
    shunt a.isSome (raw w (b:=b)) = raw (a::w) := by
  funext i
  rcases i with ⟨_|i,hi⟩
  · rfl
  rfl

theorem slice_cons (a : Option Unit) (w : Word) (v : ℕ) :
    slice (b:=b) (a::w) (v+1) = slice w v := by
  funext i
  rw [slice,slice,show v+1+i.val = v+i.val+1 by omega]
  rfl

theorem snap_next (C : Code b S J) (hb : 0 < b) (s : S) (a : Option Unit) (w : Word) :
    push C hb (snapshot C hb s w (t:=t)) a = snapshot C hb s (a::w) := by
  simp only [push,snapshot,raw_next,List.length_cons,Nat.mod_add_mod]
  have hm := Nat.mod_lt w.length hb
  by_cases h : w.length % b + 1 = b
  · have j : (w.length + 1) % b = 0 := by rw [← Nat.mod_add_mod,h,Nat.mod_self]
    simp only [ite_eq_left h,j,zero_add,Prod.mk.injEq,true_and]
    funext k
    rcases k with ⟨_|k,hk⟩
    · simp [shunt]
      apply congrArg (C.enc s)
      funext i
      simp [slice,raw]
    simp only [shunt,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    rw [show (k+1)*b = (w.length % b + k*b)+1 by rw [Nat.add_mul,one_mul]; omega,
      slice_cons]
  · have j : (w.length + 1) % b = w.length % b + 1 := by
      rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (show w.length % b +1 < b by omega)]
    simp only [ite_eq_right h,j,Prod.mk.injEq,true_and]
    funext k
    rw [show w.length % b+1+k.val*b = (w.length % b+k.val*b)+1 by omega,slice_cons]

def readBack (C : Code b S J) (hb : 0 < b) (ht : n < t*b)
    (g : State b t S J) : Bool :=
  let (s,j,_,h) := g
  let a := n-j.val
  C.dec s (h ⟨a/b, (Nat.div_lt_iff_lt_mul hb).mpr (by unfold a; omega)⟩) ⟨a%b, Nat.mod_lt _ hb⟩

def device (C : Code b S J) (hb : 0 < b) (ht : n < t*b) (s : S) :
    Machine Unit (State b t S J) Cmd Pair where
  init := snapshot C hb s []
  step := push C hb
  send g z := (z,readBack C hb ht g)
  act := id
  save k y := (k.1,y)
  read l z := bit z l.1 l.2

theorem compiled (C : Code b S J) (hb : 0 < b) (ht : n < t*b) (s : S) (w : Word) :
    (device C hb ht s).run w = snapshot C hb s w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Machine.run,ih]
    exact snap_next _ _ _ _ _

def selected (C : Code b S J) (hb : 0 < b) (ht : n < t*b) (s : S) (w : Word) :=
  readBack C hb ht (snapshot C hb s w)

theorem row_compiled (C : Code b S J) (hb : 0 < b) (ht : n < t*b) (s : S) (w : Word) :
    (device C hb ht s).row w = completeRow (fun _ => selected C hb ht s w) := by
  rw [Machine.row,compiled]
  rfl

theorem addressed (C : Code b S J) (hb : 0 < b) (ht : n < t*b)
    (hn : b ≤ n+1) (w : Word) :
    ∃ (v : Digits b) (i : Fin b), v i = mark w n ∧
       ∀ s : S, selected C hb ht s w = C.dec s (C.enc s v) i := by
  let j := w.length % b
  let a := n-j
  have hj : j ≤ n := by unfold j; have := Nat.mod_lt w.length hb; omega
  refine ⟨slice w (j + a/b*b), ⟨a%b,Nat.mod_lt _ hb⟩,?_,fun s => rfl⟩
  change mark w (j+a/b*b+a%b) = mark w n
  rw [Nat.add_assoc, Nat.mul_comm (a/b),Nat.div_add_mod,show j+a=n by unfold a; omega]

theorem signed_cell (w : Word) {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ q ∧ signal false n q w = sgn (mark w n)*x := by
  obtain ⟨⟨lo,hi⟩,he⟩ := pulse_ok false n w
  simp only [Bool.false_eq_true,ite_false] at he
  rw [signal]
  cases h : mark w n <;> rw [h] at he
  · have hh : pulse false n w ≤ 0 := by
      exact (le_max_left _ _).trans_eq he
    refine ⟨q*(-pulse false n w),mul_nonneg hq (by linarith only [hh]),
       mul_le_of_le_one_right hq (by linarith only [lo]),?_⟩
    simp [sgn]
  have hh : -pulse false n w ≤ 0 := (le_max_left _ _).trans_eq he
  exact ⟨q*pulse false n w,mul_nonneg hq (by linarith only [hh]),
    mul_le_of_le_one_right hq hi,by simp [sgn]⟩

theorem online [Fintype S] (C : Code b S J) (hb : 0 < b) (ht : n < t*b)
    (hn : b ≤ n+1) {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (mass : S → ℝ)
    (hC : ∀ (v : Digits b) i, ∑ s, mass s * miss (v i) (C.dec s (C.enc s v) i) ≤ p)
    (w : Word) (ask : Bool) :
    (∑ s, mass s * excess (signal false n q w) ((device C hb ht s).row w) ask)
      ≤ scale*q*p := by
  obtain ⟨x,hx,hu,hd⟩ := signed_cell w hq n
  obtain ⟨v,i,hv,hi⟩ := addressed C hb ht hn w
  simp only [hd,←hv,row_compiled,hi]
  cases ask
  · simp only [(attained _ _ hx).1,mul_zero,Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg scale_pos.le hq) hp
  simp only [(attained _ _ hx).2]
  calc
    _ = scale*x*(∑ s, mass s * miss (v i) (C.dec s (C.enc s v) i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ scale*x*p := mul_le_mul_of_nonneg_left (hC v i) (mul_nonneg scale_pos.le hx)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu scale_pos.le) hp

end Coins
end Twin

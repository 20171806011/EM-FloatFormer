import Packing
namespace Timing
open Finset
open scoped Classical

abbrev Addr (k : ℕ) := Fin k → Bool
abbrev Writer (k H : ℕ) := Fin k → Tree (Fin H) (Bool → Fin H)

variable {k H W q : ℕ}

theorem address_count (k : ℕ) : Fintype.card (Addr k)=2^k := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

/-- Only the board and public tick persist. The board is probed first;
the response-dependent leaf then maps this tick's fresh bit to a site. -/
def history (w : Writer k H) (x : Addr k) : ℕ → Finset (Fin H)
  | 0 => ∅
  | t+1 =>
    let B := history w x t
    if h : t<k then insert (((w ⟨t,h⟩).out (sense B)) (x ⟨t,h⟩)) B else B

def action (w : Writer k H) (x : Addr k) (i : Fin k) :=
  ((w i).out (sense (history w x i.val))) (x i)

def toll (w : Writer k H) (x : Addr k) (i : Fin k) :=
  (w i).cost (sense (history w x i.val))

def Pays (w : Writer k H) (W : ℕ) := ∀ x,∑ i, toll w x i ≤ W
def cut (w : Writer k H) (x : Addr k) := history w x k

def pipeline (w : Writer k H) (p : Tree (Fin H) (Addr k)) : Code (Addr k) Unit H :=
  ⟨cut w,fun _ => (),fun _ => p⟩

def Routed (k H W q : ℕ) := ∃ (w : Writer k H) (p : Tree (Fin H) (Addr k)),
  Pays w W ∧ Fits (pipeline w p) k q

variable {w : Writer k H} {p : Tree (Fin H) (Addr k)}

theorem update (w : Writer k H) (x : Addr k) (i : Fin k) :
    history w x (i.val+1)=insert (action w x i) (history w x i.val) := by
  rw [history]
  simp only [i.isLt,dite_eq_left]
  rfl

theorem membership (w : Writer k H) (x : Addr k) {t : ℕ} (ht : t≤k) (a : Fin H) :
    a∈history w x t ↔ ∃ i : Fin k,i.val<t ∧ action w x i=a := by
  induction t with
  | zero => simp [history]
  | succ t ih =>
    let j : Fin k := ⟨t,ht⟩
    rw [show history w x (t+1)=_ from update w x j,mem_insert,ih (by omega : t≤k)]
    constructor
    · rintro (r|⟨i,h,e⟩)
      · exact ⟨j,Nat.lt_succ_self _,r.symm⟩
      exact ⟨i,by omega,e⟩
    rintro ⟨i,h,e⟩
    by_cases u : i.val=t
    · have r : i=j := Fin.ext u
      exact Or.inl (by rw [←r,e])
    exact Or.inr ⟨i,by omega,e⟩

theorem physical (w : Writer k H) (x : Addr k) :
    cut w x=univ.image (action w x) := by
  ext a
  rw [cut,membership _ _ (le_refl k),mem_image]
  simp only [Fin.isLt,mem_univ,true_and]

theorem inject_actions (ok : Fits (pipeline w p) k q) (x : Addr k) :
    Function.Injective (action w x) := by
  have sz : (cut w x).card=k := ok.cut x
  rw [physical] at sz
  apply Set.injOn_univ.mp
  rw [← coe_univ]
  apply card_image_iff.mp
  rw [sz,card_univ,Fintype.card_fin]

theorem fresh (ok : Fits (pipeline w p) k q) (x : Addr k) (i : Fin k) :
    action w x i∉history w x i.val := by
  rw [membership _ _ i.isLt.le]
  rintro ⟨j,h,e⟩
  exact (ne_of_lt h) (congrArg Fin.val (inject_actions ok x e))

theorem inject_cut (ok : Fits (pipeline w p) k q) :
    Function.Injective (cut w) := board_separates ok

theorem must_read (ok : Fits (pipeline w p) k q) : k≤q := by
  have a := any_queries ok
  rw [address_count,Fintype.card_unit,one_mul] at a
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp a

theorem forward {x y : Addr k} {t : ℕ} (ht : t≤k)
    (past : ∀ i : Fin k,i.val<t → x i=y i) :
    history w x t=history w y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let j : Fin k := ⟨t,ht⟩
    have e := ih (by omega) (fun i h => past i (by omega))
    have r := past j (Nat.lt_succ_self _)
    rw [show history w x (t+1)=_ from update w x j,
        show history w y (t+1)=_ from update w y j]
    unfold action
    rw [show history w x j.val=history w y j.val from e,r]

theorem coalesce {x y : Addr k} {t : ℕ} (ht : t≤k)
    (same : history w x t=history w y t)
    (future : ∀ i : Fin k,t≤i.val → x i=y i) : cut w x=cut w y := by
  have prop : ∀ n,t≤n → n≤k → history w x n=history w y n := by
    intro n
    induction n with
    | zero => intro a _;rw [show t=0 by omega] at same;exact same
    | succ n ih =>
      intro a h
      by_cases r : t=n+1
      · rw [r] at same;exact same
      let j : Fin k := ⟨n,h⟩
      have e : history w x j.val=history w y j.val := ih (by omega) (by omega)
      rw [show history w x (n+1)=_ from update w x j,
          show history w y (n+1)=_ from update w y j]
      unfold action
      rw [e,future j (show t≤n by omega)]
  exact prop k ht le_rfl

#print axioms address_count
#print axioms update
#print axioms membership
#print axioms physical
#print axioms inject_actions
#print axioms fresh
#print axioms inject_cut
#print axioms must_read
#print axioms forward
#print axioms coalesce
end Timing

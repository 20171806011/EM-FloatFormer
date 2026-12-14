import WordBudget
namespace ScratchComposition
set_option maxHeartbeats 15000000
set_option maxRecDepth 50000

/-- Adjacent pads on a fixed admitted cache fiber must get different labels. -/
theorem conflicting_pads {X Pad Y RunState Query Reply : Type}
    (admitted : X → Prop) (masked : X → Pad → Y) (accept : Pad → RunState)
    (output : RunState → Y → Query → Reply) (target : X → Query → Reply)
    (hsep : ∀ x y, (∀ q, target x q = target y q) → x=y)
    (h : ∀ x p q, admitted x → output (accept p) (masked x p) q = target x q)
    (u v : Pad)
    (edge : ∃ x y, admitted x ∧ admitted y ∧ x≠y ∧ masked x u = masked y v) :
    accept u≠accept v := by
  rintro hc
  obtain ⟨x,y,hx,hy,hd,hm⟩ := edge
  apply hd
  apply hsep
  intro q
  rw [←h x u q hx,←h y v q hy,hc,hm]

def reducedXor {n : Nat} (x z : Fin (2^n)) : Fin (2^n) :=
  ⟨(x.val ^^^ z.val) % 2^n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def inFibre (x : Fin 16) : Bool :=
  x.val <= 5 || x.val == 8 || x.val == 10

def maskedBy (x z : Fin 16) : Fin 16 := reducedXor (n:=4) x z

theorem two_balanced_fibres :
    ((List.finRange 16).filter inFibre).length = 8 := by decide +kernel

theorem complement_balanced :
    ((List.finRange 16).filter (fun x => !(inFibre x))).length = 8 := by decide +kernel

theorem obstruct_three : ∀ (c : Bool) (keep : Fin 16), keep.val ≠ 15 →
    ∃ x y : Fin 16, inFibre x=c ∧ inFibre y=c ∧ x≠y ∧
      (x.val &&& keep.val) = (y.val &&& keep.val) := by
  decide +kernel

theorem full_pad_clique : ∀ (c : Bool) (u v : Fin 16), u≠v →
    ∃ x y : Fin 16, inFibre x=c ∧ inFibre y=c ∧ x≠y ∧ maskedBy x u = maskedBy y v := by
  decide +kernel

theorem four_pad_words_required {M : Nat} (c : Bool) (encode : Fin 16 → Fin M)
    (out : Fin M → Fin 16 → Fin 16)
    (h : ∀ x p, inFibre x=c → out (encode p) (maskedBy x p)=x) :
    16≤M := by
  apply fin_inj_count encode
  intro u v hu
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,y,hx,hy,hneq,hm⟩ := full_pad_clique c u v hn
  apply hneq
  rw [←h x u hx,←h y v hy,hu,hm]

theorem four_pads_suffice : ∀ x p : Fin 16, maskedBy (maskedBy x p) p = x := by
  decide +kernel

def low3 (x : Fin 16) : Fin 8 := ⟨x.val%8,Nat.mod_lt _ (by decide)⟩
def high1 (x : Fin 16) : Bool := x.val >= 8

def restore (c : Bool) (u : Fin 8) : Fin 16 :=
  ⟨(if c then 8 else 0)+u.val,by
    have := u.isLt
    cases c <;> simp <;> omega⟩

theorem linear_cache_three_reads : ∀ x : Fin 16, ∀ z : Fin 8,
    restore (high1 x) (reducedXor (n:=3) (reducedXor (n:=3) (low3 x) z) z) = x := by
  decide +kernel

end ScratchComposition

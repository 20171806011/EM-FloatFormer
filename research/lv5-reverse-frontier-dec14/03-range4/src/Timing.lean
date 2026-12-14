import Order

/-! Early feedback (second cut adaptive, last cut fixed) with three residual labels.
    Keep the two extra coordinates to detect a tie on the SECOND-order coefficient. -/
namespace RF4
open Width

def mirror (u : V) : V :=
   ⟨u.k0,u.k1,u.k2,u.k3,64*u.k2+u.k0,64*u.k2+u.k1⟩

def mirrored (u : Cell) : Cell := fun k t =>
   let v := u k t
   ⟨mirror v.q0,mirror v.q1,mirror v.q2,mirror v.q3⟩

theorem mirrorPlus (u v : V) : mirror (plus u v) = plus (mirror u) (mirror v) := by
   simp only [mirror,plus,Nat.mul_add]
   congr 1 <;> omega

theorem mirrorValue (u : Cell) (h : Tail) :
    single (mirrored u) h = mirror (single u h) := by
  simp only [single,mirrored,mirrorPlus]
  cases h.neg <;> cases h.pos <;> rfl

theorem mirrorScore (i j k : Cut) (u v w z : Tail) :
    mirror (score ⟨i,j,k,u,v,w,z⟩) =
      fourSum (mirrored (line i j false false)) (mirrored (line i j false true))
              (mirrored (line i k true false)) (mirrored (line i k true true))
              u v w z := by
  simp only [score,fourSum,mirrorValue,mirrorPlus]

def ternary (g : Cell → V) (p q r s : Cell) : V :=
   meet (meet (plus (g (merge p q)) (plus (g r) (g s))) (plus (g (merge p r)) (plus (g q) (g s))))
   (meet (meet (plus (g (merge p s)) (plus (g q) (g r))) (plus (g (merge q r)) (plus (g p) (g s))))
         (meet (plus (g (merge q s)) (plus (g p) (g r))) (plus (g (merge r s)) (plus (g p) (g q)))))

theorem ternaryLower (p q r s : Cell) {u v w z : Tail} {D : Book} {mode : Option Cut}
   (hu : allowed D mode u) (hv : allowed D mode v)
   (hw : allowed D mode w) (hz : allowed D mode z)
   (h : holds w3 u v w z = true) :
   le (ternary (localCost D mode) p q r s) (fourSum p q r s u v w z) := by
   simp only [holds, decide_eq_true_eq] at h
   unfold ternary
   rcases h with h | h | h | h | h | h
   · have h' := lePlus (localLower (merge p q) hu) (lePlus (localLower r hw) (localLower s hz))
     apply chain (chain (leLeft _ _) (leLeft _ _))
     rw [←h]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower (merge p r) hu) (lePlus (localLower q hv) (localLower s hz))
     apply chain (chain (leLeft _ _) (leRight _ _))
     rw [←h]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower (merge p s) hu) (lePlus (localLower q hv) (localLower r hw))
     apply chain (chain (leRight _ _) (chain (leLeft _ _) (leLeft _ _)))
     rw [←h]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower (merge q r) hv) (lePlus (localLower p hu) (localLower s hz))
     apply chain (chain (leRight _ _) (chain (leLeft _ _) (leRight _ _)))
     rw [←h]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower (merge q s) hv) (lePlus (localLower p hu) (localLower r hw))
     apply chain (chain (leRight _ _) (chain (leRight _ _) (leLeft _ _)))
     rw [←h]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower (merge r s) hw) (lePlus (localLower p hu) (localLower q hv))
     apply chain (chain (leRight _ _) (chain (leRight _ _) (leRight _ _)))
     rw [←h]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'

def earlyTarget : V := ⟨0,9,34,32,2177,2186⟩

def checkEarly (i j k n : Cut) : Bool :=
   test earlyTarget
    (ternary (localCost .all (some n))
      (mirrored (line i j false false)) (mirrored (line i j false true))
      (mirrored (line i k true false)) (mirrored (line i k true true)))

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem checkTiming : cuts (fun i => cuts (fun j => cuts (fun k => cuts (checkEarly i j k))))
  = true := by decide +kernel

def early (T : Tree) : Prop := T.p.cut=T.q.cut ∧ T.q.cut=T.r.cut ∧ T.r.cut=T.s.cut
def late (T : Tree) : Prop := T.left=T.right

theorem earlyBound {T : Tree} {B : Book} (h : fits true w3 w4 true B T) (he : early T) :
    le earlyTarget (mirror (score T)) := by
   rcases T with ⟨i,j,k,u,v,w,z⟩
   rcases h with ⟨_,hL,hu,hv,hw,hz,hK,_,_⟩
   dsimp only at hu hv hw hz hK
   have hd : B = .all := by cases B <;> simp_all only [Book.width, reduceCtorEq]
   subst B
   unfold early at he
   dsimp only at he
   obtain ⟨hp,hq,hr⟩ := he
   have ha : allowed .all (some u.cut) u := ⟨hu,Or.inr rfl⟩
   have hb : allowed .all (some u.cut) v := ⟨hv,Or.inr (congrArg some hp)⟩
   have hf : allowed .all (some u.cut) w := ⟨hw,Or.inr (congrArg some (hp.trans hq))⟩
   have hg : allowed .all (some u.cut) z := ⟨hz,Or.inr (congrArg some ((hp.trans hq).trans hr))⟩
   have hh := cutsTrue (cutsTrue (cutsTrue (cutsTrue checkTiming i) j) k) u.cut
   unfold checkEarly at hh
   rw [mirrorScore]
   exact chain (ofTest hh) (ternaryLower _ _ _ _ ha hb hf hg hK)

theorem earlyEither {T : Tree} {B : Book} (h : fits true w3 w4 true B T) (he : early T) :
    le (small 0 9 35) (score T) ∨ le (small 1 10 34) (score T) := by
  have hb := earlyBound h he
  simp only [mirror,earlyTarget,small,le] at hb ⊢
  by_cases h₂ : (score T).k2 = 34
  · right
    repeat' first | constructor | omega
  · left
    repeat' first | constructor | omega

open Cut Digit

def highThree : Tree := ⟨mid,mid,mid, ⟨hi,a,b⟩, ⟨hi,a,d⟩, ⟨hi,a,d⟩, ⟨hi,c,d⟩⟩
def earlyThree : Tree := ⟨mid,lo,hi, ⟨mid,a,a⟩, ⟨mid,b,d⟩, ⟨mid,a,c⟩, ⟨mid,b,d⟩⟩
def lateThree : Tree := ⟨mid,mid,mid, ⟨lo,a,b⟩, ⟨hi,a,d⟩, ⟨hi,a,d⟩, ⟨hi,c,d⟩⟩
def earlyFour : Tree := ⟨mid,lo,hi, ⟨mid,a,a⟩, ⟨mid,b,d⟩, ⟨mid,a,c⟩, ⟨mid,d,d⟩⟩
def earlyTwo : Tree := ⟨mid,lo,hi, ⟨mid,a,c⟩, ⟨mid,b,d⟩, ⟨mid,a,c⟩, ⟨mid,b,d⟩⟩
def lateTwo : Tree := ⟨mid,mid,mid, ⟨lo,a,b⟩, ⟨hi,c,d⟩, ⟨lo,a,b⟩, ⟨hi,c,d⟩⟩

instance (T : Tree) : Decidable (early T) := by unfold early; infer_instance
instance (T : Tree) : Decidable (late T) := by unfold late; infer_instance

theorem earlyWitnesses :
    (fits true w2 w4 true .all earlyTwo ∧ early earlyTwo ∧ score earlyTwo=liftV 0 10 36 32) ∧
    (fits true w3 w4 true .all earlyThree ∧ early earlyThree ∧ score earlyThree=liftV 0 9 35 32) ∧
    (fits true w3 w4 true .all highThree ∧ early highThree ∧ score highThree=liftV 1 10 34 32) ∧
    (fits true w4 w4 true .all earlyFour ∧ early earlyFour ∧ score earlyFour=liftV 0 8 34 32)
    := by decide +kernel

theorem lateWitnesses :
    (fits true w2 w4 true .all lateTwo ∧ late lateTwo ∧ score lateTwo=liftV 0 10 36 32) ∧
    (fits true w3 w4 true .all lateThree ∧ late lateThree ∧ score lateThree=liftV 0 8 34 32) ∧
    (fits true w4 w4 true .all lateThree ∧ late lateThree ∧ score lateThree=liftV 0 8 34 32)
    := by decide +kernel

end RF4

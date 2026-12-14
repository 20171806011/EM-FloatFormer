import Oracle

namespace RF4
open Width Cut

def le (u v : V) : Prop :=
   u.k0 ≤ v.k0 ∧ u.k1 ≤ v.k1 ∧ u.k2 ≤ v.k2 ∧ u.k3 ≤ v.k3 ∧
   u.z1 ≤ v.z1 ∧ u.z2 ≤ v.z2

theorem ofTest {u v : V} (h : test u v = true) : le u v := by
   simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
   exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem reflV (u : V) : le u u := by simp [le]

theorem chain {u v w : V} (h1 : le u v) (h2 : le v w) : le u w := by
  simp only [le] at *
  constructor <;> repeat' first | constructor | omega

theorem lePlus {u v w z : V} (h1 : le u v) (h2 : le w z) : le (plus u w) (plus v z) := by
  simp only [le, plus] at *
  constructor <;> repeat' first | constructor | omega

theorem leLeft (u v : V) : le (meet u v) u := by
  simp [le, meet, Nat.min_le_left]

theorem leRight (u v : V) : le (meet u v) v := by
  simp [le, meet, Nat.min_le_right]

theorem plusAssoc (u v w : V) : plus (plus u v) w = plus u (plus v w) := by
  simp only [plus, Nat.add_assoc]

theorem plusComm (u v : V) : plus u v = plus v u := by
  simp only [plus, Nat.add_comm]

theorem plusLeftComm (u v w : V) : plus u (plus v w) = plus v (plus u w) := by
  simp only [plus, Nat.add_left_comm]

theorem quadReadMerge (u v : Quad) (x : Digit) :
    (u.merge v).read x = plus (u.read x) (v.read x) := by cases x <;> rfl

theorem singleMerge (u v : Cell) (h : Tail) :
    single (merge u v) h = plus (single u h) (single v h) := by
  simp only [single, merge, quadReadMerge, plusAssoc, plusLeftComm]

theorem bookBest (B : Book) (x : Digit) (q : Quad) (hx : B.accept x = true) :
    le (B.minimize q) (q.read x) := by
  cases B with
  | one i =>
    simp [Book.accept] at hx
    subst x; exact reflV _
  | two i j =>
    simp [Book.accept] at hx
    rcases hx with rfl | rfl
    · exact leLeft _ _
    · exact leRight _ _
  | three i j k =>
    simp [Book.accept] at hx
    rcases hx with rfl | rfl | rfl
    · exact leLeft _ _
    · exact chain (leRight _ _) (leLeft _ _)
    · exact chain (leRight _ _) (leRight _ _)
  | all =>
    cases x
    · exact chain (leLeft _ _) (leLeft _ _)
    · exact chain (leLeft _ _) (leRight _ _)
    · exact chain (leRight _ _) (leLeft _ _)
    · exact chain (leRight _ _) (leRight _ _)

def allowed (D : Book) (mode : Option Cut) (t : Tail) : Prop :=
   approved D t ∧ (mode = none ∨ mode = some t.cut)

theorem localLower (u : Cell) {D : Book} {mode : Option Cut} {t : Tail}
   (ht : allowed D mode t) :
   le (localCost D mode u) (single u t) := by
   have hi : le (rule u D t.cut) (single u t) :=
     lePlus (bookBest D _ _ ht.1.1) (bookBest D _ _ ht.1.2)
   rcases ht.2 with hm | hm
   · rw [hm]
     apply chain _ hi
     cases t.cut
     · exact leLeft _ _
     · exact chain (leRight _ _) (leLeft _ _)
     · exact chain (leRight _ _) (leRight _ _)
   · rw [hm]
     exact hi

def fourSum (p q r s : Cell) (u v w z : Tail) : V :=
  plus (plus (single p u) (single q v)) (plus (single r w) (single s z))

theorem freeLower (p q r s : Cell) {u v w z : Tail} {D : Book} {mode : Option Cut}
   (hu : allowed D mode u) (hv : allowed D mode v)
   (hw : allowed D mode w) (hz : allowed D mode z) :
   le (freeCost (localCost D mode) p q r s) (fourSum p q r s u v w z) := by
   exact lePlus (lePlus (localLower p hu) (localLower q hv))
                (lePlus (localLower r hw) (localLower s hz))

theorem binaryLower (p q r s : Cell) {u v w z : Tail} {D : Book} {mode : Option Cut}
   (hu : allowed D mode u) (hv : allowed D mode v)
   (hw : allowed D mode w) (hz : allowed D mode z)
   (h : twoGroups u v w z = true) :
   le (binaryCost (localCost D mode) p q r s) (fourSum p q r s u v w z) := by
   simp only [twoGroups, decide_eq_true_eq] at h
   unfold binaryCost
   rcases h with h | h | h | h | h | h | h
   · have h' := lePlus (localLower p hu) (localLower (merge q (merge r s)) hv)
     apply chain (chain (leLeft _ _) (leLeft _ _))
     rw [←h.2, ←h.1]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower q hv) (localLower (merge p (merge r s)) hu)
     apply chain (chain (leLeft _ _) (leRight _ _))
     rw [←h.2, ←h.1]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower r hw) (localLower (merge (merge p q) s) hu)
     apply chain (chain (leRight _ _) (chain (leLeft _ _) (leLeft _ _)))
     rw [←h.2, ←h.1]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower s hz) (localLower (merge (merge p q) r) hu)
     apply chain (chain (leRight _ _) (chain (leLeft _ _) (leRight _ _)))
     rw [←h.2, ←h.1]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower (merge p q) hu) (localLower (merge r s) hw)
     apply chain (chain (leRight _ _) (chain (leRight _ _) (chain (leLeft _ _) (leLeft _ _))))
     rw [←h.2, ←h.1]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower (merge p r) hu) (localLower (merge q s) hv)
     apply chain (chain (leRight _ _) (chain (leRight _ _) (chain (leLeft _ _) (leRight _ _))))
     rw [←h.2, ←h.1]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'
   · have h' := lePlus (localLower (merge p s) hu) (localLower (merge q r) hv)
     apply chain (chain (leRight _ _) (chain (leRight _ _) (leRight _ _)))
     rw [←h.2, ←h.1]
     simpa only [fourSum, singleMerge, plusAssoc, plusLeftComm, plusComm] using h'

theorem cutsTrue {f : Cut → Bool} (h : cuts f = true) (i : Cut) : f i = true := by
   simp only [cuts, Bool.and_eq_true] at h
   cases i
   · exact h.1.1
   · exact h.1.2
   · exact h.2

theorem mergedOneLower (i j k : Cut) {u v w z : Tail} {D : Book}
   (hu : approved D u) (h : holds w1 u v w z = true) (hc : merged1 D i j k = true) :
   le (alone D.width) (score ⟨i,j,k,u,v,w,z⟩) := by
   simp only [holds, decide_eq_true_eq] at h
   have ht : allowed D none u := ⟨hu,Or.inl rfl⟩
   unfold merged1 at hc
   have hi := chain (ofTest hc) (localLower _ ht)
   rw [←h.2.2,←h.2.1,←h.1]
   simpa only [singleMerge,score] using hi

theorem mergedTwoLower (i j : Cut) {u v : Tail} {D : Book} {mode : Option Cut} {target : V}
   (hu : allowed D mode u) (hv : allowed D mode v)
   (hc : merged2 D mode target i j = true) :
   le target (score ⟨i,j,j,u,v,u,v⟩) := by
   unfold merged2 at hc
   have hi := chain (ofTest hc) (lePlus (localLower _ hu) (localLower _ hv))
   simpa only [singleMerge,score, plusAssoc, plusLeftComm, plusComm] using hi

end RF4

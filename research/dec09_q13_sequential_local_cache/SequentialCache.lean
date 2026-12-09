import Std

def support (f : Nat → Int) : List Nat → Int
  | [] => 0
  | a :: t => max (f a) (support f t)

def withoutID (j : Nat) (L : List Nat) : List Nat :=
  L.filter (· != j)

theorem supportNonnegative (f : Nat → Int) (A : List Nat) : 0 ≤ support f A := by
  induction A with
  | nil => exact Int.le_refl _
  | cons h t ih =>
    simp only [support,Int.max_def]
    split <;> omega

theorem supportConcat (f : Nat → Int) (A B : List Nat) :
    support f (A++B)=max (support f A) (support f B) := by
  induction A with
  | nil =>
    simp only [List.nil_append,support,Int.max_def]
    have hh := supportNonnegative f B
    split <;> omega
  | cons h t ih =>
    simp only [List.cons_append,support,ih,Int.max_def]
    repeat first | split | omega

theorem withoutIDAppend (j : Nat) (A B : List Nat) :
    withoutID j (A++B)=withoutID j A ++ withoutID j B := by
  simp [withoutID,List.filter_append]

theorem withoutMissing (j : Nat) (A : List Nat) (hh : j ∉ A) :
    withoutID j A=A := by
  induction A with
  | nil => rfl
  | cons h t ih =>
    simp only [List.mem_cons,not_or] at hh
    have hk : h ≠ j := Ne.symm hh.1
    have hrec := ih hh.2
    simp [withoutID,hk] at hrec ⊢
    exact hrec

theorem wouldDeleteNonincreasing (f : Nat → Int) (j : Nat) (A : List Nat) :
    support f (withoutID j A) ≤ support f A := by
  induction A with
  | nil => exact Int.le_refl _
  | cons h t ih =>
    by_cases h1 : h=j
    · simp only [withoutID,List.filter_cons,h1,bne_self_eq_false,Bool.false_eq_true,if_false,
         support,Int.max_def] at ih ⊢
      split <;> omega
    · have hbool : (h != j) = true := by simp [h1]
      simp only [withoutID,List.filter_cons,hbool,if_true,support,Int.max_def] at ih ⊢
      repeat first | split | omega

theorem twoLayerNumeric (f : Nat → Int) (A B E : List Nat) (d : Int)
    (h : support f (A++B) ≤ support f A + d) :
    support f (A++B) ≤ support f (A++E) + d := by
  rw [supportConcat f A E]
  simp only [Int.max_def]
  split <;> omega

theorem twoLayerLeaveOneOut (f : Nat → Int) (A B E : List Nat) (j : Nat) (d : Int)
    (hA : support f (A++B) ≤ support f A + d)
    (hE : support f B ≤ support f E + d)
    (hBJ : j ∈ A → j ∉ B)
    (hEJ : j ∈ A → j ∉ E) :
    support f (withoutID j (A++B)) ≤ support f (withoutID j (A++E)) + d := by
  by_cases ht : j ∈ A
  · rw [withoutIDAppend, withoutIDAppend, withoutMissing j B (hBJ ht),
          withoutMissing j E (hEJ ht), supportConcat, supportConcat]
    have hd : 0 ≤ d := by
      have hh : support f A ≤ support f (A++B) := by
        rw [supportConcat]
        simp only [Int.max_def]
        split <;> omega
      omega
    simp only [Int.max_def]
    repeat first | split | omega
  · have h0 := wouldDeleteNonincreasing f j (A++B)
    have h1 : support f A ≤ support f (withoutID j (A++E)) := by
      rw [withoutIDAppend,withoutMissing j A ht,supportConcat]
      simp only [Int.max_def]
      split <;> omega
    omega

theorem certifiedDrop (h r hn rn d : Int)
    (hh : -2*d≤hn-h ∧ hn-h≤2*d)
    (hr : -2*d≤rn-r ∧ rn-r≤2*d)
    (ok : 8*d<hn-rn) : 4*d<h-r := by omega

theorem highDropCertified (h r hn rn d : Int)
    (hd : 0<d)
    (hh : -2*d≤hn-h ∧ hn-h≤2*d)
    (hr : -2*d≤rn-r ∧ rn-r≤2*d)
    (ok : 16*d≤h-r) : 8*d<hn-rn := by omega

theorem lowDropNotCertified (h r hn rn d : Int)
    (hh : -2*d≤hn-h ∧ hn-h≤2*d)
    (hr : -2*d≤rn-r ∧ rn-r≤2*d)
    (ok : h-r≤4*d) : hn-rn≤8*d := by omega

def applyLocal (g : Bool) (ds : Int) (uv : Int × Int) : Int × Int :=
  if g then (uv.1,uv.2+ds) else (uv.1+ds,uv.2)

theorem localUntouched (uv : Int × Int) (d : Int) :
    (applyLocal true d uv).1=uv.1 ∧ (applyLocal false d uv).2=uv.2 := by simp [applyLocal]

def outerScore (i : Nat) : Int := if i=0 then 1024 else if i=1 then 1022 else 800
def widerInner (i : Nat) : Int := if i=0 then 1024 else if i=1 then 992 else 800

theorem sameWinnerDifferentMute :
    support outerScore [0,1,2]=support widerInner [0,1,2] ∧
    support outerScore (withoutID 0 [0,1,2])+2=1024 ∧
    support widerInner (withoutID 0 [0,1,2])+32=1024 := by decide

#print axioms supportNonnegative
#print axioms supportConcat
#print axioms withoutIDAppend
#print axioms withoutMissing
#print axioms wouldDeleteNonincreasing
#print axioms twoLayerNumeric
#print axioms twoLayerLeaveOneOut
#print axioms certifiedDrop
#print axioms highDropCertified
#print axioms lowDropNotCertified
#print axioms localUntouched
#print axioms sameWinnerDifferentMute

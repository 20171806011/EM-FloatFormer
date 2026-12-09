import Std
namespace BoundedCorrection

abbrev Scores (m : Nat) := Fin m → Int
def beats (i j : Fin m) (a b : Int) : Prop := b < a ∨ (a = b ∧ i.val < j.val)
def wins (x : Scores m) (k : Fin m) : Prop := ∀ i, i ≠ k → beats k i (x k) (x i)
def penalty (i w : Fin m) : Int := if i.val < w.val then 0 else 1
def gap (x : Scores m) (i w : Fin m) : Int := x w - x i + penalty i w
def cap (h d : Int) := min d (h+1)
def edit (x : Scores m) (j : Fin m) (t : Int) : Scores m :=
  fun i => if i = j then x i + t else x i
def sameCaps (h : Int) (x y : Scores m) (w : Fin m) : Prop :=
  ∀ i, i ≠ w → cap h (gap x i w) = cap h (gap y i w)
def sameReplies (h : Int) (x y : Scores m) : Prop :=
  ∀ j t k, -h ≤ t → t ≤ h → (wins (edit x j t) k ↔ wins (edit y j t) k)

theorem transB (i j k : Fin m) (a b c : Int) :
    beats i j a b → beats j k b c → beats i k a c := by
  simp only [beats]; omega

theorem flipB (i j : Fin m) (ne : i ≠ j) (a b : Int) :
    (¬ beats i j a b) ↔ beats j i b a := by
  have nv : i.val ≠ j.val := fun e => ne (Fin.ext e)
  simp only [beats]; omega

theorem threshold (x : Scores m) (i w : Fin m) (s t : Int) :
    beats i w (x i+s) (x w+t) ↔ gap x i w ≤ s-t := by
  by_cases h : i.val < w.val <;> simp [beats, gap, penalty, h] <;> omega

theorem baseGap (x : Scores m) (hw : wins x w) (ne : i ≠ w) :
    1 ≤ gap x i w := by
  have q := (flipB i w ne (x i) (x w)).mpr (hw i ne)
  have z := threshold x i w 0 0
  simp only [Int.add_zero, Int.sub_zero] at z
  have g : ¬ gap x i w ≤ 0 := fun t => q (z.mpr t)
  omega

theorem capTest (h d t : Int) (ht : t ≤ h) : cap h d ≤ t ↔ d ≤ t := by
  unfold cap; omega

theorem capRecover (h d e : Int) (hd : 1 ≤ d) (he : 1 ≤ e)
    (heq : ∀ t, 0 ≤ t → t ≤ h → (d ≤ t ↔ e ≤ t)) : cap h d = cap h e := by
  by_cases a : d ≤ h
  · have q := (heq d (by omega) a).mp (by omega)
    have b := (heq e (by omega) (by omega)).mpr (by omega)
    unfold cap; omega
  · by_cases b : e ≤ h
    · have q := (heq e (by omega) b).mpr (by omega); omega
    · unfold cap; omega

theorem candidateReply (x : Scores m) (hw : wins x w) (ne : j ≠ w) (t : Int) :
    wins (edit x j t) j ↔ gap x j w ≤ t := by
  have b := threshold x j w t 0
  simp only [Int.add_zero, Int.sub_zero] at b
  constructor
  · intro u
    have f := u w ne.symm
    simpa [edit, ne.symm] using b.mp (by simpa [edit, ne.symm] using f)
  · intro u i ni
    have a := b.mpr u
    by_cases iw : i = w
    · subst i; simpa [edit,ne.symm] using a
    · simpa [edit,ni] using transB _ _ _ _ _ _ a (hw i iw)

theorem recoverCaps (x y : Scores m) (hx : wins x w) (hy : wins y w)
    (hh : 0 ≤ h) (eq : sameReplies h x y) : sameCaps h x y w := by
  intro i ne
  apply capRecover _ _ _ (baseGap x hx ne) (baseGap y hy ne)
  intro t bot top
  rw [← candidateReply x hx ne, ← candidateReply y hy ne]
  exact eq i t i (by omega) top

theorem liftSwitch (x y : Scores m) (c : sameCaps h x y w) (ne : i ≠ w)
    (s t : Int) (bound : s-t ≤ h) :
    beats i w (x i+s) (x w+t) ↔ beats i w (y i+s) (y w+t) := by
  rw [threshold,threshold,← capTest h _ _ bound,← capTest h (gap y i w) _ bound,c i ne]

theorem activeGap (x y : Scores m) (c : sameCaps h x y w) (ne : i ≠ w)
    (on : gap x i w ≤ h) : x w - x i = y w - y i := by
  have a := c i ne
  simp only [cap] at a
  unfold gap at a on
  omega

theorem sameLeaderQuery (x y : Scores m) (c : sameCaps h x y w)
    (low : -h ≤ t) (win : wins (edit x w t) k) : wins (edit y w t) k := by
  have sw (i : Fin m) (ne : i ≠ w) :
        beats i w (x i) (x w+t) ↔ beats i w (y i) (y w+t) := by
    simpa using liftSwitch x y c ne 0 t (by omega)
  by_cases kw : k = w
  · subst k
    intro i ne
    have f := win i ne
    have f' : beats w i (x w+t) (x i) := by simpa [edit,ne] using f
    have g := (flipB i w ne (y i) (y w+t)).mp
                (fun g => ((flipB i w ne (x i) (x w+t)).mpr f') ((sw i ne).mpr g))
    simpa [edit,ne] using g
  · have a : beats k w (x k) (x w + t) := by simpa [edit,kw] using win w (Ne.symm kw)
    have ak : gap x k w ≤ h := by
      have z := threshold x k w 0 t
      simp only [Int.add_zero] at z
      have q := z.mp a; omega
    have gk := activeGap x y c kw ak
    intro i ik
    by_cases iw : i = w
    · subst i; simpa [edit,kw] using (sw k kw).mp a
    · by_cases ai : gap x i w ≤ h
      · have gi := activeGap x y c iw ai
        have f : beats k i (x k) (x i) := by simpa [edit,kw,iw] using win i ik
        have z : beats k i (y k) (y i) := by unfold beats at *; omega
        simpa [edit,kw,iw] using z
      · have z := threshold x i w 0 t
        simp only [Int.add_zero] at z
        have no : ¬ beats i w (x i) (x w+t) := fun q => by have e := z.mp q; omega
        have wy := (flipB i w iw (y i) (y w+t)).mp (fun q => no ((sw i iw).mpr q))
        simpa [edit,kw,iw] using transB _ _ _ _ _ _ ((sw k kw).mp a) wy

theorem sameOtherQuery (x y : Scores m) (hx : wins x w) (hy : wins y w)
    (c : sameCaps h x y w) (jw : j ≠ w) (high : t ≤ h)
    (win : wins (edit x j t) k) : wins (edit y j t) k := by
  have s : beats j w (x j+t) (x w) ↔ beats j w (y j+t) (y w) := by
    simpa using liftSwitch x y c jw t 0 (by omega)
  by_cases kj : k = j
  · subst k
    have b := (candidateReply x hx jw t).mp win
    have bx := (capTest h _ t high).mpr b
    rw [c j jw] at bx
    exact (candidateReply y hy jw t).mpr ((capTest h _ t high).mp bx)
  · by_cases kw : k = w
    · subst k
      intro i iw
      by_cases ij : i = j
      · subst i
        have wx : beats w j (x w) (x j+t) := by simpa [edit,kj] using win j jw
        have wy := (flipB j w jw _ _).mp (fun q => (flipB j w jw _ _).mpr wx (s.mpr q))
        simpa [edit,kj] using wy
      · simpa [edit,kj,ij] using hy i iw
    · have a : beats k w (x k) (x w) := by simpa [edit,kj,jw.symm] using win w (Ne.symm kw)
      exact False.elim ((flipB k w kw _ _).mpr (hx k kw) a)

theorem capsSuffice (x y : Scores m) (hx : wins x w) (hy : wins y w)
    (c : sameCaps h x y w) : sameReplies h x y := by
  have d : sameCaps h y x w := fun i ne => (c i ne).symm
  intro j t k low high
  by_cases jw : j = w
  · subst j
    exact ⟨sameLeaderQuery x y c low,sameLeaderQuery y x d low⟩
  · exact ⟨sameOtherQuery x y hx hy c jw high,sameOtherQuery y x hy hx d jw high⟩

theorem recoverWinner (x y : Scores m) (hh : 0 ≤ h) (eq : sameReplies h x y)
    (hx : wins x w) : wins y w := by
  have g : edit x w 0 = x := by funext i; by_cases e : i = w <;> simp [edit,e]
  have k : edit y w 0 = y := by funext i; by_cases e : i = w <;> simp [edit,e]
  have v := eq w 0 w (by omega) hh
  rw [g,k] at v
  exact v.mp hx

theorem exactStatistic (x y : Scores m) (hx : wins x w) (hh : 0 ≤ h) :
    sameReplies h x y ↔ wins y w ∧ sameCaps h x y w := by
  constructor
  · intro eq
    have hy := recoverWinner x y hh eq hx
    exact ⟨hy,recoverCaps x y hx hy hh eq⟩
  · rintro ⟨hy,c⟩; exact capsSuffice x y hx hy c

def bounded (B : Int) (x : Scores m) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ B

def allowed (h B : Int) (w : Fin m) (c : Scores m) : Prop :=
  ∀ i, i ≠ w → 1 ≤ c i ∧ c i ≤ min (h+1) (B+penalty i w)

def build (B : Int) (w : Fin m) (c : Scores m) : Scores m :=
  fun i => if i = w then B else B - c i + penalty i w

theorem penaltyBound (i w : Fin m) : 0 ≤ penalty i w ∧ penalty i w ≤ 1 := by
  unfold penalty; split <;> decide

theorem necessary (h B : Int) (x : Scores m) (hh : 0 ≤ h)
    (hw : wins x w) (bx : bounded B x) : allowed h B w (fun i => cap h (gap x i w)) := by
  intro i ne
  have q := baseGap x hw ne
  have f := bx i
  have g := bx w
  unfold cap gap at *
  dsimp only
  omega

theorem realize (h B : Int) (w : Fin m) (c : Scores m) (bB : 0 ≤ B) (a : allowed h B w c) :
    bounded B (build B w c) ∧ wins (build B w c) w ∧
    ∀ i, i ≠ w → cap h (gap (build B w c) i w) = c i := by
  constructor
  · intro i
    by_cases ne : i = w
    · simp [build,ne,bB]
    · have t := a i ne
      have p := penaltyBound i w
      simp [build,ne]; omega
  constructor
  · intro i ne
    apply (flipB i w ne _ _).mp
    intro f
    have z := threshold (build B w c) i w 0 0
    simp only [Int.add_zero,Int.sub_zero] at z
    have z' := z.mp f
    simp [gap,build,ne] at z'
    have v := a i ne; omega
  · intro i ne
    have t := a i ne
    simp [cap,gap,build,ne]; omega

theorem signatureReachable (h B : Int) (w : Fin m) (c : Scores m)
    (hh : 0 ≤ h) (bB : 0 ≤ B) :
    (∃ x : Scores m, bounded B x ∧ wins x w ∧ ∀ i, i ≠ w → cap h (gap x i w) = c i) ↔
    allowed h B w c := by
  constructor
  · rintro ⟨x,bx,hw,cv⟩ i ne
    have a := necessary h B x hh hw bx i ne
    simpa only [cv i ne] using a
  · intro a; exact ⟨build B w c,realize h B w c bB a⟩

theorem unsaturatedRange (h B : Int) (w : Fin m) (c : Scores m) (lt : h < B) :
    allowed h B w c ↔ ∀ i, i ≠ w → 1 ≤ c i ∧ c i ≤ h+1 := by
  constructor
  · intro a i ne
    have p := a i ne; omega
  · intro a i ne
    have p := a i ne; have k := penaltyBound i w; omega

theorem saturatedGap (h B : Int) (x : Scores m) (b : bounded B x) (bh : B ≤ h) :
    cap h (gap x i w) = gap x i w := by
  have a := b i; have d := b w; have p := penaltyBound i w
  unfold cap gap; omega

theorem soleWinner (x : Scores m) (a : wins x w) (b : wins x j) : w = j := by
  by_cases ne : w = j
  · exact ne
  · exact False.elim ((flipB j w (Ne.symm ne) _ _).mpr (a j (Ne.symm ne)) (b w ne))

def denseCount (m h : Nat) := m*(h+1)^(m-1)
theorem one_tick_32_bits : denseCount 32 1 = 2^36 := by decide
theorem one_challenger_32_bits : (32*(1+31*1) : Nat) = 2^10 := by decide

#print axioms transB
#print axioms flipB
#print axioms threshold
#print axioms baseGap
#print axioms capTest
#print axioms capRecover
#print axioms candidateReply
#print axioms recoverCaps
#print axioms liftSwitch
#print axioms activeGap
#print axioms sameLeaderQuery
#print axioms sameOtherQuery
#print axioms capsSuffice
#print axioms recoverWinner
#print axioms exactStatistic
#print axioms penaltyBound
#print axioms necessary
#print axioms realize
#print axioms signatureReachable
#print axioms unsaturatedRange
#print axioms saturatedGap
#print axioms soleWinner
#print axioms one_tick_32_bits
#print axioms one_challenger_32_bits

end BoundedCorrection

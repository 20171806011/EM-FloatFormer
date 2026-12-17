import Std

/- Finite distance bounds.  No code-length assumption other than
   common length and distinct words in the two parity classes. -/
namespace Cut
set_option maxHeartbeats 2000000

variable {α β : Type}

def total : List α → (α → Nat) → Nat
  | [],_ => 0
  | x::xs,f => f x + total xs f

theorem plus (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,ih]; omega

theorem scale (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih,Nat.mul_add]

theorem constant (xs : List α) (c : Nat) :
    total xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih,List.length_cons]; grind

theorem mono (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    apply Nat.add_le_add (h x (by simp))
    exact ih (fun y hy => h y (by simp [hy]))

theorem congrT (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by
  exact Nat.le_antisymm (mono _ _ _ (fun x hx => Nat.le_of_eq (h x hx)))
    (mono _ _ _ (fun x hx => Nat.le_of_eq (h x hx).symm))

theorem app (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.add_assoc]

theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total,constant]
  | cons x xs ih => simp only [total,ih,plus]

def eqb [DecidableEq α] (x y : α) := if x = y then 1 else 0

theorem single [DecidableEq α] (xs : List α) (x : α) (hn : xs.Nodup) :
    total xs (eqb x) = if x ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [total]
  | cons y ys ih =>
    obtain ⟨h,hs⟩ := List.nodup_cons.mp hn
    simp only [total,ih hs,List.mem_cons]
    unfold eqb; split <;> grind

abbrev Word := List Bool

def dist : Word → Word → Nat
  | [],ys => ys.length
  | xs,[] => xs.length
  | x::xs,y::ys => (if x=y then 0 else 1) + dist xs ys

def col : Word → Bool
  | [] => false
  | x::xs => x ^^ col xs

theorem reflD (x : Word) : dist x x = 0 := by
  induction x <;> simp_all [dist]

theorem symD (x y : Word) : dist x y = dist y x := by
  induction x generalizing y with
  | nil => cases y <;> simp [dist]
  | cons a x ih => cases y <;> simp [dist,ih,eq_comm]

theorem zeroD (x y : Word) (h : dist x y = 0) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [dist]
  | cons a x ih =>
    cases y with
    | nil => simp [dist] at h
    | cons b y =>
      simp [dist] at h
      rw [h.1,ih y h.2]

theorem parityD (x y : Word) (h : x.length = y.length) :
    dist x y % 2 = if col x = col y then 0 else 1 := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [dist,col]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have ht := ih y (by simpa using h)
      simp only [dist,col]
      have hx : col x = false ∨ col x = true := by grind
      have hy : col y = false ∨ col y = true := by grind
      cases a <;> cases b <;> rcases hx with hx|hx <;> rcases hy with hy|hy <;>
        simp [hx,hy] at ht ⊢ <;> omega

def edge (x y : Word) : Nat := if dist x y = 1 then 1 else 0

theorem symE (x y : Word) : edge x y = edge y x := by
  simp only [edge,symD x y]

theorem coverTwo (x y : Word) (h : x.length = y.length) (hne : x ≠ y) :
    ∃ u v : Word, ∀ z : Word, z.length = x.length → dist x z = 1 →
      dist y z = 1 → u = z ∨ v = z := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      by_cases he : a=b
      · subst b
        obtain ⟨u,v,hu⟩ := ih y (by simpa using h) (by simpa using hne)
        refine ⟨a::u,a::v,?_⟩
        intro z hz h1 h2
        cases z with
        | nil => simp at hz
        | cons c z =>
          by_cases hc : a=c
          · subst c
            simpa using hu z (by simpa using hz) (by simpa [dist] using h1)
              (by simpa [dist] using h2)
          · have h1' : dist x z = 0 := by simp [dist,hc] at h1; omega
            have h2' : dist y z = 0 := by simp [dist,hc] at h2; omega
            exact (hne (congrArg (List.cons a) ((zeroD x z h1').trans (zeroD y z h2').symm))).elim
      · refine ⟨a::y,b::x,?_⟩
        intro z hz h1 h2
        cases z with
        | nil => simp at hz
        | cons c z =>
          by_cases hc : a=c
          · left; subst c
            have h2' : dist y z = 0 := by simp [dist,Ne.symm he] at h2; omega
            rw [zeroD y z h2']
          · right
            have h1' : dist x z = 0 := by simp [dist,hc] at h1; omega
            have hh : b=c := by cases a <;> cases b <;> cases c <;> grind
            rw [zeroD x z h1',hh]

def homogeneous (xs : List Word) (w : Nat) := ∀ x ∈ xs, x.length = w

theorem commonTwo (xs : List Word) (w : Nat) (hn : xs.Nodup)
    (hw : homogeneous xs w) (y z : Word) (hy : y.length=w) (hz : z.length=w)
    (he : y ≠ z) : total xs (fun x => edge x y * edge x z) ≤ 2 := by
  obtain ⟨u,v,h⟩ := coverTwo y z (hy.trans hz.symm) he
  have aux := mono xs (fun x => edge x y * edge x z) (fun x => eqb u x + eqb v x) (by
    intro x hx
    by_cases a : dist x y=1
    · by_cases b : dist x z=1
      · have t := h x ((hw x hx).trans hy.symm) ((symD y x).trans a) ((symD z x).trans b)
        unfold eqb edge
        grind
      · simp [edge,b]
    · simp [edge,a])
  rw [plus,single xs u hn,single xs v hn] at aux; grind

def deg (ys : List Word) (x : Word) := total ys (edge x)
def pairsE (xs ys : List Word) := total xs (deg ys)
def squareE (xs ys : List Word) := total xs (fun x => deg ys x * deg ys x)

theorem swapEdges (xs ys : List Word) : pairsE xs ys = pairsE ys xs := by
  unfold pairsE deg
  rw [swap xs ys edge]
  exact congrT _ _ _ (by intro y _; exact congrT _ _ _ (fun x _ => symE x y))

theorem edgeQuad (xs ys : List Word) :
    5*pairsE xs ys ≤ squareE xs ys + 6*xs.length := by
  have aux := mono xs (fun x => 5 * deg ys x)
      (fun x => deg ys x * deg ys x + 6) (by
    intro x _
    generalize deg ys x = u
    by_cases h : u ≤ 2
    · have : u=0 ∨ u=1 ∨ u=2 := by omega
      rcases this with h|h|h <;> rw [h] <;> decide
    · have t : (u-3+3)*(u-3+3)=u*u := by rw [Nat.sub_add_cancel (by omega : 3≤u)]
      generalize hu : u-3 = d at *
      have hh : u = d+3 := by omega
      rw [hh]
      grind)
  rw [scale,plus,constant] at aux
  unfold pairsE squareE; grind

theorem sumSquare (ys : List Word) (x : Word) :
    deg ys x * deg ys x =
    total ys (fun y => total ys (fun z => edge x y * edge x z)) := by
  simp only [scale]
  have h := scale ys (deg ys x) (edge x)
  rw [← show total ys (fun y => deg ys x * edge x y) =
        total ys (fun y => edge x y * total ys (edge x)) from by
    exact congrT _ _ _ (by intro y _; unfold deg; exact Nat.mul_comm _ _)]
  exact h.symm

theorem coDegree (xs ys : List Word) (w : Nat) (hn : xs.Nodup) (hn' : ys.Nodup)
    (hw : homogeneous xs w) (hw' : homogeneous ys w) :
    squareE xs ys + 2*ys.length ≤ pairsE xs ys + 2*ys.length*ys.length := by
  let f := fun y z => total xs (fun x => edge x y * edge x z)
  have row : ∀ y ∈ ys, total ys (f y) + 2 ≤ deg xs y + 2*ys.length := by
    intro y hy
    have a := mono ys (fun z => f y z + 2*eqb y z) (fun z => edge y z * 0 + 2 + eqb y z * deg xs y) (by
      intro z hz
      by_cases e : y=z
      · subst z
        have hh : f y y = deg xs y := by
          unfold f deg
          exact congrT _ _ _ (by intro x _; rw [symE y x]; unfold edge; split <;> decide)
        simp [hh,eqb,Nat.add_comm]
      · have hh := commonTwo xs w hn hw y z (hw' _ hy) (hw' _ hz) e
        simp [eqb,e,f]; exact hh)
    have hm : total ys (fun z => eqb y z * deg xs y) = deg xs y := by
      have hm' := scale ys (deg xs y) (eqb y)
      rw [single _ _ hn',ite_eq_left hy,Nat.mul_one] at hm'
      simpa only [Nat.mul_comm (deg xs y) _] using hm'
    simp only [Nat.mul_zero,Nat.zero_add,plus,scale,single ys y hn',ite_eq_left hy,
      Nat.mul_one,constant] at a
    rw [hm] at a; omega
  have all := mono ys (fun y => total ys (f y)+2) (fun y => deg xs y+2*ys.length) row
  rw [plus,plus,constant,constant] at all
  have tr : total ys (fun y => total ys (f y)) = squareE xs ys := by
    unfold squareE
    simp only [sumSquare]
    rw [swap xs ys (fun x y => total ys (fun z => edge x y * edge x z))]
    exact congrT _ _ _ (fun y _ => (swap xs ys (fun x z => edge x y * edge x z)).symm)
  rw [tr,← show pairsE xs ys = total ys (deg xs) from swapEdges _ _] at all
  grind

theorem upperE (xs ys : List Word) (w : Nat) (hn : xs.Nodup) (hn' : ys.Nodup)
    (hw : homogeneous xs w) (hw' : homogeneous ys w) (hl : ys.length ≤ xs.length) :
    2*pairsE xs ys ≤ xs.length*ys.length + xs.length + ys.length := by
  by_cases h : ys.length ≤ 1
  · have aux := mono xs (deg ys) (fun _ => ys.length) (by
      intro x _
      have h' := mono ys (edge x) (fun _ => 1) (by intro y _; unfold edge; split <;> decide)
      rw [constant,Nat.mul_one] at h'; exact h')
    rw [constant] at aux
    have t := Nat.mul_le_mul_left xs.length h
    rw [Nat.mul_one] at t; unfold pairsE; omega
  · have h1 := edgeQuad xs ys
    have h2 := coDegree xs ys w hn hn' hw hw'
    rw [Nat.mul_assoc 2] at h2
    have h4 := Nat.mul_le_mul_left (xs.length - ys.length) (show 2 ≤ ys.length by omega)
    rw [Nat.sub_mul,Nat.sub_mul] at h4
    have h5 := Nat.mul_le_mul_right ys.length hl; omega

theorem edgeBound (xs ys : List Word) (w : Nat) (hn : xs.Nodup) (hn' : ys.Nodup)
    (hw : homogeneous xs w) (hw' : homogeneous ys w) :
    2*pairsE xs ys ≤ xs.length*ys.length + xs.length + ys.length := by
  rcases Nat.le_total ys.length xs.length with hi|hi
  · exact upperE xs ys w hn hn' hw hw' hi
  · have h := upperE ys xs w hn' hn hw' hw hi
    rw [swapEdges ys xs,Nat.mul_comm ys.length] at h; omega


def sumD (xs ys : List Word) := total xs (fun x => total ys (dist x))
def shades (xs : List Word) (b : Bool) := ∀ x ∈ xs, col x = b

theorem swapDist (xs ys : List Word) : sumD xs ys = sumD ys xs := by
  unfold sumD
  rw [swap xs ys dist]
  exact congrT _ _ _ (by intro y _; exact congrT _ _ _ (fun x _ => symD x y))

theorem sameBound (xs : List Word) (w : Nat) (b : Bool) (hn : xs.Nodup)
    (hw : homogeneous xs w) (hb : shades xs b) :
    2*(xs.length*xs.length) ≤ sumD xs xs + 2*xs.length := by
  have h := mono xs (fun _ => 2*xs.length) (fun x => total xs (dist x) + 2) (by
    intro x hx
    have hh := mono xs (fun _ => 2) (fun y => dist x y + 2*eqb x y) (by
      intro y hy
      by_cases e : x=y
      · simp [e,eqb]
      · have hp := parityD x y ((hw x hx).trans (hw y hy).symm)
        have hne : dist x y ≠ 0 := fun h0 => e (zeroD x y h0)
        rw [ite_eq_left ((hb _ hx).trans (hb _ hy).symm)] at hp
        omega)
    rw [constant,plus,scale,single xs x hn,ite_eq_left hx,Nat.mul_one] at hh
    omega)
  rw [constant,plus,constant] at h
  unfold sumD; grind

theorem oppositeBound (xs ys : List Word) (w : Nat)
    (hw : homogeneous xs w) (hw' : homogeneous ys w)
    (hb : shades xs false) (hc : shades ys true) :
    3*(xs.length*ys.length) ≤ sumD xs ys + 2*pairsE xs ys := by
  have h := mono xs (fun _ => 3*ys.length)
      (fun x => total ys (dist x) + 2*deg ys x) (by
    intro x hx
    have hh := mono ys (fun _ => 3) (fun y => dist x y + 2*edge x y) (by
      intro y hy
      have hp := parityD x y ((hw _ hx).trans (hw' _ hy).symm)
      simp [hb x hx,hc y hy] at hp
      unfold edge; split <;> omega)
    rw [constant,plus,scale] at hh
    unfold deg; omega)
  rw [constant,plus,scale] at h
  unfold sumD pairsE; grind

theorem wholeD (xs ys : List Word) :
    sumD (xs++ys) (xs++ys) = sumD xs xs + sumD ys ys + 2*sumD xs ys := by
  have h : sumD (xs++ys) (xs++ys) = sumD xs xs + sumD xs ys + (sumD ys xs + sumD ys ys) := by
    unfold sumD; simp only [app,plus]; omega
  rw [h,swapDist ys xs]; omega

theorem twoLines (xs ys : List Word) (w : Nat) (hn : xs.Nodup) (hn' : ys.Nodup)
    (hw : homogeneous xs w) (hw' : homogeneous ys w)
    (hb : shades xs false) (hc : shades ys true) :
    let n := (xs++ys).length
    let v := sumD (xs++ys) (xs++ys)
    n*n ≤ v + n ∧ 2*(n*n) ≤ v + 4*n := by
  have h1 := sameBound xs w false hn hw hb
  have h2 := sameBound ys w true hn' hw' hc
  have h3 := oppositeBound xs ys w hw hw' hb hc
  have h4 := edgeBound xs ys w hn hn' hw hw'
  have h5 : xs.length*ys.length ≤ sumD xs ys := by
    have aux := mono xs (fun _ => ys.length) (fun x => total ys (dist x)) (by
      intro x hx
      have h := mono ys (fun _ => 1) (dist x) (by
        intro y hy
        have hp := parityD x y ((hw _ hx).trans (hw' _ hy).symm)
        simp [hb x hx,hc y hy] at hp; omega)
      rw [constant,Nat.mul_one] at h; exact h)
    rw [constant] at aux; exact aux
  have ex : xs.length ≤ xs.length*xs.length := Nat.le_mul_self _
  have ey : ys.length ≤ ys.length*ys.length := Nat.le_mul_self _
  simp only [wholeD,List.length_append,Nat.add_mul,Nat.mul_add,Nat.mul_comm ys.length xs.length]
  omega

end Cut


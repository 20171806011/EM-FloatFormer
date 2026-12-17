import Std
namespace FiniteBias

abbrev I := Fin 5
def sig (v : Int) (s : Bool) := if s then v else -v
def Fits (e : Int) (a y : I → Int) (p : I → Bool) (b : Int) : Prop :=
  ∀ i, -e ≤ y i - (sig (a i) (p i) + b) ∧ y i - (sig (a i) (p i) + b) ≤ e

/-- Distinct compatible sign words, with offsets in nondecreasing order. -/
def Three (e B : Int) (a : I → Int) : Prop :=
  ∃ (y : I → Int) (p q r : I → Bool) (b c d : Int),
    -B ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ B ∧ p ≠ q ∧ q ≠ r ∧
    Fits e a y p b ∧ Fits e a y q c ∧ Fits e a y r d

theorem no_up (e x y a b : Int) (hx : e < x) (hab : a ≤ b)
    (h1 : y - (-x + a) ≤ e) (h2 : -e ≤ y - (x + b)) : False := by omega

theorem down_gap (e x y a b : Int) (h1 : -e ≤ y - (x+a))
    (h2 : y - (-x+b) ≤ e) : 2*(x-e) ≤ b-a := by omega

theorem same_cap (e x y a b : Int) (h1 : y - (x+a) ≤ e)
    (h2 : -e ≤ y - (x+b)) : b-a ≤ 2*e := by omega

theorem changed (p q : I → Bool) (h : p ≠ q)
    (hmono : ∀ i, p i = false → q i = true → False) :
    ∃ i, p i=true ∧ q i=false := by
  apply Classical.byContradiction
  intro hno
  apply h
  funext i
  cases hp : p i <;> cases hq : q i <;> simp_all

theorem least_two (u : I → Int) (h : ∀ i j, i ≤ j → u i ≤ u j)
    (i j : I) (hne : i ≠ j) : u 0+u 1 ≤ u i+u j := by
  have z : ∀ s : I, (0:I) ≤ s := by intro s; exact Nat.zero_le _
  have nz : ∀ s : I, s ≠ 0 → (1:I) ≤ s := by
    intro s hs
    change 1 ≤ s.val
    apply Classical.byContradiction
    intro hsmall
    apply hs
    apply Fin.ext; change s.val=0; omega
  by_cases hi : i=0
  · subst i
    have := h 1 j (nz j (by intro k; exact hne k.symm))
    omega
  · have := h 1 i (nz i hi)
    have := h 0 j (z j)
    omega

theorem necessary (e B : Int) (u : I → Int) (hp : ∀ i, 0<u i)
    (sorted : ∀ i j, i≤j → u i≤u j) (closed : Three e B (fun i=> e+u i)) :
    (u 0+u 1 ≤ min e B) ∨ (u 4≤e ∧ u 0+u 4≤B) := by
  obtain ⟨y,p,q,r,b,c,d,hb,hbc,hcd,hd,hnp,hnq,H0,H1,H2⟩ := closed
  have mono : ∀ (v w : I → Bool) (s t : Int), Fits e (fun i=>e+u i) y v s →
      Fits e (fun i=>e+u i) y w t → s≤t → ∀ i, v i=false → w i=true → False := by
    intro v w s t H J ht i hvi hwi
    have L := (H i).2
    have R := (J i).1
    simp [sig,hvi] at L
    simp [sig,hwi] at R
    have := hp i
    omega
  have gap : ∀ (v w : I → Bool) (s t : Int), Fits e (fun i=>e+u i) y v s →
      Fits e (fun i=>e+u i) y w t → ∀ i, v i=true → w i=false → 2*u i ≤ t-s := by
    intro v w s t H J i hvi hwi
    have L := (H i).1
    have R := (J i).2
    simp [sig,hvi] at L
    simp [sig,hwi] at R
    omega
  have cap : ∀ (v w : I → Bool) (s t : Int), Fits e (fun i=>e+u i) y v s →
      Fits e (fun i=>e+u i) y w t → ∀ i, v i=w i → t-s ≤ 2*e := by
    intro v w s t H J i heq
    have L := (H i).2
    have R := (J i).1
    rw [heq] at L
    omega
  have m01 := mono _ _ _ _ H0 H1 hbc
  have m12 := mono _ _ _ _ H1 H2 hcd
  obtain ⟨i,pi,qi⟩ := changed _ _ hnp m01
  obtain ⟨j,qj,rj⟩ := changed _ _ hnq m12
  have neq : i ≠ j := by intro h; subst j; simp_all
  have pj : p j = true := by cases z : p j; exact False.elim (m01 j z qj); rfl
  have ri : r i = false := by cases z : r i; rfl; exact False.elim (m12 i qi z)
  have c01 := cap _ _ _ _ H0 H1 j (pj.trans qj.symm)
  have c12 := cap _ _ _ _ H1 H2 i (qi.trans ri.symm)
  have gi := gap _ _ _ _ H0 H1 i pi qi
  have gj := gap _ _ _ _ H1 H2 j qj rj
  have least := least_two u sorted i j neq
  by_cases hh : p 4 = r 4
  · left
    have total := cap _ _ _ _ H0 H2 4 hh
    omega
  · right
    have p4 : p 4=true := by
      cases h0 : p 4 <;> cases h2 : r 4 <;> simp_all
    have r4 : r 4=false := by cases z : r 4 <;> simp_all
    cases h1 : q 4
    · have g4 := gap _ _ _ _ H0 H1 4 p4 h1
      have := sorted 0 j (Nat.zero_le _)
      omega
    · have g4 := gap _ _ _ _ H1 H2 4 h1 r4
      have := sorted 0 i (Nat.zero_le _)
      omega

theorem row_shell (e x s t : Int) (p q : Bool)
    (hx : 0≤x) (hp : p=true → q=false → 2*x≤t-s)
    (hn : p=false → q=true → False) (hs : p=q → t-s≤2*e)
    (hlo : 0≤t-s) (hhi : t-s≤4*e) :
    -2*e ≤ sig (e+x) p+s-(sig (e+x) q+t) ∧
    sig (e+x) p+s-(sig (e+x) q+t) ≤ 2*e := by
  cases p <;> cases q <;> simp_all [sig] <;> omega

theorem three_centers (e x y z : Int) (_he : 0≤e)
    (hxy : -2*e≤x-y ∧ x-y≤2*e) (hyz : -2*e≤y-z ∧ y-z≤2*e)
    (hxz : -2*e≤x-z ∧ x-z≤2*e) :
    ∃ t : Int, (-e≤t-x ∧ t-x≤e) ∧ (-e≤t-y ∧ t-y≤e) ∧ (-e≤t-z ∧ t-z≤e) := by
  refine ⟨max x (max y z)-e, ?_⟩
  omega

/-- 0=fixed, 1=first flip, 2=second flip. -/
def phase (g : Nat) (k : Nat) : Bool := decide (g=0 ∨ k<g)

theorem triple_from_groups (e B : Int) (u : I→Int) (g : I→Nat) (U V : Int)
    (he : 0≤e) (hu : ∀ i, 0≤u i) (hU : 0≤U ∧ U≤e) (hV : 0≤V ∧ V≤e)
    (hB : U+V≤B) (hact : ∀ i, g i ≤ 2)
    (zero : ∀ i, g i=0 → U+V≤e)
    (one : ∀ i, g i=1 → u i≤U) (two : ∀ i, g i=2 → u i≤V)
    (hit1 : ∃ i, g i=1) (hit2 : ∃ i, g i=2) :
    Three e B (fun i=>e+u i) := by
  let p := fun i => phase (g i) 0
  let q := fun i => phase (g i) 1
  let r := fun i => phase (g i) 2
  let b := -U-V
  let c := U-V
  let d := U+V
  have F : ∀ i, ∃ t:Int,
      (-e ≤ t-(sig (e+u i) (p i)+b) ∧ t-(sig (e+u i) (p i)+b)≤e) ∧
      (-e ≤ t-(sig (e+u i) (q i)+c) ∧ t-(sig (e+u i) (q i)+c)≤e) ∧
      (-e ≤ t-(sig (e+u i) (r i)+d) ∧ t-(sig (e+u i) (r i)+d)≤e) := by
    intro i
    apply three_centers _ _ _ _ he
    all_goals
      have uu := hu i
      have hi := hact i
      rcases (show g i=0 ∨ g i=1 ∨ g i=2 by omega) with h|h|h
      · have := zero i h
        simp [p,q,r,b,c,d,h,phase,sig] <;> omega
      · have := one i h
        simp [p,q,r,b,c,d,h,phase,sig] <;> omega
      · have := two i h
        simp [p,q,r,b,c,d,h,phase,sig] <;> omega
  let y := fun i => Classical.choose (F i)
  have H := fun i => Classical.choose_spec (F i)
  refine ⟨y,p,q,r,b,c,d,?_,?_,?_,?_,?_,?_,fun i=>(H i).1,fun i=>(H i).2.1,fun i=>(H i).2.2⟩
  · dsimp [b]; omega
  · dsimp [b,c]; omega
  · dsimp [c,d]; omega
  · dsimp [d]; omega
  · obtain ⟨i,hi⟩ := hit1
    intro h
    have eqn := congrFun h i
    simp [p,q,phase,hi] at eqn
  · obtain ⟨i,hi⟩ := hit2
    intro h
    have eqn := congrFun h i
    simp [q,r,phase,hi] at eqn

theorem sufficient (e B : Int) (u : I→Int) (he : 0≤e) (hp : ∀ i, 0<u i)
    (sorted : ∀ i j, i≤j → u i≤u j)
    (h : (u 0+u 1 ≤ min e B) ∨ (u 4≤e ∧ u 0+u 4≤B)) :
    Three e B (fun i=>e+u i) := by
  rcases h with h|h
  · let g := fun (i:I) => if i=0 then 1 else if i=1 then 2 else 0
    have h01 := sorted 0 1 (by decide)
    have p0 := hp 0
    have p1 := hp 1
    apply triple_from_groups e B u g (u 0) (u 1) he (fun i=>Int.le_of_lt (hp i))
    · omega
    · omega
    · omega
    · intro i; dsimp [g]; by_cases h : i=0
      · simp [h]
      · by_cases k : i=1 <;> simp [h,k]
    · intro _ _; omega
    · intro i hi; dsimp [g] at hi; split at hi
      next h => subst i; omega
      next _ => split at hi <;> omega
    · intro i hi; dsimp [g] at hi; split at hi
      next _ => omega
      next _ => split at hi
                next h => subst i; omega
                next _ => omega
    · exact ⟨0,by decide⟩
    · exact ⟨1,by decide⟩
  · let g := fun (i:I) => if i=0 then 1 else 2
    have p0 := hp 0
    have p4 := hp 4
    have h04 := sorted 0 4 (by decide)
    apply triple_from_groups e B u g (u 0) (u 4) he (fun i=>Int.le_of_lt (hp i))
    · omega
    · omega
    · omega
    · intro i; dsimp [g]; split <;> omega
    · intro i hi; dsimp [g] at hi; split at hi <;> omega
    · intro i hi; dsimp [g] at hi; split at hi
      next h => subst i; omega
      next _ => omega
    · intro i _; apply sorted; exact Nat.le_of_lt_succ i.isLt
    · exact ⟨0,by decide⟩
    · exact ⟨1,by decide⟩

theorem exact_three (e B : Int) (u : I→Int) (he : 0≤e) (hp : ∀ i, 0<u i)
    (sorted : ∀ i j, i≤j → u i≤u j) :
    Three e B (fun i=>e+u i) ↔ (u 0+u 1 ≤ min e B) ∨ (u 4≤e ∧ u 0+u 4≤B) :=
  ⟨necessary _ _ _ hp sorted,sufficient _ _ _ he hp sorted⟩

/-- First-shot excess lower bound when B ≤ e, in twice the native unit. -/
theorem low_cost (B x y z v w : Int) (xy : x≤y) (yz : y≤z)
    (zv : z≤v) (vw : v≤w) (hh : B<x+y) :
    5*B < 2*(x+y+z+v+w) := by omega

/-- For B ≥ e the two alternatives that preclude the upper collision
    enforce the stated doubled first-shot excess infimum. -/
theorem high_cost (B e x y z v w : Int) (xy : x≤y) (yz : y≤z)
    (zv : z≤v) (_vw : v≤w) (hh : e<x+y) (far : e<w ∨ B<x+w) :
    min (6*e) (3*e+2*B) < 2*(x+y+z+v+w) := by
  rcases far with h|h <;> omega

theorem low_savings (B e : Int) : 12*e+7*B < 10*(e+B) ↔ 2*e<3*B := by omega
theorem high_savings (B e : Int) :
    14*e + min (6*e) (3*e+2*B) < 20*e ↔ 2*B<3*e := by omega


/-- Positive margins on a doubled grid construct asymptotically optimal
    near-minimizers. Epsilon for each of the six active pulses is k/2. -/
theorem low_near (B e k : Int) (hb : 0≤B) (hbe : B≤e) (hk : 0<k) :
    ¬ Three (2*e) (2*B) (fun _=>2*e+(B+k)) ∧
    5*(2*e+B+k)+(2*(e+B)+k)=12*e+7*B+6*k := by
  constructor
  · intro tr
    have h := necessary (2*e) (2*B) (fun _=>B+k) (by intro; change 0<B+k; omega)
      (by intros; exact Int.le_refl _) tr
    simp at h
    omega
  · omega

def highProfile (B e k : Int) (i : I) : Int :=
  if i=4 then min (2*e) (2*B-e)+k else e+k

theorem high_near (B e k : Int) (he : 0≤e) (hbe : e≤B) (hk : 0<k) :
    ¬ Three (2*e) (2*B) (fun i=>2*e+highProfile B e k i) ∧
    4*(2*e+e+k)+(2*e+min (2*e) (2*B-e)+k)+(4*e+k)=
        14*e+min (6*e) (3*e+2*B)+6*k := by
  constructor
  · intro tr
    have hp : ∀ i, 0<highProfile B e k i := by
      intro i; simp only [highProfile]; split <;> omega
    have hm : ∀ (i j:I), i≤j → highProfile B e k i≤highProfile B e k j := by
      intro i j ij
      by_cases hi : i=4
      · subst i
        have jj : j=4 := by
          apply Fin.ext
          change 4≤j.val at ij
          change j.val=4
          have hj := j.isLt
          omega
        subst j; exact Int.le_refl _
      · simp only [highProfile,hi,if_false]
        split <;> omega
    have h := necessary (2*e) (2*B) _ hp hm tr
    simp [highProfile] at h
    omega
  · omega

#print axioms FiniteBias.exact_three
#print axioms FiniteBias.low_cost
#print axioms FiniteBias.high_cost
#print axioms FiniteBias.low_savings
#print axioms FiniteBias.high_savings
#print axioms FiniteBias.low_near
#print axioms FiniteBias.high_near
end FiniteBias

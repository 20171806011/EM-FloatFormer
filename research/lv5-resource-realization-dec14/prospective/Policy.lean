import Access

/- Turning an arbitrary old encoder and a local probe/forecast table
   into the cell family is kernel-checked, including the resource count. -/
namespace Cut
set_option maxHeartbeats 4000000
variable {α β : Type}

def grid (xs : List α) (ys : List β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem gridMem (xs : List α) (ys : List β) (x : α) (y : β) :
    (x,y) ∈ grid xs ys ↔ x ∈ xs ∧ y ∈ ys := by simp [grid]

theorem gridN (xs : List α) (ys : List β) :
    (grid xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    change (ys.map (fun y => (x,y)) ++ grid xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons]; grind

theorem gridDistinct (xs : List α) (ys : List β) (hn : xs.Nodup) (hm : ys.Nodup) :
    (grid xs ys).Nodup := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    obtain ⟨h,hx⟩ := List.nodup_cons.mp hn
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (by intro y z he; simp [he]) hm,ih hx,?_⟩
    intro a ha b hb hab
    obtain ⟨y,_,hy⟩ := List.mem_map.mp ha
    have hu : (x,y) ∈ grid xs ys := by rw [hy,hab]; exact hb
    exact h ((gridMem _ _ _ _).mp hu).1

def tapes (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | w+1 => (grid alphabet (tapes alphabet w)).map (fun z => z.1 :: z.2)

theorem tapesN (alphabet : List α) (w : Nat) :
    (tapes alphabet w).length=alphabet.length^w := by
  induction w with
  | zero => simp [tapes]
  | succ w ih => rw [tapes,List.length_map,gridN,ih,Nat.pow_succ,Nat.mul_comm]

theorem tapesDistinct (alphabet : List α) (w : Nat) (h : alphabet.Nodup) :
    (tapes alphabet w).Nodup := by
  induction w with
  | zero => simp [tapes]
  | succ w ih =>
    rw [tapes]
    apply List.Pairwise.map _ _ (gridDistinct _ _ h ih)
    intro a b hab e
    exact hab (Prod.ext (List.cons.inj e).1 (List.cons.inj e).2)

theorem tapesMem (alphabet : List α) (w : Nat) (h : ∀ x, x ∈ alphabet)
    (x : List α) : x ∈ tapes alphabet w ↔ x.length=w := by
  induction w generalizing x with
  | zero => simp [tapes]
  | succ w ih =>
    rw [tapes,List.mem_map]
    constructor
    · rintro ⟨⟨b,bs⟩,ht,he⟩
      rw [← he]
      simp [((ih _).mp ((gridMem _ _ _ _).mp ht).2)]
    · intro hx
      cases x with
      | nil => simp at hx
      | cons y ys =>
        exact ⟨(y,ys),(gridMem _ _ _ _).mpr ⟨h _,(ih _).mpr (by simpa using hx)⟩,rfl⟩

def packets : List Pair := [(false,false),(false,true),(true,false),(true,true)]
def alphabet : List Bool := [false,true]
abbrev Input := List Pair
abbrev Key := Nat × Word

def worlds (w : Nat) : List Input := tapes packets w
def keys (w L : Nat) := grid (List.range L) (tapes alphabet w)

theorem worldN (w : Nat) : (worlds w).length = 4^w := tapesN packets w

theorem worldWidth (w : Nat) (x : Input) : x ∈ worlds w ↔ x.length=w := by
  apply tapesMem
  rintro ⟨b,c⟩; cases b <;> cases c <;> decide

theorem keyN (w L : Nat) : (keys w L).length = L * 2^w := by
  unfold keys; rw [gridN,List.length_range,tapesN]; rfl

theorem keyDistinct (w L : Nat) : (keys w L).Nodup :=
  gridDistinct _ _ List.nodup_range (tapesDistinct _ _ (by decide))

/- One table per old label, one address/answer entry per location.
   Orientations can even depend on the label in this lower bound. -/
structure Policy (w L : Nat) where
  write : Input → Nat
  program : Nat → List Act
  tagBound : ∀ x ∈ worlds w, write x < L
  columns : ∀ m, (program m).length=w

variable {w L : Nat}

def Policy.tag (P : Policy w L) (x : Input) : Key :=
  (P.write x, view false (P.program (P.write x)) x)

theorem validKey (P : Policy w L) (x : Input) (hx : x ∈ worlds w) :
    P.tag x ∈ keys w L := by
  unfold Policy.tag keys
  rw [gridMem,List.mem_range,tapesMem alphabet w (by intro b; cases b <;> decide)]
  exact ⟨P.tagBound x hx,(viewWidth false _ _
    (((worldWidth w x).mp hx).trans (P.columns _).symm)).trans (P.columns _)⟩

def bin (P : Policy w L) (k : Key) :=
  (worlds w).filter (fun z => decide (P.tag z = k))
def safeVis (w : Nat) (k : Key) :=
  if k.2.length=w then k.2 else List.replicate w false

theorem inBin (P : Policy w L) (k : Key) (z : Input) (hz : z ∈ bin P k) :
    z.length=w ∧ view false (P.program k.1) z = safeVis w k ∧ P.write z=k.1 := by
  obtain ⟨h,hk⟩ := List.mem_filter.mp hz
  have he := of_decide_eq_true hk
  subst k
  have hl := (worldWidth w z).mp h
  have hq := (viewWidth false (P.program (P.write z)) z (hl.trans (P.columns _).symm)).trans (P.columns _)
  simp [hl,Policy.tag,safeVis,hq]

def parityView (P : Policy w L) (k : Key) (z : Input) :=
  col (view true (P.program k.1) z)

theorem binDistinct (P : Policy w L) (k : Key) : (bin P k).Nodup :=
  List.Pairwise.filter _ (tapesDistinct packets w (by decide))

def bundleOf (P : Policy w L) (k : Key) : Bundle w where
  ps := P.program k.1
  vis := safeVis w k
  even := (bin P k).filter (fun x => !(parityView P k x))
  odd := (bin P k).filter (parityView P k)
  np := P.columns _
  nv := by unfold safeVis; split <;> simp_all
  nd0 := List.Pairwise.filter _ (binDistinct P k)
  nd1 := List.Pairwise.filter _ (binDistinct P k)
  legit := by
    intro z hz
    have h : z ∈ bin P k := by simp only [List.mem_append,List.mem_filter] at hz; grind
    have hx := inBin _ _ _ h; exact ⟨hx.1,hx.2.1⟩
  par0 := by intro z hz; simpa [parityView] using (List.mem_filter.mp hz).2
  par1 := by intro z hz; exact (List.mem_filter.mp hz).2

theorem rsAppend (xs ys : List α) (f : α → Rat) :
    rs (xs++ys) f = rs xs f + rs ys f := by
  induction xs <;> simp_all [rs] <;> grind

theorem rsParts (xs : List α) (p : α → Bool) (f : α → Rat) :
    rs (xs.filter (fun x => !(p x)) ++ xs.filter p) f = rs xs f := by
  rw [rsAppend]
  induction xs with
  | nil => simp [rs] <;> grind
  | cons x xs ih =>
    cases hx : p x <;> simp only [List.filter_cons,hx,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true,rs] <;> grind

theorem rsSwap (xs : List α) (ys : List β) (f : α → β → Rat) :
    rs xs (fun x => rs ys (f x)) = rs ys (fun y => rs xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [rs,rsConst]
  | cons x xs ih => simp only [rs,ih,rsPlus]

theorem rsFilter (xs : List α) (p : α → Bool) (f : α → Rat) :
    rs (xs.filter p) f = rs xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [hx,rs,ih] <;> grind

theorem binSum (P : Policy w L) (f : Input → Rat) :
    rs (keys w L) (fun k => rs (bin P k) f) = rs (worlds w) f := by
  have he (k : Key) : rs (bin P k) f =
      rs (worlds w) (fun z => (eqb (P.tag z) k:Rat) * f z) := by
    rw [bin,rsFilter]
    apply rsCongr
    intro x _
    by_cases h : P.tag x = k <;> simp [h,eqb]
  simp only [he]
  rw [rsSwap (keys w L) (worlds w) (fun k z => (eqb (P.tag z) k:Rat) * f z)]
  apply rsCongr
  intro x hx
  rw [rsScaleR,rsNat,single _ _ (keyDistinct w L),ite_eq_left (validKey P x hx)]
  simp

def groupAll (P : Policy w L) := (keys w L).map (bundleOf P)

theorem exactCount (P : Policy w L) : casesN (groupAll P) = 4^w := by
  have h := binSum P (fun _ => 1)
  have aux (k : Key) : rs (bin P k) (fun _ => 1) =
        (((bundleOf P k).even++(bundleOf P k).odd).length:Rat) := by
    rw [← rsParts (bin P k) (parityView P k),rsConst]
    simp [bundleOf]
  simp only [aux,rsNat,rsConst,worldN] at h
  have hm {α γ : Type} (xs : List α) (f : α → γ) (g : γ → Nat) :
      total (xs.map f) g = total xs (fun x => g (f x)) := by
    induction xs <;> simp_all [total]
  unfold casesN groupAll
  rw [hm]
  apply Rat.natCast_inj.mp; simpa using h

def riskSum (a c : Rat) (P : Policy w L) :=
  rs (worlds w) (fun z => tested a c (P.program (P.write z)) z)

theorem groupedLoss (P : Policy w L) (a c : Rat) :
    runLoss a c (groupAll P) = riskSum a c P := by
  unfold runLoss groupAll riskSum
  rw [rsMap,← binSum P]
  apply rsCongr; intro k _
  change rs ((bin P k).filter (fun x => !(parityView P k x)) ++ (bin P k).filter (parityView P k))
    (tested a c (P.program k.1)) = _
  rw [rsParts]
  apply rsCongr; intro x hx
  rw [(inBin _ _ _ hx).2.2]

theorem transcriptBudget (P : Policy w L) (d : Nat) (h : L*2^d ≤ 2^w) :
    (groupAll P).length * 2^d ≤ casesN (groupAll P) := by
  rw [exactCount,groupAll,List.length_map,keyN]
  have h2 : 2^w * 2^w = 4^w := by rw [← Nat.pow_add,← Nat.two_mul,Nat.pow_mul]
  have h3 := Nat.mul_le_mul_right (2^w) h
  grind

theorem policyFloor (P : Policy w L) (a c : Rat) (ha : c*c ≤ a*a)
    (d : Nat) (hd : 1 ≤ d ∧ d ≤ 3) (h : L*2^d ≤ 2^w) :
    (d:Rat)*c*c*((4^w:Nat):Rat) ≤ riskSum a c P := by
  have ht := directConverse (groupAll P) d hd (transcriptBudget P d h) a c ha
  rw [exactCount,groupedLoss] at ht; exact ht


theorem anyDeficit (P : Policy w L) (a c : Rat) (ha : c*c ≤ a*a)
    (d : Nat) (h : L*2^d ≤ 2^w) :
    let n := ((4^w:Nat):Rat)
    let s := ((2^d:Nat):Rat)
    2*c*c*n*s ≤ riskSum a c P*s + 2*c*c*n ∧
    4*c*c*n*s ≤ riskSum a c P*s + 8*c*c*n := by
  have ht := causalFloor ((groupAll P).map (fun g => convert g a c ha)) d (by
    rw [List.length_map,counted]; exact transcriptBudget P d h)
  rw [counted,charged,exactCount,groupedLoss] at ht
  exact ht

def par (z : Pair) := if z.1 ^^ z.2 then 1 else 0
def old : Nat → Input → Nat
  | _,[] => 0
  | 0,z::zs => 2*old 0 zs + par z
  | d+1,_::zs => old d zs

theorem oldFits (d : Nat) (z : Input) :
    old d z < 2^(z.length - d) := by
  induction z generalizing d with
  | nil => simp [old]
  | cons x xs ih =>
    cases d with
    | zero =>
      rw [old,List.length_cons,Nat.sub_zero,Nat.pow_succ]
      have h := ih 0
      rw [Nat.sub_zero] at h
      unfold par; split <;> omega
    | succ d =>
      rw [old,List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih d

def table (a c : Rat) (t : Bool) : Nat → Nat → Nat → List Act
  | 0,_,_ => []
  | n+1,0,m =>
    ⟨t,t,useParity a c t true (decide (m%2=1))⟩ :: table a c t n 0 (m/2)
  | n+1,d+1,m =>
    ⟨t,t,useParity a c t false false⟩ :: table a c t n d m

theorem tableLength (a c : Rat) (t : Bool) (n d m : Nat) : (table a c t n d m).length=n := by
  induction n generalizing d m with
  | zero => rfl
  | succ n ih => cases d <;> simp [table,ih]

theorem storedLoss (a c : Rat) (t : Bool) (d : Nat) (z : Input) (h : d ≤ z.length) :
    tested a c (table a c t z.length d (old d z)) z = (d:Rat)*c*c := by
  induction z generalizing d with
  | nil => have : d=0 := by simp_all
           subst d; simp [tested]
  | cons x xs ih =>
    cases d with
    | zero =>
      have hp : decide ((2*old 0 xs + par x)%2=1) = (x.1 ^^ x.2) := by
        rw [Nat.mul_add_mod]; cases e : (x.1 ^^ x.2) <;> simp [par,e]
      have hq : (2*old 0 xs+par x)/2=old 0 xs := by unfold par; split <;> omega
      rw [List.length_cons,old,table,hp,hq,tested,ih 0 (by omega)]
      have ht := parityCost a c t true x
      dsimp at *
      grind
    | succ d =>
      rw [List.length_cons] at h
      rw [List.length_cons,old,table,tested,ih d (by omega)]
      have ht := parityCost a c t false x
      dsimp [useParity] at *
      rw [Rat.natCast_add]; grind

def witness (a c : Rat) (t : Bool) (w d : Nat) : Policy w (2^(w-d)) where
  write := old d
  program := table a c t w d
  tagBound := by
    intro x hx
    have h := oldFits d x; rw [(worldWidth _ _).mp hx] at h; exact h
  columns := tableLength a c t w d

theorem witnessLoss (a c : Rat) (t : Bool) (w d : Nat) (hd : d ≤ w) :
    riskSum a c (witness a c t w d) = (d:Rat)*c*c*((4^w:Nat):Rat) := by
  unfold riskSum
  have h (x : Input) (hx : x ∈ worlds w) :
      tested a c ((witness a c t w d).program ((witness a c t w d).write x)) x =
      (d:Rat)*c*c := by
    have hl := (worldWidth w x).mp hx
    show tested a c (table a c t w d (old d x)) x = _
    rw [← hl]
    exact storedLoss a c t d x (by omega)
  rw [rsCongr _ _ (fun _ => (d:Rat)*c*c) h,rsConst,worldN]
  grind

theorem optimal (P : Policy w L) (a c : Rat) (ha : c*c ≤ a*a)
    (d : Nat) (hd : 1 ≤ d ∧ d ≤ 3) (hdw : d ≤ w) (h : L ≤ 2^(w-d)) (t : Bool) :
    riskSum a c (witness a c t w d) ≤ riskSum a c P := by
  rw [witnessLoss a c t w d hdw]
  apply policyFloor P a c ha d hd
  have hm := Nat.mul_le_mul_right (2^d) h
  rw [← Nat.pow_add,Nat.sub_add_cancel hdw] at hm; exact hm

end Cut

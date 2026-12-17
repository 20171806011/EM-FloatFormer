import Policy

/- An arbitrary single binary response (even from the whole archive).
   The lower bound grants a decoder access to all counterfactual replies.
   The upper bound does NOT: old parity and a local read suffice. -/
namespace Cut
set_option maxHeartbeats 4000000

def gray (t : Bool) : Input → Word
  | [] => []
  | x::xs => look t x :: (x.1 ^^ x.2) :: gray t xs

theorem grayWidth (t : Bool) (x : Input) : (gray t x).length=2*x.length := by
  induction x <;> simp [gray, *] <;> omega

def unword (t : Bool) : Word → Input
  | b::p::ws => rebuild t b (b ^^ p) :: unword t ws
  | _ => []

theorem grayInv (t : Bool) (x : Input) : unword t (gray t x)=x := by
  induction x with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨p,q⟩
    cases t <;> cases p <;> cases q <;> simp_all [gray,unword,rebuild,look]

theorem grayGap (a c : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a) (t : Bool) (x y : Pair) :
    let z := source a c t x - source a c t y
    let d : Nat := (if look t x = look t y then 0 else 1) +
             (if (x.1 ^^ x.2) = (y.1 ^^ y.2) then 0 else 1)
    4*c*c*(d:Rat) ≤ z*z := by
  have h1 := Rat.mul_le_mul_of_nonneg_right ha hc
  have h2 := Rat.mul_le_mul_of_nonneg_right ha (by grind : 0 ≤ a)
  have h3 := sqNonneg c
  rcases x with ⟨p,q⟩
  rcases y with ⟨r,s⟩
  cases p <;> cases q <;> cases r <;> cases s <;> cases t <;>
    simp [source,mixed,sgn,look] <;> grind

def globalForms (a c : Rat) (t : Bool) : List Rat → List Form
  | [] => []
  | z::zs =>
    (fun w => source a c t (rebuild t (headB w) (headB w ^^ headB w.tail)) - z) ::
    ((globalForms a c t zs).map liftF).map liftF

theorem globalGap (a c : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a) (t : Bool)
    (x y : Input) (zs : List Rat) (hx : x.length=zs.length) (hy : y.length=zs.length) :
    4*c*c*(dist (gray t x) (gray t y):Rat) ≤
      spread (globalForms a c t zs) (gray t x) (gray t y) := by
  induction zs generalizing x y with
  | nil => simp at hx hy; subst x y; simp [gray,dist,spread,globalForms]
  | cons z zs ih =>
    cases x with
    | nil => simp at hx
    | cons p xs =>
      cases y with
      | nil => simp at hy
      | cons q ys =>
        have hg (r : Pair) : rebuild t (look t r) (look t r ^^ (r.1 ^^ r.2))=r := by
          rcases r with ⟨u,v⟩
          cases t <;> cases u <;> cases v <;> rfl
        have h1 := grayGap a c hc ha t p q
        have h2 := ih xs ys (by simpa using hx) (by simpa using hy)
        rw [gray,gray,dist,dist,globalForms,spread,liftSpread,liftSpread]
        simp only [Rat.natCast_add,headB,List.tail_cons,hg] at *
        grind

structure Oracle (w L : Nat) where
  tag : Input → Key
  predict : Key → List Rat
  legal : ∀ x ∈ worlds w, tag x ∈ keys w L
  width : ∀ k, (predict k).length=w

variable {w L : Nat}
def Oracle.bin (P : Oracle w L) (k : Key) :=
  (worlds w).filter (fun z => decide (P.tag z = k))

def Oracle.items (P : Oracle w L) (k : Key) (t : Bool) := (P.bin k).map (gray t)

theorem Oracle.distinct (P : Oracle w L) (k : Key) (t : Bool) : (P.items k t).Nodup := by
  have h : (P.bin k).Nodup := List.Pairwise.filter _ (tapesDistinct packets w (by decide))
  refine List.Pairwise.map _ ?_ h
  intro x y hxy he
  apply hxy
  simpa only [grayInv] using congrArg (unword t) he

theorem Oracle.size (P : Oracle w L) (k : Key) (t : Bool) :
    homogeneous (P.items k t) (2*w) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rw [grayWidth,(worldWidth w y).mp (List.mem_filter.mp hy).1]

def Oracle.cell (P : Oracle w L) (k : Key) (a c : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a) (t : Bool) :
    Cell (2*w) c where
  even := (P.items k t).filter (fun x => !(col x))
  odd := (P.items k t).filter col
  ne := List.Pairwise.filter _ (P.distinct k t)
  no := List.Pairwise.filter _ (P.distinct k t)
  he := by intro x hx; exact P.size k t x (List.mem_filter.mp hx).1
  ho := by intro x hx; exact P.size k t x (List.mem_filter.mp hx).1
  pe := by intro x hx; simpa using (List.mem_filter.mp hx).2
  po := by intro x hx; exact (List.mem_filter.mp hx).2
  fs := globalForms a c t (P.predict k)
  sep := by
    have aux (x : Word) (hx : x ∈ (P.items k t).filter (fun z => !(col z)) ++
        (P.items k t).filter col) : ∃ y, y.length=w ∧ gray t y=x := by
      have h : x ∈ P.items k t := by simp only [List.mem_append,List.mem_filter] at hx; grind
      obtain ⟨y,hy,he⟩ := List.mem_map.mp h
      exact ⟨y,(worldWidth w y).mp (List.mem_filter.mp hy).1,he⟩
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := aux x hx
    obtain ⟨v,hv,rfl⟩ := aux y hy
    exact globalGap a c hc ha t u v _ (hu.trans (P.width k).symm) (hv.trans (P.width k).symm)

theorem Oracle.binSum (P : Oracle w L) (f : Input → Rat) :
    rs (keys w L) (fun k => rs (P.bin k) f) = rs (worlds w) f := by
  have he (k : Key) : rs (P.bin k) f =
      rs (worlds w) (fun z => (eqb (P.tag z) k:Rat) * f z) := by
    rw [Oracle.bin,rsFilter]
    apply rsCongr
    intro x _
    by_cases h : P.tag x = k <;> simp [h,eqb]
  simp only [he]
  rw [rsSwap (keys w L) (worlds w) (fun k z => (eqb (P.tag z) k:Rat) * f z)]
  apply rsCongr
  intro x hx
  rw [rsScaleR,rsNat,single _ _ (keyDistinct w L),ite_eq_left (P.legal x hx)]
  simp

def Oracle.cut (P : Oracle w L) (a c : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a) (t : Bool) :=
  (keys w L).map (fun k => P.cell k a c hc ha t)

def Oracle.risk (P : Oracle w L) (a c : Rat) (t : Bool) :=
  rs (worlds w) (fun z => cost (globalForms a c t (P.predict (P.tag z))) (gray t z))

theorem Oracle.count (P : Oracle w L) (a c : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a) (t : Bool) :
    rowsN (P.cut a c hc ha t) = 4^w := by
  have h := P.binSum (fun _ => 1)
  have aux (k : Key) : rs (P.bin k) (fun _ => 1) = ((P.cell k a c hc ha t).n:Rat) := by
    have e := rsParts (P.items k t) col (fun _ => 1)
    simp only [rsConst, Rat.mul_one] at e
    rw [rsConst,Rat.mul_one]
    apply Eq.trans _ e.symm
    simp [Oracle.items]
  simp only [aux,rsNat,rsConst,worldN] at h
  have hm {α γ : Type} (xs : List α) (f : α → γ) (g : γ → Nat) :
      total (xs.map f) g = total xs (fun x => g (f x)) := by
    induction xs <;> simp_all [total]
  unfold rowsN Oracle.cut
  rw [hm]
  apply Rat.natCast_inj.mp; simpa using h

theorem Oracle.loss (P : Oracle w L) (a c : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a) (t : Bool) :
    losses (P.cut a c hc ha t) = P.risk a c t := by
  unfold losses Oracle.cut Oracle.risk
  rw [rsMap,← P.binSum]
  apply rsCongr; intro k _
  change rs ((P.items k t).filter (fun x => !(col x)) ++ (P.items k t).filter col)
    (cost (globalForms a c t (P.predict k))) = _
  rw [rsParts,Oracle.items,rsMap]
  apply rsCongr; intro x hx
  rw [of_decide_eq_true (List.mem_filter.mp hx).2]

theorem Oracle.budget (P : Oracle w L) (a c : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a) (t : Bool)
    (d : Nat) (h : L*2^d ≤ 2^w) :
    (P.cut a c hc ha t).length * 2^d ≤ rowsN (P.cut a c hc ha t) := by
  rw [P.count,Oracle.cut,List.length_map,keyN]
  have h2 : 2^w * 2^w = 4^w := by rw [← Nat.pow_add,← Nat.two_mul,Nat.pow_mul]
  have h3 := Nat.mul_le_mul_right (2^w) h
  grind

theorem oracleFloor (P : Oracle w L) (a c : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a) (t : Bool)
    (d : Nat) (hd : 1 ≤ d ∧ d ≤ 3) (h : L*2^d ≤ 2^w) :
    (d:Rat)*c*c*((4^w:Nat):Rat) ≤ P.risk a c t := by
  have ht := exactThree (P.cut a c hc ha t) d hd (P.budget a c hc ha t d h)
  rw [P.count,P.loss] at ht; exact ht

theorem allOracles (P : Oracle w L) (a c : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a) (t : Bool)
    (d : Nat) (h : L*2^d ≤ 2^w) :
    let n := ((4^w:Nat):Rat)
    let s := ((2^d:Nat):Rat)
    2*c*c*n*s ≤ P.risk a c t*s + 2*c*c*n ∧
    4*c*c*n*s ≤ P.risk a c t*s + 8*c*c*n := by
  have ht := causalFloor (P.cut a c hc ha t) d (P.budget a c hc ha t d h)
  rw [P.count,P.loss] at ht; exact ht

theorem oracleOptimal (P : Oracle w L) (a c : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a)
    (d : Nat) (hd : 1 ≤ d ∧ d ≤ 3) (hdw : d ≤ w) (h : L ≤ 2^(w-d)) (t : Bool) :
    riskSum a c (witness a c t w d) ≤ P.risk a c t := by
  rw [witnessLoss a c t w d hdw]
  apply oracleFloor P a c hc ha t d hd
  have hm := Nat.mul_le_mul_right (2^d) h
  rw [← Nat.pow_add,Nat.sub_add_cancel hdw] at hm; exact hm

def ordinary (a c : Rat) (t : Bool) : List Rat → Input → Rat
  | z::zs,x::xs => (source a c t x-z)*(source a c t x-z)+ordinary a c t zs xs
  | _,_ => 0

theorem ordinaryLoss (a c : Rat) (t : Bool) (zs : List Rat) (x : Input) (h : x.length=zs.length) :
    cost (globalForms a c t zs) (gray t x) = ordinary a c t zs x := by
  induction zs generalizing x with
  | nil => rfl
  | cons z zs ih =>
    cases x with
    | nil => simp at h
    | cons p ps =>
      have hg : rebuild t (look t p) (look t p ^^ (p.1 ^^ p.2))=p := by
        rcases p with ⟨u,v⟩
        cases t <;> cases u <;> cases v <;> rfl
      rw [gray,globalForms,cost,liftCost,liftCost,ordinary]
      simp only [headB,List.tail_cons,hg,ih ps (by simpa using h)]

end Cut

import Loss

/- A simultaneous cut for old labels and one raw read per late query.
   The vector of all possible late answers is an analysis device, not
   a receipt given to the agent. -/
namespace Cut
set_option maxHeartbeats 3000000

abbrev Pair := Bool × Bool
def sgn (x : Bool) : Rat := if x then 1 else -1
def mixed (a c : Rat) (t : Bool) (x y : Rat) := if t then a*y-c*x else a*x+c*y
def source (a c : Rat) (t : Bool) (z : Pair) := mixed a c t (sgn z.1) (sgn z.2)

theorem properScore (u z : Rat) :
    ((1+u)/2)*((1-z)*(1-z)) + ((1-u)/2)*((-1-z)*(-1-z)) =
    (1-u*u)+(u-z)*(u-z) := by grind

theorem blindGram (a c x y : Rat) :
    mixed a c false x y * mixed a c false x y + mixed a c true x y * mixed a c true x y =
    (a*a+c*c)*(x*x+y*y) := by simp only [mixed]; grind

theorem blindEqual (x y : Rat) :
    mixed (4/8) (3/8) false x y * mixed (4/8) (3/8) false x y +
    mixed (4/8) (3/8) true x y * mixed (4/8) (3/8) true x y =
    mixed (5/8) 0 false x y * mixed (5/8) 0 false x y +
    mixed (5/8) 0 true x y * mixed (5/8) 0 true x y := by
  rw [blindGram,blindGram]; grind

structure Act where
  orient : Bool
  address : Bool
  answer : Bool → Rat

def look (i : Bool) (z : Pair) := if i then z.2 else z.1
def rebuild (i b u : Bool) : Pair := if i then (u,b) else (b,u)

theorem oneRebuild (i : Bool) (z : Pair) :
    rebuild i (look i z) (look (!i) z) = z := by cases i <;> rfl

def err (a c : Rat) (p : Act) (v u : Bool) :=
    source a c p.orient (rebuild p.address v u) - p.answer v

theorem oneGap (a c : Rat) (p : Act) (v u u' : Bool) (ha : c*c ≤ a*a) :
    4*c*c*((if u=u' then 0 else 1 : Nat):Rat) ≤
       (err a c p v u-err a c p v u')*(err a c p v u-err a c p v u') := by
  rcases p with ⟨t,i,z⟩
  cases t <;> cases i <;> cases v <;> cases u <;> cases u' <;>
    simp [err,source,mixed,rebuild,sgn] <;> grind

def headB : Word → Bool | [] => false | b::_ => b
def liftF (f : Form) : Form := fun x => f x.tail

def forms (a c : Rat) : List Act → Word → List Form
  | p::ps,v::vs => (fun x => err a c p v (headB x)) :: (forms a c ps vs).map liftF
  | _,_ => []

theorem liftCost (fs : List Form) (x : Word) :
    cost (fs.map liftF) x = cost fs x.tail := by
  induction fs <;> simp_all [liftF,cost]

theorem liftSpread (fs : List Form) (x y : Word) :
    spread (fs.map liftF) x y = spread fs x.tail y.tail := by
  induction fs <;> simp_all [liftF,spread]

theorem separation (a c : Rat) (ps : List Act) (vis x y : Word) (ha : c*c ≤ a*a)
    (hv : vis.length = ps.length) (hx : x.length = ps.length) (hy : y.length = ps.length) :
    4*c*c*(dist x y:Rat) ≤ spread (forms a c ps vis) x y := by
  induction ps generalizing vis x y with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at hv hx hy
    subst x y vis; simp [forms,dist,spread]
  | cons p ps ih =>
    cases vis with
    | nil => simp at hv
    | cons v vs =>
      cases x with
      | nil => simp at hx
      | cons b xs =>
        cases y with
        | nil => simp at hy
        | cons b' ys =>
          have h1 := oneGap a c p v b b' ha
          have h2 := ih vs xs ys (by simpa using hv) (by simpa using hx) (by simpa using hy)
          rw [forms,dist,spread,liftSpread,Rat.natCast_add]
          simp only [headB,List.tail_cons]; grind

def view (k : Bool) : List Act → List Pair → Word
  | p::ps,z::zs => look (p.address ^^ k) z :: view k ps zs
  | _,_ => []

theorem viewWidth (k : Bool) (ps : List Act) (zs : List Pair) (h : zs.length=ps.length) :
    (view k ps zs).length=ps.length := by
  induction ps generalizing zs with
  | nil => cases zs <;> simp_all [view]
  | cons p ps ih =>
    cases zs with
    | nil => simp at h
    | cons z zs => simp [view,ih zs (by simpa using h)]

theorem viewInj (ps : List Act) (xs ys : List Pair)
    (hx : xs.length=ps.length) (hy : ys.length=ps.length)
    (hv : view false ps xs = view false ps ys) (hu : view true ps xs = view true ps ys) :
    xs = ys := by
  induction ps generalizing xs ys with
  | nil => simp_all
  | cons p ps ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        simp [view] at hv hu
        have h := ih xs ys (by simpa using hx) (by simpa using hy) hv.2 hu.2
        have e : x=y := by
          calc
            x = _ := (oneRebuild p.address x).symm
            _ = _ := by rw [hv.1,hu.1]
            _ = y := oneRebuild p.address y
        rw [e,h]

def tested (a c : Rat) : List Act → List Pair → Rat
  | p::ps,x::xs =>
    let e := source a c p.orient x - p.answer (look p.address x)
    e*e + tested a c ps xs
  | _,_ => 0

theorem actualLoss (a c : Rat) (ps : List Act) (xs : List Pair) :
    tested a c ps xs =
    cost (forms a c ps (view false ps xs)) (view true ps xs) := by
  induction ps generalizing xs with
  | nil => simp [tested,forms,cost]
  | cons p ps ih =>
    cases xs with
    | nil => simp [tested,forms,cost,view]
    | cons x xs =>
      simp only [tested,view,forms,cost,liftCost,headB,List.tail_cons,ih]
      simp [err,oneRebuild]

/- A bundle is a cell of one fixed message and one fixed orientation
   profile.  Different messages can have different readouts. -/
structure Bundle (w : Nat) where
  ps : List Act
  vis : Word
  even : List (List Pair)
  odd : List (List Pair)
  np : ps.length=w
  nv : vis.length=w
  nd0 : even.Nodup
  nd1 : odd.Nodup
  legit : ∀ z ∈ even++odd, z.length=w ∧ view false ps z=vis
  par0 : ∀ z ∈ even, col (view true ps z)=false
  par1 : ∀ z ∈ odd, col (view true ps z)=true

variable {w : Nat}

theorem noDuplicates (g : Bundle w) (zs : List (List Pair)) (h : zs.Nodup)
    (sub : ∀ z ∈ zs, z ∈ g.even++g.odd) :
    (zs.map (view true g.ps)).Nodup := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hn,hz⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hh
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hh
      obtain ⟨h1,h2⟩ := g.legit _ (sub y (by simp [hy]))
      obtain ⟨h3,h4⟩ := g.legit _ (sub z (by simp))
      have he' := viewInj g.ps y z (h1.trans g.np.symm) (h3.trans g.np.symm)
        (h2.trans h4.symm) he
      exact hn (he' ▸ hy)
    · exact ih hz (by intro y hy; exact sub y (by simp [hy]))

theorem widthOf (g : Bundle w) (zs : List (List Pair))
    (sub : ∀ z ∈ zs, z ∈ g.even++g.odd) : homogeneous (zs.map (view true g.ps)) w := by
  intro u hu
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hu
  rw [← he]
  exact (viewWidth true g.ps x ((g.legit _ (sub x hx)).1.trans g.np.symm)).trans g.np

def convert (g : Bundle w) (a c : Rat) (ha : c*c ≤ a*a) : Cell w c where
  even := g.even.map (view true g.ps)
  odd := g.odd.map (view true g.ps)
  ne := noDuplicates g g.even g.nd0 (by intro z hz; simp [hz])
  no := noDuplicates g g.odd g.nd1 (by intro z hz; simp [hz])
  he := widthOf g _ (by intro z hz; simp [hz])
  ho := widthOf g _ (by intro z hz; simp [hz])
  pe := by
    intro x hx
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
    rw [← he]; exact g.par0 y hy
  po := by
    intro x hx
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
    rw [← he]; exact g.par1 y hy
  fs := forms a c g.ps g.vis
  sep := by
    intro x hx y hy
    have hw := widthOf g (g.even++g.odd) (by intro z hz; exact hz)
    rw [List.map_append] at hw
    exact separation _ _ _ _ _ _ ha (g.nv.trans g.np.symm) ((hw _ hx).trans g.np.symm)
      ((hw _ hy).trans g.np.symm)

theorem rowCount (g : Bundle w) (a c : Rat) (ha : c*c ≤ a*a) :
    (convert g a c ha).n = (g.even++g.odd).length := by
  simp [Cell.n,Cell.rows,convert]

theorem rsMap {α β : Type} (xs : List α) (f : α → β) (g : β → Rat) :
    rs (xs.map f) g = rs xs (fun x => g (f x)) := by
  induction xs <;> simp_all [rs]

theorem rsCongr {α : Type} (xs : List α) (f g : α → Rat) (h : ∀ x ∈ xs, f x = g x) :
    rs xs f = rs xs g := by
  apply Rat.le_antisymm
  · apply rsMono; intro x hx; rw [h x hx]; exact Rat.le_refl
  · apply rsMono; intro x hx; rw [h x hx]; exact Rat.le_refl

theorem rowLoss (g : Bundle w) (a c : Rat) (ha : c*c ≤ a*a) :
    (convert g a c ha).loss = rs (g.even++g.odd) (tested a c g.ps) := by
  change rs (g.even.map _ ++ g.odd.map _) (cost (forms a c g.ps g.vis)) = _
  rw [← List.map_append,rsMap]
  apply rsCongr
  intro x hx
  rw [actualLoss,(g.legit _ hx).2]

def casesN (gs : List (Bundle w)) := total gs (fun g => (g.even++g.odd).length)
def runLoss (a c : Rat) (gs : List (Bundle w)) :=
  rs gs (fun g => rs (g.even++g.odd) (tested a c g.ps))

theorem counted (gs : List (Bundle w)) (a c : Rat) (ha : c*c ≤ a*a) :
    rowsN (gs.map (fun g => convert g a c ha)) = casesN gs := by
  induction gs <;> simp_all [rowsN,casesN,total,rowCount]

theorem charged (gs : List (Bundle w)) (a c : Rat) (ha : c*c ≤ a*a) :
    losses (gs.map (fun g => convert g a c ha)) = runLoss a c gs := by
  induction gs <;> simp_all [losses,runLoss,rs,rowLoss]

theorem directConverse (gs : List (Bundle w)) (d : Nat)
    (hd : 1 ≤ d ∧ d ≤ 3) (hcap : gs.length * 2^d ≤ casesN gs)
    (a c : Rat) (ha : c*c ≤ a*a) :
    (d:Rat)*c*c*(casesN gs:Rat) ≤ runLoss a c gs := by
  have h := exactThree (gs.map (fun g => convert g a c ha)) d hd (by
    rw [List.length_map,counted]; exact hcap)
  rw [counted,charged] at h
  exact h

def useParity (a c : Rat) (t known : Bool) (par : Bool) (b : Bool) :=
    if known then source a c t (rebuild t b (b ^^ par)) else a * sgn b

theorem parityCost (a c : Rat) (t known : Bool) (z : Pair) :
    let e := source a c t z - useParity a c t known (z.1 ^^ z.2) (look t z)
    e*e = if known then 0 else c*c := by
  rcases z with ⟨x,y⟩
  cases t <;> cases x <;> cases y <;> cases known <;>
    simp [useParity,source,mixed,rebuild,look,sgn] <;> grind

end Cut

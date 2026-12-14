import Labels

namespace RF4
open Width

structure Machine (K L : Width) where
   read1 : Cut
   put1 : Bool → Bool
   read2 : Bool → Cut
   put2 : Bool → Bool → Tag K
   read3 : Tag K → Cut
   put3 : Tag K → Bool → Tag L
   answer : Tag L → Digit

variable {K L : Width} {keep active : Bool}

def legal (keep active : Bool) (R : Machine K L) : Prop :=
   (keep=false → R.put1 false=R.put1 true) ∧
   (active=false → R.read2 false=R.read2 true ∧ ∀ i j, R.read3 i = R.read3 j)

def Machine.last (R : Machine K L) (k : Tag K) : Tail :=
   ⟨R.read3 k, R.answer (R.put3 k false), R.answer (R.put3 k true)⟩

def normal (R : Machine K L) : Tree :=
   ⟨R.read1, R.read2 (R.put1 false), R.read2 (R.put1 true),
     R.last (R.put2 (R.put1 false) false), R.last (R.put2 (R.put1 false) true),
     R.last (R.put2 (R.put1 true) false), R.last (R.put2 (R.put1 true) true)⟩

theorem toTree (R : Machine K L) (h : legal keep active R) :
    ∃ B, fits keep K L active B (normal R) := by
   obtain ⟨B,hb,hl,hf⟩ := anyDecoder L R.answer
   have h' : ∀ k, approved B (R.last k) := fun k => ⟨hf _,hf _⟩
   refine ⟨B,hb,hl,h' _,h' _,h' _,h' _,anyLabels K R.last _ _ _ _,?_,?_⟩
   · intro hk
     simp only [normal,h.1 hk,and_self]
   · intro ha
     have h2 : ∀ i j, R.read2 i=R.read2 j := by
       intro i j; cases i <;> cases j <;> simp [(h.2 ha).1]
     exact ⟨h2 _ _,(h.2 ha).2 _ _,(h.2 ha).2 _ _,(h.2 ha).2 _ _⟩

def program (B : Book) (keep : Bool) (a b c : Cut)
    (g : Tag K → Tail) (i j k n : Tag K) : Machine K B.width :=
   ⟨a, fun x => keep && x, fun x => if x then c else b,
    fun x y => if x then (if y then n else k) else (if y then j else i),
    fun s => (g s).cut, fun s y => B.encode (if y then (g s).pos else (g s).neg), B.code⟩

theorem programLast (B : Book) (a b c : Cut) (g : Tag K → Tail) (i j k n s : Tag K)
    (hs : approved B (g s)) :
    (program B keep a b c g i j k n).last s = g s := by
   simp [Machine.last,program,bookRoundtrip B _ hs.1,bookRoundtrip B _ hs.2]

theorem programLegal {B : Book} {a b c : Cut} {u v w z : Tail}
    {g : Tag K → Tail} {i j k n : Tag K}
    (h : fits keep K B.width active B ⟨a,b,c,u,v,w,z⟩)
    (hs : ∀ m, g m=u ∨ g m=v ∨ g m=w ∨ g m=z) :
    legal keep active (program B keep a b c g i j k n) := by
  constructor
  · intro hk; simp [program,hk]
  · intro ha
    have he := h.2.2.2.2.2.2.2.2 ha
    dsimp only at he
    have hc : ∀ m, (g m).cut = z.cut := by
      intro m
      rcases hs m with h' | h' | h' | h' <;> rw [h'] <;> simp [he.2.1,he.2.2.1,he.2.2.2]
    exact ⟨he.1, fun s t => (hc s).trans (hc t).symm⟩

theorem fromTreeStrong {B : Book} {T : Tree} (h : fits keep K L active B T) :
   ∃ R : Machine K L, legal keep active R ∧ normal R=T ∧
    (T.left=T.right → R.read2 false=R.read2 true) ∧
    (T.p.cut=T.q.cut ∧ T.q.cut=T.r.cut ∧ T.r.cut=T.s.cut → ∀ i j, R.read3 i=R.read3 j) := by
  rcases T with ⟨a,b,c,u,v,w,z⟩
  have hl := h.2.1
  subst L
  obtain ⟨g,i,j,k,n,hi,hj,hk,hn,hs⟩ := packLabels h.2.2.2.2.2.2.1
  refine ⟨program B keep a b c g i j k n,programLegal h hs,?_,?_,?_⟩
  case refine_2 => exact fun h' => h'
  case refine_3 =>
    intro h'
    dsimp only at h'
    have hc : ∀ idx, (g idx).cut = z.cut := by
      intro idx
      rcases hs idx with he | he | he | he <;> rw [he] <;> simp [h'.1,h'.2.1,h'.2.2]
    exact fun s t => (hc s).trans (hc t).symm
  have hm : ∀ m, (program B keep a b c g i j k n).last m = g m := by
    intro m
    apply programLast
    rcases hs m with h' | h' | h' | h' <;> rw [h']
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
  simp only [normal,hm]
  cases keep
  · have he := h.2.2.2.2.2.2.2.1 rfl
    dsimp only at he
    simp [program,hi,hj,he.1,he.2.1,he.2.2]
  · simp [program,hi,hj,hk,hn]

theorem fromTree {B : Book} {T : Tree} (h : fits keep K L active B T) :
   ∃ R : Machine K L, legal keep active R ∧ normal R=T := by
  obtain ⟨R,hl,he,_⟩ := fromTreeStrong h
  exact ⟨R,hl,he⟩

theorem machineIff (T : Tree) :
    (∃ R : Machine K L, legal keep active R ∧ normal R=T) ↔
    ∃ B, fits keep K L active B T := by
  constructor
  · rintro ⟨R,hR,rfl⟩
    exact toTree R hR
  · rintro ⟨B,hB⟩; exact fromTree hB

end RF4

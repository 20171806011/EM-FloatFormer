import CoreCube

/-! Explicit families of distinguishing threshold triples.
    Axes in each statement are already ordered for that witness. -/
namespace Late
set_option maxHeartbeats 2000000

structure XYZ where
  a : Nat
  b : Nat
  c : Nat
deriving DecidableEq, Repr

def valid (q t : Nat) := 1 ≤ t ∧ t < q
def tests (q : Nat) (t : XYZ) := valid q t.a ∧ valid q t.b ∧ valid q t.c
def inside (q d x : Nat) := d ≤ x ∧ x + d < q
def inner (q d : Nat) (x : XYZ) :=
  inside q d x.a ∧ inside q d x.b ∧ inside q d x.c

def bit (x t : Nat) : Bool := decide (t ≤ x)
def soft (x t : Nat) : Bool := decide (t = x ∨ t = x+1)
def mask (x t : XYZ) : V := ⟨bit x.a t.a, bit x.b t.b, bit x.c t.c⟩
def flags (x t : XYZ) : V := ⟨soft x.a t.a, soft x.b t.b, soft x.c t.c⟩
def failAt (s : Book) (x z t : XYZ) :=
  ∀ y : V, 1 ≤ regret s (mask x t) (flags x t) y +
                    regret s (mask z t) (flags z t) y

def side (q : Nat) (b : Bool) (i : Nat) := if b then i+1 else q-1-i
def near (x z : Nat) := if x ≤ z then x else x+1
def gap (x z : Nat) := max x z - min x z
def mid (x z i : Nat) := min x z + 1 + i

theorem side_inj {q d : Nat} (b : Bool) (hd : d < q) :
    Function.Injective (fun i : Fin d => side q b i.val) := by
  intro i j h
  apply Fin.ext
  change side q b i.val = side q b j.val at h; unfold side at h; split at h <;> omega

theorem side_ok {q d x i : Nat} (b : Bool) (hx : inside q d x) (hi : i < d) :
    valid q (side q b i) ∧ bit x (side q b i) = b := by
  unfold inside at hx
  cases b <;> simp [valid,bit,side] <;> omega

theorem near_ok {q d x z : Nat} (h : 0 < d) (hx : inside q d x) :
    valid q (near x z) ∧ bit x (near x z) = bit z (near x z) ∧ soft x (near x z) := by
  unfold inside at hx
  unfold near
  split <;> simp [valid,bit,soft] <;> omega

theorem mid_ok {q x z i : Nat} (hx : x < q) (hz : z < q) (hi : i < gap x z) :
    valid q (mid x z i) ∧ bit x (mid x z i) = decide (z < x) ∧
      bit z (mid x z i) = !(decide (z < x)) := by
  unfold gap at hi
  by_cases h : x ≤ z
  · simp [valid,mid,bit, Nat.min_eq_left h, Nat.max_eq_right h] at * <;> grind
  · have h1 : z ≤ x := by omega
    simp [valid,mid,bit, Nat.min_eq_right h1, Nat.max_eq_left h1] at * <;> grind

theorem mid_inj (x z : Nat) :
    Function.Injective (fun i : Fin (gap x z) => mid x z i.val) := by
  intro i j h; apply Fin.ext; change mid x z i.val = mid x z j.val at h; unfold mid at h; omega

theorem parity_fix (a b e : Bool) :
    alternate e ⟨a,b,(a ^^ b) ^^ e⟩ ∧ alternate e ⟨!a,!b,(a ^^ b) ^^ e⟩ := by
  cases a <;> cases b <;> cases e <;> decide

theorem parity_lose (b e : Bool) :
    alternate e ⟨false,b,(!b) ^^ e⟩ = false ∧ alternate e ⟨true,b,(!b) ^^ e⟩ := by
  cases b <;> cases e <;> decide

def Many (s : Book) (x z : XYZ) (q : Nat) (A : Type) :=
  ∃ g : A → XYZ, Function.Injective g ∧ ∀ a, tests q (g a) ∧ failAt s x z (g a)

theorem gap_hit {q d : Nat} {x z : XYZ} (hx : inner q d x) (hz : inner q d z)
    (e : Bool) : Many (alternate e) x z q (Fin (z.a - x.a - 1) × Fin d) := by
  let b := bit x.b (near x.b z.b)
  let c := (!b) ^^ e
  refine ⟨fun ⟨i,j⟩ => ⟨x.a + 2 + i.val, near x.b z.b, side q c j.val⟩,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨l,m⟩ h
    simp only [XYZ.mk.injEq, true_and] at h
    have hd := hx.2.2.2
    have hj : j=m := side_inj c (by omega) h.2
    have hi : i=l := Fin.ext (by omega)
    rw [hi,hj]
  rintro ⟨i,j⟩
  have hza := hz.1.2
  have ha : valid q (x.a+2+i.val) := by unfold valid; omega
  have ha1 : bit x.a (x.a+2+i.val) = false := by simp [bit]; omega
  have ha2 : bit z.a (x.a+2+i.val) = true := by simp [bit]; omega
  have ha3 : soft x.a (x.a+2+i.val) = false := by simp [soft]; omega
  have hj := j.isLt
  obtain ⟨hb,hb1,hb2⟩ := near_ok (z:=z.b) (by omega) hx.2.1
  obtain ⟨hc,hc1⟩ := side_ok c hx.2.2 j.isLt
  have hc2 := (side_ok c hz.2.2 j.isLt).2
  refine ⟨⟨ha,hb,hc⟩,?_⟩
  intro y
  apply hard_split
  · simp only [mask,ha1,hc1]; exact (parity_lose b e).1
  · simp only [mask,ha2,hc2,← hb1]; exact (parity_lose b e).2
  · simp [mask,ha1,ha2]
  · exact ha3
  · exact hb2

theorem box_inj {A B C : Type} {f : A → Nat} {g : B → Nat} {h : C → Nat}
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h) :
    Function.Injective (fun w : A × B × C => XYZ.mk (f w.1) (g w.2.1) (h w.2.2)) := by
  rintro ⟨i,j,k⟩ ⟨u,v,w⟩ he
  simp only [XYZ.mk.injEq] at he
  rw [hf he.1,hg he.2.1,hh he.2.2]

theorem pair_hit {q d : Nat} {x z : XYZ} (hx : inner q d x) (hz : inner q d z)
    (e : Bool) : Many (alternate e) x z q (Fin (gap x.a z.a) × Fin (gap x.b z.b) × Fin d) := by
  let a := decide (z.a < x.a)
  let b := decide (z.b < x.b)
  let c := (a ^^ b) ^^ e
  have ht := hx.2.2.2
  refine ⟨_,box_inj (mid_inj x.a z.a) (mid_inj x.b z.b) (side_inj (q:=q) (d:=d) c (by omega)),?_⟩
  rintro ⟨i,j,k⟩
  have hxa := hx.1.2
  have hza := hz.1.2
  have hxb := hx.2.1.2
  have hzb := hz.2.1.2
  obtain ⟨ha,ha1,ha2⟩ := mid_ok (q:=q) (by omega) (by omega) i.isLt
  obtain ⟨hb,hb1,hb2⟩ := mid_ok (q:=q) (by omega) (by omega) j.isLt
  obtain ⟨hc,hc1⟩ := side_ok c hx.2.2 k.isLt
  have hc2 := (side_ok c hz.2.2 k.isLt).2
  refine ⟨⟨ha,hb,hc⟩,?_⟩
  intro y
  apply retained_split
  · simp only [mask,ha1,hb1,hc1]; exact (parity_fix a b e).1
  · simp only [mask,ha2,hb2,hc2]; exact (parity_fix a b e).2
  · simp [mask,ha1,ha2]

theorem edge_hit {q d : Nat} {x z : XYZ} (hx : inner q d x) (hz : inner q d z)
    (s : Book) (he : edgeA s) :
    Many s x z q (Fin (gap x.a z.a) × Fin d × Fin d) := by
  obtain ⟨b,c,h0,h1⟩ := edge_form s he
  have hk (a : Bool) : s ⟨a,b,c⟩ := by cases a <;> assumption
  have ht := hx.2.2.2
  refine ⟨_,box_inj (mid_inj x.a z.a) (side_inj (q:=q) (d:=d) b (by omega))
                (side_inj (q:=q) (d:=d) c (by omega)),?_⟩
  rintro ⟨i,j,k⟩
  have hxa := hx.1.2
  have hza := hz.1.2
  obtain ⟨ha,ha1,ha2⟩ := mid_ok (q:=q) (by omega) (by omega) i.isLt
  obtain ⟨hb,hb1⟩ := side_ok b hx.2.1 j.isLt
  have hb2 := (side_ok b hz.2.1 j.isLt).2
  obtain ⟨hc,hc1⟩ := side_ok c hx.2.2 k.isLt
  have hc2 := (side_ok c hz.2.2 k.isLt).2
  refine ⟨⟨ha,hb,hc⟩,?_⟩
  intro y
  apply retained_split
  · simp only [mask,hb1,hc1]; apply hk
  · simp only [mask,hb2,hc2]; apply hk
  · simp [mask,ha1,ha2]

theorem diag_hit {q d : Nat} {x z : XYZ} (hx : inner q d x) (hz : inner q d z)
    (s : Book) (he : diagA s)
    (ho : ((decide (z.b < x.b) ^^ decide (z.c < x.c)) == !s ⟨false,false,false⟩)) :
    Many s x z q (Fin d × Fin (gap x.b z.b) × Fin (gap x.c z.c)) := by
  have ht := hx.2.2.2
  refine ⟨_,box_inj (side_inj (q:=q) (d:=d) true (by omega))
                (mid_inj x.b z.b) (mid_inj x.c z.c),?_⟩
  rintro ⟨i,j,k⟩
  have hxb := hx.2.1.2
  have hzb := hz.2.1.2
  have hxc := hx.2.2.2
  have hzc := hz.2.2.2
  obtain ⟨hb,hb1,hb2⟩ := mid_ok (q:=q) (by omega) (by omega) j.isLt
  obtain ⟨hc,hc1,hc2⟩ := mid_ok (q:=q) (by omega) (by omega) k.isLt
  have ha := (side_ok true hx.1 i.isLt).1
  refine ⟨⟨ha,hb,hc⟩,?_⟩
  intro y
  apply retained_split
  · rw [diag_form s he]; simpa only [mask,hb1,hc1]
  · rw [diag_form s he]; simp only [mask,hb2,hc2]
    have inv (a b : Bool) : ((!a) ^^ (!b)) = (a ^^ b) := by
      cases a <;> cases b <;> rfl
    rw [inv]; exact ho
  · simp [mask,hb1,hb2]

end Late

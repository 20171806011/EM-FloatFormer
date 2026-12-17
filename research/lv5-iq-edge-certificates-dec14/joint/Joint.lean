import Std

/- Arithmetic core of zero-error edge recovery. Rows outside the support are zero.
Single row: a length, b offset. Multiple rows: a first count, b last count. -/
namespace Joint

structure Run where
  i : Nat
  k : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

structure Valid (B R : Nat) (p : Run) : Prop where
  order : p.i ≤ p.k
  within : p.k < R
  positive : 0 < p.a
  bound : p.a ≤ B
  one : p.i = p.k → p.a + p.b ≤ B
  many : p.i ≠ p.k → 0 < p.b ∧ p.b ≤ B

def row (B : Nat) (p : Run) (j : Nat) : Nat :=
  if j < p.i ∨ p.k < j then 0 else
  if j = p.i then p.a else if j = p.k then p.b else B

def Close (B q : Nat) (p r : Run) : Prop :=
  ∀ j, row B p j ≤ row B r j + q ∧ row B r j ≤ row B p j + q

def low (q : Nat) (p : Run) : Prop :=
  p.a ≤ q ∧ (p.i = p.k ∨ (p.k = p.i+1 ∧ p.b ≤ q))

instance (q : Nat) (p : Run) : Decidable (low q p) := by
  unfold low
  infer_instance

def firstHigh (q : Nat) (p : Run) : Nat := if p.a > q then p.i else p.i+1

variable {B R q : Nat} {p r : Run}

theorem runs_equal (i : p.i = r.i) (k : p.k = r.k)
    (a : p.a = r.a) (b : p.b = r.b) : p = r := by
  cases p; cases r; simp_all

theorem outside {j : Nat} (h : j < p.i ∨ p.k < j) : row B p j = 0 := by
  simp [row,h]

theorem left (v : Valid B R p) : row B p p.i = p.a := by
  simp [row,Nat.not_lt.mpr v.order]

theorem right (v : Valid B R p) (h : p.i ≠ p.k) : row B p p.k = p.b := by
  simp [row,Nat.not_lt.mpr v.order, Ne.symm h]

theorem solid {j : Nat} (h : p.i < j) (k : j < p.k) : row B p j = B := by
  unfold row; split
  · omega
  · split
    · omega
    · split <;> omega

theorem touches {j : Nat} (h : 0 < row B p j) : p.i ≤ j ∧ j ≤ p.k := by
  by_cases o : j < p.i ∨ p.k < j
  · rw [outside o] at h; omega
  · omega

theorem low_bound (l : low q p) (j : Nat) : row B p j ≤ q := by
  unfold low at l
  unfold row; split
  · omega
  · split
    · omega
    · split <;> omega

theorem high_witness (v : Valid B R p) (u : q < B) (l : ¬low q p) :
    q < row B p (firstHigh q p) := by
  unfold firstHigh
  split
  · rw [left v]; assumption
  · have := v.order
    unfold low at l
    by_cases adj : p.k = p.i+1
    · rw [← adj, right v (by omega)]; omega
    · rw [solid (by omega) (by omega)]; assumption

theorem low_iff (v : Valid B R p) (u : q < B) :
    low q p ↔ ∀ j, row B p j ≤ q := by
  refine ⟨low_bound, fun h => ?_⟩
  by_cases l : low q p
  · exact l
  · exact False.elim ((Nat.not_lt.mpr (h _)) (high_witness v u l))

theorem clique (l : low q p) (m : low q r) : Close B q p r := by
  intro j
  have := low_bound (B:=B) l j
  have := low_bound (B:=B) m j
  omega

theorem close_symm (c : Close B q p r) : Close B q r p :=
  fun j => (c j).symm

theorem shared (v : Valid B R p) (u : q < B) (l : ¬low q p)
    (c : Close B q p r) : r.i ≤ firstHigh q p ∧ firstHigh q p ≤ r.k := by
  have := (c (firstHigh q p)).1
  have := high_witness v u l
  apply touches (B:=B)
  omega

theorem short_jump (v : Valid B R p) (u : q < B) (l : ¬low q p)
    (c : Close B q p r) : r.i ≤ p.i+1 ∧ p.k ≤ r.k+1 := by
  have j := shared v u l c
  have k := touches (B:=B) (Nat.zero_lt_of_lt (high_witness v u l))
  constructor
  · unfold firstHigh at j
    split at j <;> omega
  · by_cases h : p.k ≤ r.k+1
    · exact h
    · have bad := (c (r.k+1)).1
      rw [solid (by omega) (by omega), outside (by omega)] at bad; omega

theorem residue {x y : Nat} (a : x ≤ y + q) (b : y ≤ x + q)
    (m : x % (q+1) = y % (q+1)) : x = y := by
  have xx := Nat.div_add_mod x (q+1)
  have yy := Nat.div_add_mod y (q+1)
  rcases Nat.lt_trichotomy (x / (q+1)) (y / (q+1)) with h|h|h
  · have := Nat.mul_le_mul_left (q+1) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this; omega
  · rw [h] at xx; omega
  · have := Nat.mul_le_mul_left (q+1) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this; omega

theorem pack_lt {x y w d : Nat} (i : x < d) (j : y < w) :
    x*w+y < d*w := by
  have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt i)
  rw [Nat.succ_mul] at this; omega

theorem pack_inj {x x' y y' w : Nat} (i : y < w) (j : y' < w)
    (eq : x*w+y = x'*w+y') : x = x' ∧ y = y' := by
  rcases Nat.lt_trichotomy x x' with h|h|h
  · have := pack_lt h i; omega
  · rw [h] at eq; omega
  · have := pack_lt h j; omega

def tag (B q : Nat) (p : Run) : Nat :=
  let w := q+1
  if p.i = p.k then p.b*w+p.a%w
  else B*w + (((2*(p.i%2)+p.k%2)*w+p.a%w)*w+p.b%w)

def palette (B q : Nat) : Nat := B*(q+1)+4*(q+1)*(q+1)

theorem tag_one (v : Valid B R p) (h : p.i = p.k) :
    tag B q p < B*(q+1) := by
  have := v.one h
  have := v.positive
  simp only [tag,ite_eq_left h]
  exact pack_lt (by omega) (Nat.mod_lt _ (by omega))

theorem tag_many (h : p.i ≠ p.k) : B*(q+1) ≤ tag B q p := by
  simp only [tag,ite_eq_right h]; omega

theorem tag_lt (v : Valid B R p) : tag B q p < palette B q := by
  unfold palette
  by_cases h : p.i = p.k
  · have := tag_one (q:=q) v h; omega
  · simp only [tag,ite_eq_right h]
    apply Nat.add_lt_add_left
    exact pack_lt (pack_lt (by omega) (Nat.mod_lt _ (by omega))) (Nat.mod_lt _ (by omega))

theorem tag_inj (v : Valid B R p) (w : Valid B R r) (u : q < B)
    (l : ¬low q p) (m : ¬low q r) (c : Close B q p r)
    (eq : tag B q p = tag B q r) : p = r := by
  have jj := short_jump v u l c
  have kk := short_jump w u m (close_symm c)
  by_cases h : p.i = p.k
  · by_cases z : r.i = r.k
    · simp only [tag,ite_eq_left h,ite_eq_left z] at eq
      obtain ⟨b,ar⟩ := pack_inj (Nat.mod_lt _ (Nat.succ_pos q)) (Nat.mod_lt _ (Nat.succ_pos q)) eq
      have ps := shared v u l c
      have pt := touches (B:=B) (Nat.zero_lt_of_lt (high_witness v u l))
      have i : p.i = r.i := by omega
      have a := c p.i
      rw [left v, i, left w] at a
      exact runs_equal i (by omega) (residue a.1 a.2 ar) b
    · have := tag_one (q:=q) v h
      have := tag_many (B:=B) (q:=q) z
      omega
  · by_cases z : r.i = r.k
    · have := tag_one (q:=q) w z
      have := tag_many (B:=B) (q:=q) h
      omega
    · simp only [tag,ite_eq_right h,ite_eq_right z] at eq
      obtain ⟨ta,br⟩ := pack_inj (Nat.mod_lt _ (Nat.succ_pos q)) (Nat.mod_lt _ (Nat.succ_pos q))
        (Nat.add_left_cancel eq)
      obtain ⟨pr,ar⟩ := pack_inj (Nat.mod_lt _ (Nat.succ_pos q)) (Nat.mod_lt _ (Nat.succ_pos q)) ta
      have i : p.i = r.i := by omega
      have k : p.k = r.k := by omega
      have a := c p.i
      rw [left v, i, left w] at a
      have b := c p.k
      rw [right v h, k, right w z] at b
      exact runs_equal i k (residue a.1 a.2 ar) (residue b.1 b.2 br)

def tri (B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tri B n + (B-n)

def stride (B q : Nat) : Nat := tri B q + q*q

def size (B R q : Nat) : Nat := (R-1)*stride B q + tri B q

def slot (B q : Nat) (p : Run) : Nat :=
  if p.i = p.k then tri B (p.a-1)+p.b
  else tri B q + ((p.a-1)*q+(p.b-1))

def rank (B q : Nat) (p : Run) : Nat := p.i*stride B q + slot B q p

theorem tri_mono {n m : Nat} (h : n ≤ m) : tri B n ≤ tri B m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri]; omega

theorem tri_exact {n : Nat} (h : n ≤ B) :
    2*tri B n + n*n = 2*(B*n)+n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    have := ih (by omega)
    simp only [tri,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

theorem slot_short (v : Valid B R p) (h : p.i = p.k) :
    slot B q p < tri B p.a := by
  have := v.one h
  have := v.positive
  have t := Nat.sub_add_cancel (show 1 ≤ p.a by omega)
  have e := show tri B p.a = tri B (p.a-1) + (B-(p.a-1)) from
    (congrArg (tri B) t).symm.trans (by rw [tri])
  simp only [slot,ite_eq_left h]; omega

theorem slot_lt (v : Valid B R p) (l : low q p) :
    slot B q p < stride B q := by
  unfold stride
  by_cases h : p.i = p.k
  · have := slot_short (q:=q) v h
    have := tri_mono (B:=B) l.1
    omega
  · have := v.many h
    have := v.positive
    unfold low at l
    simp only [slot,ite_eq_right h]
    apply Nat.add_lt_add_left
    exact pack_lt (by omega) (by omega)

theorem slot_class (v : Valid B R p) (l : low q p) :
    slot B q p < tri B q ↔ p.i = p.k := by
  constructor
  · intro a
    by_cases h : p.i = p.k
    · exact h
    · simp only [slot,ite_eq_right h] at a; omega
  · intro h
    exact Nat.lt_of_lt_of_le (slot_short v h) (tri_mono l.1)

theorem rank_lt (v : Valid B R p) (l : low q p) : rank B q p < size B R q := by
  have := v.within
  have := v.order
  unfold rank size
  by_cases h : p.i < R-1
  · have := pack_lt h (slot_lt v l)
    omega
  · have i : p.i = R-1 := by omega
    have j := (slot_class v l).mpr (by omega)
    rw [i]; omega

theorem rank_inj (v : Valid B R p) (w : Valid B R r) (l : low q p) (m : low q r)
    (eq : rank B q p = rank B q r) : p = r := by
  obtain ⟨i,e⟩ := pack_inj (slot_lt v l) (slot_lt w m) eq
  have k1 := slot_class v l
  have k2 := slot_class w m
  unfold low at l m
  have k : p.k = r.k := by omega
  have ab : p.a = r.a ∧ p.b = r.b := by
    by_cases h : p.i = p.k
    · have z : r.i = r.k := by omega
      have x := slot_short (q:=q) v h
      have y := slot_short (q:=q) w z
      simp only [slot,ite_eq_left h,ite_eq_left z] at e x y
      rcases Nat.lt_trichotomy p.a r.a with lt|same|gt
      · have := tri_mono (B:=B) (show p.a ≤ r.a-1 by omega); omega
      · rw [same] at e; omega
      · have := tri_mono (B:=B) (show r.a ≤ p.a-1 by omega); omega
    · have z : r.i ≠ r.k := by omega
      have := v.many h
      have := w.many z
      have := v.positive
      have := w.positive
      simp only [slot,ite_eq_right h,ite_eq_right z] at e
      have ty := Nat.add_left_cancel e
      have := pack_inj (show p.b-1 < q by omega) (show r.b-1 < q by omega) ty
      omega
  exact runs_equal i k ab.1 ab.2

theorem tri_surj {y : Nat} (u : q ≤ B) (t : y < tri B q) :
    ∃ a b : Nat, 0 < a ∧ a ≤ q ∧ a+b ≤ B ∧ tri B (a-1) + b = y := by
  induction q with
  | zero => simp [tri] at t
  | succ q ih =>
    by_cases h : y < tri B q
    · obtain ⟨a,b,ha,hq,hb,e⟩ := ih (by omega) h
      exact ⟨a,b,ha,by omega,hb,e⟩
    · rw [tri] at t
      exact ⟨q+1,y-tri B q,by omega,by omega,by omega,by simp; omega⟩

theorem rank_surj (rpos : 0 < R) (pos : 0 < q) (u : q < B)
    {x : Nat} (hx : x < size B R q) :
    ∃ p, Valid B R p ∧ low q p ∧ rank B q p = x := by
  have d : 0 < stride B q := by
    unfold stride
    have := Nat.mul_pos pos pos
    omega
  let i := x / stride B q
  let y := x % stride B q
  have eq : i * stride B q + y = x := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have yr : y < stride B q := Nat.mod_lt _ d
  have ir : i < R := by
    apply (Nat.div_lt_iff_lt_mul d).mpr
    have h : R * stride B q = (R-1)*stride B q + stride B q := by
      rw [← Nat.succ_mul, show (R-1).succ = R by omega]
    unfold size at hx
    unfold stride at *
    omega
  by_cases short : y < tri B q
  · obtain ⟨a,b,ha,hq,hb,e⟩ := tri_surj (by omega : q ≤ B) short
    refine ⟨⟨i,i,a,b⟩,?_,?_,?_⟩
    · constructor <;> simp <;> omega
    · simp [low,hq]
    · simp only [rank,slot,ite_true,e]; exact eq
  · have i2 : i+1 < R := by
      unfold size at hx
      by_cases hi : i = R-1
      · rw [hi] at eq; omega
      · omega
    let z := y - tri B q
    have zq : z < q*q := by unfold stride at yr; unfold z; omega
    have ha : z/q < q := (Nat.div_lt_iff_lt_mul pos).mpr zq
    have hb := Nat.mod_lt z pos
    have ze : z/q*q + z%q = z := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    refine ⟨⟨i,i+1,z/q+1,z%q+1⟩,?_,?_,?_⟩
    · constructor <;> simp <;> omega
    · simp [low]; omega
    · simp [rank,slot,ze]
      unfold z at *
      omega

theorem palette_fits (pos : 0 < q) (u : q < B) :
    palette B q ≤ size B 7 q := by
  have h := tri_exact (Nat.le_of_lt u)
  have b1 := Nat.mul_le_mul_left B (show 1 ≤ q by omega)
  have b2 := Nat.mul_le_mul_right q (show q+1 ≤ B by omega)
  have b3 := Nat.mul_le_mul_right q (show 1 ≤ q by omega)
  have b4 := Nat.mul_le_mul_right (q-1) (show q+1 ≤ B by omega)
  simp only [Nat.mul_one,Nat.one_mul,Nat.add_mul,Nat.mul_sub] at b1 b2 b3 b4
  change B*(q+1)+4*(q+1)*(q+1) ≤ 6*(tri B q + q*q)+tri B q
  rw [Nat.mul_assoc 4]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  omega

def base (B R q : Nat) : Nat := (R-7)*stride B q

def highCode (B R q : Nat) (p : Run) : Nat :=
  (if firstHigh q p < 7 then base B R q else 0) + tag B q p

def color (B R q : Nat) (p : Run) : Nat :=
  if low q p then rank B q p else highCode B R q p

theorem palettes_disjoint (r14 : 14 ≤ R) : size B 7 q ≤ base B R q := by
  have h := Nat.mul_le_mul_right (stride B q) (show 7 ≤ R-7 by omega)
  change 6*stride B q+tri B q ≤ (R-7)*stride B q
  unfold stride at *
  omega

theorem palettes_inside (r14 : 14 ≤ R) :
    base B R q + size B 7 q = size B R q := by
  have e := congrArg (fun j => j * stride B q) (show R-7+6 = R-1 by omega)
  simp only [Nat.add_mul] at e
  change (R-7)*stride B q + (6*stride B q+tri B q) = (R-1)*stride B q + tri B q
  omega

theorem high_tag_bound (v : Valid B R p) (pos : 0 < q) (u : q < B) :
    tag B q p < size B 7 q :=
  Nat.lt_of_lt_of_le (tag_lt v) (palette_fits pos u)

theorem color_bound (r14 : 14 ≤ R) (v : Valid B R p) (pos : 0 < q) (u : q < B) :
    color B R q p < size B R q := by
  unfold color
  split
  · exact rank_lt v (by assumption)
  · have := high_tag_bound v pos u
    have := palettes_inside (B:=B) (q:=q) r14
    unfold highCode
    split <;> omega

theorem mixed (r14 : 14 ≤ R) (v : Valid B R p) (w : Valid B R r)
    (pos : 0 < q) (u : q < B) (l : ¬low q p) (m : low q r)
    (c : Close B q p r) : highCode B R q p ≠ rank B q r := by
  have ⟨a,b⟩ := shared v u l c
  unfold highCode
  split
  · have d : r.i < R-7 := by omega
    have := pack_lt d (slot_lt w m)
    unfold rank base; omega
  · have tt := high_tag_bound v pos u
    have r7 : 7 ≤ r.k := by omega
    have ix : 6 ≤ r.i := by unfold low at m; omega
    have ic := Nat.mul_le_mul_right (stride B q) ix
    have hc := slot_class w m
    have edge : size B 7 q ≤ rank B q r := by
      change 6*stride B q + tri B q ≤ r.i*stride B q + slot B q r
      by_cases lx : r.i = 6
      · omega
      · have := Nat.mul_le_mul_right (stride B q) (show 7 ≤ r.i by omega)
        unfold stride at *; omega
    omega

theorem strong_coloring (r14 : 14 ≤ R) (v : Valid B R p) (w : Valid B R r)
    (pos : 0 < q) (u : q < B) (c : Close B q p r)
    (e : color B R q p = color B R q r) : p = r := by
  unfold color at e
  by_cases l : low q p
  · rw [ite_eq_left l] at e
    by_cases m : low q r
    · rw [ite_eq_left m] at e
      exact rank_inj v w l m e
    · rw [ite_eq_right m] at e
      exact False.elim ((mixed r14 w v pos u m l (close_symm c)) e.symm)
  · rw [ite_eq_right l] at e
    by_cases m : low q r
    · rw [ite_eq_left m] at e
      exact False.elim ((mixed r14 v w pos u l m c) e)
    · rw [ite_eq_right m] at e
      have := palettes_disjoint (B:=B) (q:=q) r14
      have := high_tag_bound v pos u
      have := high_tag_bound w pos u
      apply tag_inj v w u l m c
      unfold highCode at e
      split at e <;> split at e <;> omega

def Code (B R q K : Nat) (f : Run → Nat) : Prop :=
  (∀ p, Valid B R p → f p < K) ∧
  (∀ p r, Valid B R p → Valid B R r → Close B q p r → f p = f r → p = r)

theorem pigeon {N K : Nat} (f : Fin N → Nat) (b : ∀ i, f i < K)
    (inj : Function.Injective f) : N ≤ K := by
  have nd : ((List.finRange N).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange N).imp (fun ne => inj.ne ne)
  have sub : ((List.finRange N).map f) ⊆ List.range K := by
    intro t ht
    obtain ⟨i,_,e⟩ := List.mem_map.mp ht
    rw [← e]; exact List.mem_range.mpr (b i)
  simpa using nd.length_le_of_subset sub

theorem lower (rpos : 0 < R) (pos : 0 < q) (u : q < B)
    {K : Nat} {f : Run → Nat} (fok : Code B R q K f) : size B R q ≤ K := by
  let chooseRun (i : Fin (size B R q)) := Classical.choose (rank_surj rpos pos u i.isLt)
  have spec (i : Fin (size B R q)) :
      Valid B R (chooseRun i) ∧ low q (chooseRun i) ∧ rank B q (chooseRun i) = i.val :=
    Classical.choose_spec (rank_surj rpos pos u i.isLt)
  apply pigeon (fun i => f (chooseRun i))
  · exact fun i => fok.1 _ (spec i).1
  · intro i j e
    have h := fok.2 _ _ (spec i).1 (spec j).1 (clique (spec i).2.1 (spec j).2.1) e
    apply Fin.ext
    rw [← (spec i).2.2, ← (spec j).2.2,h]

theorem optimal (r14 : 14 ≤ R) (pos : 0 < q) (u : q < B) (K : Nat) :
    (∃ f, Code B R q K f) ↔ size B R q ≤ K := by
  constructor
  · rintro ⟨_,fok⟩
    exact lower (by omega) pos u fok
  · intro h
    refine ⟨color B R q, ?_, ?_⟩
    · exact fun _ v => Nat.lt_of_lt_of_le (color_bound r14 v pos u) h
    · exact fun _ _ v w c e => strong_coloring r14 v w pos u c e

theorem zero_edges (v : Valid B R p) (_w : Valid B R r) (c : Close B 0 p r) :
    r.i ≤ p.i ∧ p.k ≤ r.k := by
  have a := (c p.i).1
  rw [left v] at a
  have b := (c p.k).1
  have := v.positive
  have y := touches (B:=B) (p:=r) (j:=p.i) (by omega)
  by_cases h : p.i = p.k
  · omega
  · rw [right v h] at b
    have := v.many h
    have := touches (B:=B) (p:=r) (j:=p.k) (by omega)
    omega

theorem zero_profile (v : Valid B R p) (w : Valid B R r) :
    Close B 0 p r ↔ p.i = r.i ∧ p.k = r.k ∧ p.a = r.a ∧
      (p.i = p.k ∨ p.b = r.b) := by
  constructor
  · intro c
    have := zero_edges v w c
    have := zero_edges w v (close_symm c)
    have i : p.i = r.i := by omega
    have k : p.k = r.k := by omega
    have h := c p.i
    rw [left v,i,left w] at h
    by_cases e : p.i = p.k
    · omega
    · have h' := c p.k
      rw [right v e,k,right w (by omega)] at h'
      omega
  · rintro ⟨i,k,a,l⟩
    rcases l with h|h
    · intro j
      simp only [row, i, k, a]
      split
      · omega
      · split
        · omega
        · split <;> omega
    · have e := runs_equal i k a h
      rw [e]
      intro j
      omega

def endResidue (B : Nat) (p : Run) : Nat :=
  (if p.i = p.k then p.b + p.a else p.b) % B

theorem zero_optimal (bp : 0 < B) (rp : 0 < R) (K : Nat) :
    (∃ f, Code B R 0 K f) ↔ B ≤ K := by
  constructor
  · rintro ⟨f,h⟩
    let single (i : Fin B) : Run := ⟨0,0,1,i.val⟩
    have vf (i : Fin B) : Valid B R (single i) := by
      have := i.isLt
      constructor <;> simp [single] <;> omega
    apply pigeon (fun i => f (single i))
    · exact fun i => h.1 _ (vf i)
    · intro i j e
      have r := h.2 _ _ (vf i) (vf j) ((zero_profile (vf i) (vf j)).mpr
        (by simp [single])) e
      exact Fin.ext (congrArg Run.b r)
  · intro h
    refine ⟨endResidue B,fun _ _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ bp) h,?_⟩
    intro p r v w c e
    obtain ⟨i,k,a,l⟩ := (zero_profile v w).mp c
    apply runs_equal i k a
    rcases l with z|z
    · have zz : r.i = r.k := by omega
      simp only [endResidue,ite_eq_left z,ite_eq_left zz] at e
      have := v.one z
      have := w.one zz
      have := v.positive
      rw [← Nat.sub_one_add_one (show B ≠ 0 by omega)] at e
      have := residue (q:=B-1) (x:=p.b+p.a) (y:=r.b+r.a)
        (by omega) (by omega) e
      omega
    · exact z

def offset (B : Nat) (p : Run) := if p.i = p.k then p.b else B-p.a
def lastLen (p : Run) := if p.i = p.k then p.b+p.a else p.b
def start (B : Nat) (p : Run) := p.i*B + offset B p
def stop (B : Nat) (p : Run) := p.k*B + lastLen p

theorem offsets (v : Valid B R p) :
    offset B p < B ∧ 0 < lastLen p ∧ lastLen p ≤ B := by
  have := v.positive
  have := v.bound
  have := v.one
  have := v.many
  unfold offset lastLen
  split <;> omega

theorem endpoints_valid (v : Valid B R p) :
    start B p < stop B p ∧ stop B p ≤ R*B := by
  obtain ⟨a,b,d⟩ := offsets v
  have := v.order
  have k := pack_lt v.within (show lastLen p-1 < B by omega)
  unfold start stop
  by_cases h : p.i = p.k
  · have := v.positive
    simp only [offset,lastLen,ite_eq_left h] at *
    rw [h]; omega
  · have j := pack_lt (show p.i < p.k by omega) a
    omega

theorem endpoints_inj (v : Valid B R p) (w : Valid B R r)
    (a : start B p = start B r) (b : stop B p = stop B r) : p = r := by
  obtain ⟨x,y,z⟩ := offsets v
  obtain ⟨xx,yy,zz⟩ := offsets w
  obtain ⟨i,off⟩ := pack_inj x xx a
  unfold stop at b
  obtain ⟨k,last⟩ := pack_inj (show lastLen p-1 < B by omega)
    (show lastLen r-1 < B by omega) (x:=p.k) (x':=r.k) (by omega)
  have := v.bound
  have := w.bound
  unfold lastLen at last
  unfold offset at off
  apply runs_equal i k
  all_goals
    by_cases h : p.i = p.k
    · simp only [ite_eq_left h,ite_eq_left (show r.i = r.k by omega)] at off last
      simp only [lastLen,ite_eq_left h,ite_eq_left (show r.i = r.k by omega)] at y yy
      omega
    · simp only [ite_eq_right h,ite_eq_right (show r.i ≠ r.k by omega)] at off last
      have := v.many h
      have := w.many (by omega)
      omega

theorem endpoints_surj (bp : 0 < B) {s e : Nat} (a : s < e) (b : e ≤ R*B) :
    ∃ p, Valid B R p ∧ start B p = s ∧ stop B p = e := by
  let i := s / B
  let k := (e-1) / B
  let x := s % B
  let y := (e-1)%B+1
  have xv : x < B := Nat.mod_lt _ bp
  have yp : 0 < y := Nat.succ_pos _
  have yv : y ≤ B := Nat.mod_lt _ bp
  have sx : i*B+x = s := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have ey : k*B+y = e := by
    have t : k*B+(e-1)%B = e-1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    unfold y; omega
  have order : i ≤ k := Nat.div_le_div_right (by omega : s ≤ e-1)
  have within : k < R := (Nat.div_lt_iff_lt_mul bp).mpr (by omega)
  by_cases h : i = k
  · rw [h] at sx
    refine ⟨⟨k,k,y-x,x⟩,?_,?_,?_⟩
    · constructor <;> simp <;> omega
    · simp [start, offset, sx]
    · simp [stop,lastLen]; omega
  · refine ⟨⟨i,k,B-x,y⟩,?_,?_,?_⟩
    · constructor <;> simp [h] <;> omega
    · simp [start,offset,h]; omega
    · simp [stop,lastLen,h,ey]

theorem row_semantics (v : Valid B R p) (j : Nat) :
    row B p j = min (stop B p) ((j+1)*B) - max (start B p) (j*B) := by
  obtain ⟨x,y,z⟩ := offsets v
  have ord := v.order
  have order := (endpoints_valid v).1
  unfold row
  split
  · next h =>
      rcases h with h|h
      · have := Nat.mul_le_mul_right B (show j+1 ≤ p.i from h)
        unfold start; omega
      · have := Nat.mul_le_mul_right B h
        rw [Nat.succ_mul] at this
        unfold stop; omega
  · next h =>
      split
      · next i =>
          subst j
          by_cases e : p.i = p.k
          · have := v.one e
            unfold stop start
            simp only [offset,lastLen,ite_eq_left e]
            rw [e,Nat.add_mul, Nat.one_mul]; omega
          · have := Nat.mul_le_mul_right B (show p.i+1 ≤ p.k by omega)
            have := v.bound
            unfold stop start
            simp only [offset,ite_eq_right e]
            rw [Nat.add_mul,Nat.one_mul] at *
            omega
      · next i =>
          have so := pack_lt (show p.i < j by omega) x
          unfold start stop
          split
          · next k =>
              subst j
              rw [Nat.add_mul,Nat.one_mul]
              simp only [lastLen,ite_eq_right (Ne.symm i)] at *
              omega
          · next k =>
              have := Nat.mul_le_mul_right B (show j+1 ≤ p.k by omega)
              rw [Nat.add_mul,Nat.one_mul] at *
              omega

def consistent (B q : Nat) (p : Run) (z : Nat → Nat) : Prop :=
  ∀ j, 2*row B p j ≤ z j + q ∧ z j ≤ 2*row B p j + q

theorem common_observation :
    Close B q p r ↔ ∃ z, consistent B q p z ∧ consistent B q r z := by
  constructor
  · intro c
    refine ⟨fun j => row B p j + row B r j,?_,?_⟩
    all_goals
      intro j
      have := c j
      dsimp
      omega
  · rintro ⟨z,a,b⟩ j
    have := a j
    have := b j
    omega

theorem clique_observation (l : low q p) : consistent B q p (fun _ => q) := by
  intro j
  have := low_bound (B:=B) l j
  dsimp
  omega

def allCount : Nat → Nat
| 0 => 0
| n+1 => allCount n + (n+1)

theorem all_exact (n : Nat) : 2*allCount n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allCount,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
    omega

theorem all_mono {x y : Nat} (h : x ≤ y) : allCount x ≤ allCount y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [allCount]; omega

theorem all_surj {n y : Nat} (h : y < allCount n) :
    ∃ s e : Nat, s < e ∧ e ≤ n ∧ allCount (e-1)+s = y := by
  induction n with
  | zero => simp [allCount] at h
  | succ n ih =>
    by_cases z : y < allCount n
    · obtain ⟨s,e,he,hr,ey⟩ := ih z
      exact ⟨s,e,he,by omega,ey⟩
    · rw [allCount] at h
      exact ⟨y-allCount n,n+1,by omega,by omega, by simp; omega⟩

theorem all_short {s e : Nat} (h : s < e) : allCount (e-1)+s < allCount e := by
  cases e with
  | zero => omega
  | succ n => rw [allCount]; simp; omega

theorem all_clique (u : B ≤ q) (v : Valid B R p) (w : Valid B R r) :
    Close B q p r := by
  intro j
  rw [row_semantics v, row_semantics w, Nat.add_mul,Nat.one_mul]
  omega

def allLabel (B : Nat) (p : Run) := allCount (stop B p-1)+start B p

theorem all_optimal (bp : 0 < B) (u : B ≤ q) (K : Nat) :
    (∃ f, Code B R q K f) ↔ allCount (R*B) ≤ K := by
  constructor
  · rintro ⟨f,h⟩
    have sur (i : Fin (allCount (R*B))) : ∃ p, Valid B R p ∧ allLabel B p = i.val := by
      obtain ⟨s,e,he,hn,ei⟩ := all_surj i.isLt
      obtain ⟨p,v,h1,h2⟩ := endpoints_surj bp he hn
      exact ⟨p,v,by unfold allLabel; rw [h1,h2,ei]⟩
    let pick i := Classical.choose (sur i)
    have spec (i : Fin (allCount (R*B))) : Valid B R (pick i) ∧ allLabel B (pick i) = i.val :=
      Classical.choose_spec (sur i)
    apply pigeon (fun i => f (pick i))
    · exact fun i => h.1 _ (spec i).1
    · intro i j e
      have a := (spec i).1
      have b := (spec j).1
      have eq := h.2 _ _ a b (all_clique u a b) e
      apply Fin.ext
      rw [← (spec i).2, ← (spec j).2,eq]
  · intro h
    refine ⟨allLabel B,?_,?_⟩
    · intro p v
      obtain ⟨a,b⟩ := endpoints_valid v
      exact Nat.lt_of_lt_of_le (all_short a) (Nat.le_trans (all_mono b) h)
    · intro p r v w _ e
      have a := all_short (endpoints_valid v).1
      have b := all_short (endpoints_valid w).1
      unfold allLabel at e
      rcases Nat.lt_trichotomy (stop B p) (stop B r) with lt|same|gt
      · have := all_mono (show stop B p ≤ stop B r-1 by omega); omega
      · rw [same] at e
        exact endpoints_inj v w (by omega) same
      · have := all_mono (show stop B r ≤ stop B p-1 by omega); omega

def minimum (B R q : Nat) :=
  if q = 0 then B else if q < B then size B R q else allCount (R*B)

theorem sharp_alphabet (bp : 0 < B) (r14 : 14 ≤ R) (q K : Nat) :
    (∃ f, Code B R q K f) ↔ minimum B R q ≤ K := by
  unfold minimum
  split
  · next z => subst q; exact zero_optimal bp (by omega) K
  · split
    · exact optimal r14 (by omega) (by assumption) K
    · exact all_optimal bp (by omega) K

/- If a row is known to be present in every compatible run, it anchors both
edges. If two are known present, the other edge cannot mask a small change. -/
def Hit (p : Run) (j : Nat) := p.i ≤ j ∧ j ≤ p.k

theorem hit_diameter (v : Valid B R p) (w : Valid B R r)
    (u : q < B) (c : Close B q p r) {j : Nat} (hp : Hit p j) (hr : Hit r j) :
    start B r ≤ start B p + (B-1+q) ∧ stop B p ≤ stop B r + (B-1+q) := by
  have ⟨s,t,y⟩ := offsets v
  have ⟨d,e,z⟩ := offsets w
  unfold Hit at hp hr
  constructor
  · unfold start
    by_cases l : r.i ≤ p.i
    · have := Nat.mul_le_mul_right B l; omega
    · have adj : r.i = p.i+1 := by
        by_cases h : r.i = p.i+1
        · exact h
        · have bad := (c (p.i+1)).1
          rw [solid (by omega) (by omega),outside (by omega)] at bad
          omega
      have a := (c p.i).1
      rw [left v,outside (by omega)] at a
      have so : offset B p = B-p.a := by simp [offset,show p.i ≠ p.k by omega]
      rw [adj,Nat.add_mul,Nat.one_mul]; omega
  · unfold stop
    by_cases l : p.k ≤ r.k
    · have := Nat.mul_le_mul_right B l; omega
    · have adj : p.k = r.k+1 := by
        by_cases h : p.k = r.k+1
        · exact h
        · have bad := (c (r.k+1)).1
          rw [solid (by omega) (by omega),outside (by omega)] at bad
          omega
      have o : p.i ≠ p.k := by omega
      have a := (c p.k).1
      rw [right v o,outside (by omega)] at a
      have so : lastLen p = p.b := by simp [lastLen,o]
      rw [adj,Nat.add_mul,Nat.one_mul]; omega

theorem double_hit_diameter (v : Valid B R p) (w : Valid B R r)
    (u : q < B) (c : Close B q p r) {j k : Nat} (jk : j < k)
    (hp : Hit p j) (hr : Hit r j) (hp' : Hit p k) (hr' : Hit r k) :
    start B r ≤ start B p + 2*q ∧ stop B p ≤ stop B r + 2*q := by
  have ⟨s,t,y⟩ := offsets v
  have ⟨d,e,z⟩ := offsets w
  unfold Hit at hp hr hp' hr'
  have om : p.i ≠ p.k := by omega
  have on : r.i ≠ r.k := by omega
  have := v.bound
  have := w.bound
  simp only [start, stop, offset, lastLen, ite_eq_right om, ite_eq_right on] at *
  constructor
  · rcases Nat.lt_trichotomy r.i p.i with l|l|l
    · have := pack_lt l d
      omega
    · have a := c r.i
      rw [left w,l,left v] at a
      rw [l]; omega
    · have adj : r.i = p.i+1 := by
        by_cases h : r.i = p.i+1
        · exact h
        · have bad := (c (p.i+1)).1
          rw [solid (by omega) (by omega),outside (by omega)] at bad
          omega
      have a := (c p.i).1
      rw [left v,outside (by omega)] at a
      have b := (c r.i).1
      rw [solid (by omega) (by omega),left w] at b
      rw [adj,Nat.add_mul,Nat.one_mul]; omega
  · rcases Nat.lt_trichotomy p.k r.k with l|l|l
    · have := Nat.mul_le_mul_right B l
      rw [Nat.succ_mul] at this; omega
    · have a := c p.k
      rw [right v om,l,right w on] at a
      rw [l]; omega
    · have adj : p.k = r.k+1 := by
        by_cases h : p.k = r.k+1
        · exact h
        · have bad := (c (r.k+1)).1
          rw [solid (by omega) (by omega),outside (by omega)] at bad
          omega
      have a := (c p.k).1
      rw [right v om,outside (by omega)] at a
      have b := (c r.k).1
      rw [solid (by omega) (by omega),right w on] at b
      rw [adj,Nat.add_mul,Nat.one_mul]; omega

end Joint

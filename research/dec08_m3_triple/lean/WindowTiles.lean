import LongWedges

namespace M3WindowTiles

/-- Finite incidence sums use the actual lists of active integer labels. -/
def sm {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum
@[simp] private theorem s0 {α : Type} (f : α → Nat) : sm [] f = 0 := rfl
@[simp] private theorem sc {α : Type} (x : α) (xs : List α) (f : α → Nat) :
  sm (x::xs) f = f x + sm xs f := rfl

private theorem add {α : Type} (xs : List α) (f g : α → Nat) :
    sm xs (fun x => f x + g x) = sm xs f + sm xs g := by
  induction xs <;> simp [*, Nat.add_assoc, Nat.add_left_comm]

private theorem mul {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    sm xs (fun x => k*f x) = k*sm xs f := by
  induction xs <;> simp [*, Nat.mul_add]

private theorem cz {α : Type} (xs : List α) : sm xs (fun _ => 0) = 0 := by
  induction xs <;> simp [*]

private theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sm xs (fun x => sm ys (f x)) = sm ys (fun y => sm xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [cz]
  | cons x xs ih => simp [ih,add]

private theorem mono {α : Type} (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    sm xs f ≤ sm xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih => exact Nat.add_le_add (h a (by simp)) (ih (by intro x hx; exact h x (by simp [hx])))

private theorem congr {α : Type} (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    sm xs f = sm xs g := by
  apply Nat.le_antisymm <;> apply mono <;> intro x hx <;> rw [h x hx] <;> omega

def val (b : Bool) : Nat := if b then 1 else 0

private theorem indicator {α : Type} (xs : List α) (f : α → Bool) :
    sm xs (fun x => val (f x)) = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp only [sc,ih,List.filter_cons,h] <;> simp [val,Nat.add_comm]

abbrev Tile := Nat × Nat
abbrev Graph := Nat → Nat → Bool

def mass (rs cs : List Nat) (g : Graph) := sm rs (fun i => sm cs (fun j => val (g i j)))
def active (rs cs : List Nat) (g : Graph) : Nat := sm rs (fun i => val (cs.any (g i)))
def opposite (g : Graph) : Graph := fun j i => g i j
def size (rs cs : List Nat) (g : Graph) := active rs cs g + active cs rs (opposite g)

def center (w : Nat) (b : Tile) (i j : Nat) : Bool := (i/w == b.1) && (j/w == b.2)
def close (x y s : Nat) : Bool := decide (x ≤ y+s ∧ y ≤ x+s)
def around (w : Nat) (b : Tile) (i j : Nat) : Bool :=
    close (i/w) b.1 1 && close (j/w) b.2 1

def child (good : Graph) (w : Nat) (b : Tile) : Graph := fun i j => good i j && center w b i j
def wide (g : Graph) (w : Nat) (b : Tile) : Graph := fun i j => g i j && around w b i j

private theorem close_div {x y s : Nat} (h : close x y s = true) :
    close (x/(s+1)) (y/(s+1)) 1 = true := by
  have hc : x ≤ y+s ∧ y ≤ x+s := by simpa [close] using h
  have h₁ := Nat.div_le_div_right (c := s+1) (show x ≤ y+(s+1) by omega)
  have h₂ := Nat.div_le_div_right (c := s+1) (show y ≤ x+(s+1) by omega)
  rw [Nat.add_div_right _ (by omega)] at h₁ h₂
  simpa [close] using And.intro h₁ h₂

/-- Every active row of a central tile has at least h input neighbors in
its enlargement. The near-neighbor hypothesis is imposed on the selected
evidence edges, while the enlarged count uses all original edges. -/
theorem row_charge (rs cs : List Nat) (good g : Graph) (s h : Nat) (b : Tile)
    (nearby : ∀ i ∈ rs, ∀ j ∈ cs, good i j = true →
         h ≤ sm cs (fun y => val (g i y && close y j s))) :
    h * active rs cs (child good (s+1) b) ≤ mass rs cs (wide g (s+1) b) := by
  unfold active mass
  rw [←mul]
  apply mono
  intro i hi
  cases hh : cs.any (child good (s+1) b i) with
  | false => simp [val]
  | true =>
    obtain ⟨j,hj,hg⟩ := List.any_eq_true.mp hh
    have parts : good i j = true ∧ i/(s+1)=b.1 ∧ j/(s+1)=b.2 := by
      simpa [child,center,Bool.and_assoc] using hg
    simp [val]
    apply Nat.le_trans (nearby i hi j hj parts.1)
    apply mono
    intro y _
    cases hp : g i y && close y j s with
    | false => simp [val]
    | true =>
      obtain ⟨hed,hc⟩ := Bool.and_eq_true_iff.mp hp
      have hdiv := close_div hc
      rw [parts.2.2] at hdiv
      have hself : close b.1 b.1 1 = true := by simp [close]
      simp [wide,around,parts.2.1,hed,hdiv,hself,val]

/-- Charge both types of active vertices, using the same input matrix. -/
theorem tile_charge (rs cs : List Nat) (good g : Graph) (s h : Nat) (b : Tile)
    (rn : ∀ i ∈ rs, ∀ j ∈ cs, good i j = true →
        h ≤ sm cs (fun y => val (g i y && close y j s)))
    (cn : ∀ j ∈ cs, ∀ i ∈ rs, good i j = true →
        h ≤ sm rs (fun x => val (g x j && close x i s))) :
    h * size rs cs (child good (s+1) b) ≤ 2 * mass rs cs (wide g (s+1) b) := by
  have a := row_charge rs cs good g s h b rn
  have c := row_charge cs rs (opposite good) (opposite g) s h (b.2,b.1) cn
  have h₁ : child (opposite good) (s+1) (b.2,b.1) = opposite (child good (s+1) b) := by
    funext i j; simp [child,opposite,center,Bool.and_comm]
  have h₂ : mass cs rs (wide (opposite g) (s+1) (b.2,b.1)) = mass rs cs (wide g (s+1) b) := by
    unfold mass
    rw [swap]
    simp [wide,opposite,around,Bool.and_comm]
  rw [h₁,h₂] at c
  unfold size
  grind

private def box9 (i j : Nat) : List Tile :=
   [(i-1,j-1),(i-1,j),(i-1,j+1),(i,j-1),(i,j),(i,j+1),(i+1,j-1),(i+1,j),(i+1,j+1)]

/-- Every parent edge is seen by at most nine enlarged distinct tiles,
including when a coordinate of its own tile is zero. -/
theorem overlap (tiles : List Tile) (nd : tiles.Nodup) (w i j : Nat) :
    sm tiles (fun b => val (around w b i j)) ≤ 9 := by
  rw [indicator]
  have sub : tiles.filter (fun b => around w b i j) ⊆ box9 (i/w) (j/w) := by
    intro b hb
    obtain ⟨_,h⟩ := List.mem_filter.mp hb
    obtain ⟨x,y⟩ := b
    have h₁ : i/w ≤ x+1 ∧ x ≤ i/w+1 ∧ j/w ≤ y+1 ∧ y ≤ j/w+1 := by
      simp [around,close] at h; omega
    have tr (a b : Nat) (p : a ≤ b+1) (q : b ≤ a+1) : b=a-1 ∨ b=a ∨ b=a+1 := by omega
    rcases tr _ _ h₁.1 h₁.2.1 with ha | ha | ha <;>
      rcases tr _ _ h₁.2.2.1 h₁.2.2.2 with hb | hb | hb <;> simp [box9,ha,hb]
  have hflt : (tiles.filter (fun b => around w b i j)).Nodup := List.Pairwise.sublist List.filter_sublist nd
  exact hflt.length_le_of_subset sub

/-- Fubini summation of the overlap at actual occupied incidences. -/
theorem expanded_sum (rs cs : List Nat) (tiles : List Tile) (nd : tiles.Nodup)
    (w : Nat) (g : Graph) : sm tiles (fun b => mass rs cs (wide g w b)) ≤
     9 * mass rs cs g := by
  unfold mass
  rw [swap, ←mul]
  apply mono
  intro i _
  rw [swap, ←mul]
  apply mono
  intro j _
  cases hh : g i j with
  | false => simp [wide,hh,val,cz]
  | true => simpa [wide,hh,val] using overlap tiles nd w i j

private theorem key {α : Type} [DecidableEq α] (xs : List α) (a : α) (h : a ∈ xs) :
    1 ≤ sm xs (fun x => val (decide (a=x))) := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rcases List.mem_cons.mp h with hb | ht
    · simp [hb,val]
    · have hx := ih ht; simp; omega

private theorem center_sum (rs cs : List Nat) (tiles : List Tile) (w : Nat) (g : Graph)
    (covers : ∀ i ∈ rs, ∀ j ∈ cs, g i j = true → (i/w,j/w) ∈ tiles) :
    mass rs cs g ≤ sm tiles (fun b => mass rs cs (child g w b)) := by
  unfold mass
  rw [swap tiles rs]
  apply mono
  intro i hi
  rw [swap tiles cs]
  apply mono
  intro j hj
  cases hh : g i j with
  | false => simp [val]
  | true =>
    have hx := key tiles (i/w,j/w) (covers i hi j hj hh)
    have eq : sm tiles (fun x => val (decide ((i/w,j/w)=x))) =
              sm tiles (fun b => val (child g w b i j)) := by
      apply congr; intro b _; obtain ⟨a,c⟩ := b
      by_cases h₁ : i/w=a <;> by_cases h₂ : j/w=c <;> simp [child,center,hh,val,h₁,h₂]
    rw [eq] at hx
    exact hx

private theorem select_weighted {α : Type} (xs : List α) (v e : α → Nat) (H T : Nat)
    (pos : 0 < sm xs e)
    (h : H * sm xs v ≤ T * sm xs e) :
    ∃ x ∈ xs, 0 < e x ∧ H*v x ≤ T*e x := by
  apply Classical.byContradiction
  intro no
  have bad (x) (hx : x ∈ xs) (he : 0 < e x) : T*e x < H*v x := by
    by_cases hr : H*v x ≤ T*e x
    · exact False.elim (no ⟨x,hx,he,hr⟩)
    · omega
  have weak (x) (hx : x ∈ xs) : T*e x ≤ H*v x := by
    by_cases hp : 0 < e x
    · exact Nat.le_of_lt (bad x hx hp)
    · have hz : e x = 0 := by omega
      simp [hz]
  have go (ys : List α) (sub : ys ⊆ xs) (positive : 0 < sm ys e) :
      T*sm ys e < H*sm ys v := by
    induction ys with
    | nil => simp at positive
    | cons y ys ih =>
      have hs : ys ⊆ xs := by intro z hz; exact sub (by simp [hz])
      have ht := mono ys (fun z hz => weak z (hs hz))
      rw [mul,mul] at ht
      have hy := weak y (sub (by simp))
      simp only [sc,Nat.mul_add] at positive ⊢
      by_cases hp : 0 < e y
      · have hstrict := bad y (sub (by simp)) hp
        omega
      · have hstrict := ih hs (by omega)
        omega
  have hh := go xs (by simp) pos
  omega

private def keys : List Tile → List Tile
  | [] => []
  | b::bs => if b ∈ keys bs then keys bs else b::keys bs

private theorem keys_ok (xs : List Tile) :
    (keys xs).Nodup ∧ ∀ x, x ∈ xs → x ∈ keys xs := by
  induction xs with
  | nil => simp [keys]
  | cons b xs ih =>
    by_cases hb : b ∈ keys xs
    · simp only [keys,hb,↓reduceIte,List.mem_cons]; grind
    · simp only [keys,hb,↓reduceIte,List.nodup_cons,List.mem_cons]; grind

private theorem select_child (rs cs : List Nat) (good g : Graph) (s h : Nat)
    (pos : 0 < mass rs cs good) (half : mass rs cs g ≤ 2*mass rs cs good)
    (rn : ∀ i ∈ rs, ∀ j ∈ cs, good i j = true →
        h ≤ sm cs (fun y => val (g i y && close y j s)))
    (cn : ∀ j ∈ cs, ∀ i ∈ rs, good i j = true →
        h ≤ sm rs (fun x => val (g x j && close x i s))) :
    ∃ b : Tile, 0 < mass rs cs (child good (s+1) b) ∧
      h * size rs cs (child good (s+1) b) ≤ 36 * mass rs cs (child good (s+1) b) := by
  let all := rs.flatMap fun i => cs.map fun j => (i/(s+1),j/(s+1))
  let ts := keys all
  have cert := keys_ok all
  have cc : ∀ i ∈ rs, ∀ j ∈ cs, good i j = true → (i/(s+1),j/(s+1)) ∈ ts := by
    intro i hi j hj _
    apply cert.2
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
  have coverage := center_sum rs cs ts (s+1) good cc
  have ex := expanded_sum rs cs ts cert.1 (s+1) g
  have charge := mono ts (fun b _ => tile_charge rs cs good g s h b rn cn)
  rw [mul,mul] at charge
  have total : h * sm ts (fun b => size rs cs (child good (s+1) b)) ≤
      36 * sm ts (fun b => mass rs cs (child good (s+1) b)) := by omega
  obtain ⟨b,_,hb,hd⟩ := select_weighted ts _ _ h 36 (by omega) total
  exact ⟨b,hb,hd⟩

private theorem near_eq (xs : List Nat) (f : Nat → Bool) (j s : Nat) :
    M3Dec08Wedges.nearDeg xs f j s = sm xs (fun x => val (f x && close x j s)) := by
  change sm xs _ = sm xs _
  apply congr
  intro x _
  have eq : (M3Dec08Wedges.gap j x ≤ s) ↔ (x ≤ j+s ∧ j ≤ x+s) := by
    unfold M3Dec08Wedges.gap
    omega
  simp [close,eq,M3Dec08Wedges.bit,val]

def loss (rs cs : List Nat) (m s k : Nat) :=
    (rs.length+cs.length)*(2*k*k) + (cs.length^2+rs.length^2)*(2*(m/(s+1))+1)

/-- Extract an actual central child from the input Boolean graph, its
curvature product bound, its physical window bound and a numerical
choice of thresholds. All three neighboring-block and incidence
accounting steps are internal to the theorem. -/
theorem from_graph (rs cs : List Nat) (g : Graph) (m s k cap : Nat)
    (hr : rs.Nodup) (hc : cs.Nodup) (curv : M3Dec08Wedges.rect rs cs g m)
    (positive : 0 < mass rs cs g) (hk : 0 < k)
    (budget : 2 * loss rs cs m s k ≤ k * mass rs cs g)
    (window : ∀ b : Tile, mass rs cs (child g (s+1) b) ≤ cap) :
    let good := M3Dec08Wedges.good rs cs g s k
    ∃ b : Tile, 0 < mass rs cs (child good (s+1) b) ∧
      k*size rs cs (child good (s+1) b) ≤ 36*mass rs cs (child good (s+1) b) ∧
      mass rs cs (child good (s+1) b) ≤ cap := by
  let gd := M3Dec08Wedges.good rs cs g s k
  have keep := M3Dec08Wedges.curvature_selection rs cs g m s k hr hc curv
  change k*mass rs cs g ≤ k*mass rs cs gd + _ + _ at keep
  unfold loss at budget
  have half : mass rs cs g ≤ 2*mass rs cs gd := by
    apply Nat.le_of_mul_le_mul_left (c := k) _ hk
    rw [←Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
    omega
  have rn : ∀ i ∈ rs, ∀ j ∈ cs, gd i j = true →
        k ≤ sm cs (fun y => val (g i y && close y j s)) := by
    intro i _ j _ h
    have h' : g i j = true ∧ k ≤ M3Dec08Wedges.nearDeg cs (g i) j s ∧ k ≤ M3Dec08Wedges.nearDeg rs (fun x => g x j) i s :=  by
      simpa [gd,M3Dec08Wedges.good,Bool.and_assoc] using h
    simpa [near_eq] using h'.2.1
  have cn : ∀ j ∈ cs, ∀ i ∈ rs, gd i j = true →
        k ≤ sm rs (fun x => val (g x j && close x i s)) := by
    intro j _ i _ h
    have h' : g i j = true ∧ k ≤ M3Dec08Wedges.nearDeg cs (g i) j s ∧ k ≤ M3Dec08Wedges.nearDeg rs (fun x => g x j) i s := by
      simpa [gd,M3Dec08Wedges.good,Bool.and_assoc] using h
    simpa [near_eq] using h'.2.2
  obtain ⟨b,hpos,hd⟩ := select_child rs cs gd g s k (by omega) half rn cn
  refine ⟨b,hpos,hd,Nat.le_trans ?_ (window b)⟩
  unfold mass
  apply mono; intro i _
  apply mono; intro j _
  cases hg : g i j <;> simp [M3Dec08Wedges.good,child,hg,val] <;> split <;> simp_all

/-- Keep exactly the labels incident to an actual child edge. -/
def trimRows (rs cs : List Nat) (g : Graph) : List Nat := rs.filter (fun i => cs.any (g i))
def trimCols (rs cs : List Nat) (g : Graph) : List Nat := trimRows cs rs (opposite g)

theorem trim_size (rs cs : List Nat) (g : Graph) :
    (trimRows rs cs g).length + (trimCols rs cs g).length = size rs cs g := by
  simp only [size,active,indicator,trimCols,trimRows]

private theorem filter_eq {α : Type} (xs : List α) (f : α → Nat) (p : α → Bool)
    (empty : ∀ x ∈ xs, p x = false → f x = 0) :
    sm (xs.filter p) f = sm xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ht := ih (fun x hx => empty x (by simp [hx]))
    cases hh : p a with
    | true => simp [hh,ht]
    | false => simp [hh,ht,empty a (by simp) hh]

private theorem filter_le {α : Type} (xs : List α) (f : α → Nat) (p : α → Bool) :
    sm (xs.filter p) f ≤ sm xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases hh : p a <;> simp [hh] <;> omega

theorem trim_mass (rs cs : List Nat) (g : Graph) :
    mass (trimRows rs cs g) (trimCols rs cs g) g = mass rs cs g := by
  unfold mass
  have roweff (i) (hi : i ∈ rs) :
      sm (trimCols rs cs g) (fun j => val (g i j)) = sm cs (fun j => val (g i j)) := by
    apply filter_eq
    intro j _ h
    cases hg : g i j with
    | false => rfl
    | true =>
      have ht : rs.any (opposite g j) = true := List.any_eq_true.mpr ⟨i,hi,hg⟩
      simp_all
  rw [congr (trimRows rs cs g) (fun i hi => roweff i (List.mem_filter.mp hi).1)]
  apply filter_eq
  intro i _ h
  have eq : sm cs (fun j => val (g i j)) = sm cs (fun _ => 0) := by
    apply congr; intro j hj
    cases hg : g i j with
    | false => rfl
    | true => have := List.any_eq_true.mpr ⟨j,hj,hg⟩; simp_all
  rw [eq,cz]

theorem trim_nodup (rs cs : List Nat) (g : Graph) (hr : rs.Nodup) (hc : cs.Nodup) :
    (trimRows rs cs g).Nodup ∧ (trimCols rs cs g).Nodup :=
  ⟨List.Pairwise.sublist List.filter_sublist hr,List.Pairwise.sublist List.filter_sublist hc⟩

/-- Density extraction deletes labels and edges. Every integer rectangle
inequality remains valid on that trimmed matrix. -/
theorem trim_rect (rs cs : List Nat) (g p : Graph) (m : Nat)
    (sub : ∀ i j, p i j = true → g i j = true)
    (parent : M3Dec08Wedges.rect rs cs g m) :
    M3Dec08Wedges.rect (trimRows rs cs p) (trimCols rs cs p) p m := by
  intro i hi h hh j hj l hl a b c d
  exact parent i (List.mem_filter.mp hi).1 h (List.mem_filter.mp hh).1 j
    (List.mem_filter.mp hj).1 l (List.mem_filter.mp hl).1
    (sub _ _ a) (sub _ _ b) (sub _ _ c) (sub _ _ d)

/-- Any further physical square of the trimmed child has at most its
original parent edge count in the same square, at every future width. -/
theorem trim_window (rs cs : List Nat) (g p : Graph)
    (sub : ∀ i j, p i j = true → g i j = true) (w : Nat) (b : Tile) :
    mass (trimRows rs cs p) (trimCols rs cs p) (child p w b) ≤
    mass rs cs (child g w b) := by
  unfold mass
  apply Nat.le_trans (filter_le rs _ _)
  apply mono; intro i _
  apply Nat.le_trans (filter_le cs _ _)
  apply mono; intro j _
  cases hp : p i j with
  | false => simp [child,hp,val]
  | true => simp [child,hp,sub i j hp,val]

theorem selected_subgraph (rs cs : List Nat) (g : Graph) (s k : Nat) (b : Tile)
    (i j : Nat) (h : child (M3Dec08Wedges.good rs cs g s k) (s+1) b i j = true) :
    g i j = true := by
  simp [child,M3Dec08Wedges.good] at h
  grind

private theorem one_key (xs : List Nat) (nd : xs.Nodup) (x : Nat) :
    sm xs (fun i => val (i == x)) ≤ 1 := by
  rw [indicator]
  have sub : xs.filter (fun i => i == x) ⊆ [x] := by
    intro i hi
    have h := (List.mem_filter.mp hi).2
    simp_all
  have hd := List.Pairwise.sublist (List.filter_sublist (p := fun i => i == x)) nd
  exact List.Nodup.length_le_of_subset hd sub

theorem singleton_window (rs cs : List Nat) (g : Graph) (b : Tile)
    (hr : rs.Nodup) (hc : cs.Nodup) : mass rs cs (child g 1 b) ≤ 1 := by
  unfold mass
  apply Nat.le_trans _ (one_key rs hr b.1)
  apply mono; intro i _
  by_cases eq : i = b.1
  · apply Nat.le_trans _ (show 1 ≤ val (i==b.1) by simp [eq,val])
    apply Nat.le_trans _ (one_key cs hc b.2)
    apply mono; intro j _
    by_cases hj : j=b.2 <;> simp [child,center,eq,hj,val] <;> split <;> simp
  · simp [child,center,eq,val,cz]

theorem cart_cap (rs cs : List Nat) (g : Graph) : mass rs cs g ≤ rs.length*cs.length := by
  have ub {α : Type} (xs : List α) (f : α→Nat) (c : Nat) (cap : ∀ x, f x ≤ c) :
      sm xs f ≤ xs.length*c := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h := cap x
      simp only [sc,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  apply ub
  intro i
  simpa using ub cs (fun j => val (g i j)) 1 (by intro j; cases h : g i j <;> decide)

theorem mass_sub (rs cs : List Nat) (g p : Graph) (sub : ∀ i j, p i j = true → g i j = true) :
      mass rs cs p ≤ mass rs cs g := by
  unfold mass
  apply mono; intro i _
  apply mono; intro j _
  cases h : p i j <;> simp [val,h,sub i j]

#print axioms row_charge
#print axioms tile_charge
#print axioms overlap
#print axioms expanded_sum
#print axioms from_graph
#print axioms trim_size
#print axioms trim_mass
#print axioms trim_nodup
#print axioms trim_rect
#print axioms trim_window
#print axioms selected_subgraph
#print axioms singleton_window
#print axioms cart_cap
#print axioms mass_sub

end M3WindowTiles

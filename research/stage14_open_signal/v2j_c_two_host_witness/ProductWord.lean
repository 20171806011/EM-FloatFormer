import Init

/-! Two separate deterministic Mealy machines, same input word, pointwise
absolute tolerance on natural outputs and exact next-state projection. -/
namespace ProductWord

structure Host (S A V : Type) where
  step : S → A → S
  emit : S → A → Nat
  view : S → V

def gap (a b : Nat) : Nat := (a-b)+(b-a)

section General
variable {S T A V : Type} (L : Host S A V) (R : Host T A V) (ε : Nat)

def reject (x : S) (y : T) (i : A) : Prop :=
  ε < gap (L.emit x i) (R.emit y i) ∨
  L.view (L.step x i) ≠ R.view (R.step y i)

def fails : S → T → List A → Prop
  | _,_,[] => False
  | x,y,i::w => reject L R ε x y i ∨ fails (L.step x i) (R.step y i) w

theorem swap_runs (x : S) (y : T) (w : List A) :
    fails L R ε x y w ↔ fails R L ε y x w := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
    simp only [fails, reject, gap]
    rw [Nat.add_comm,ne_comm,ih]

theorem least (x : S) (y : T) (w : List A) (bad : fails L R ε x y w) :
    ∃ u, fails L R ε x y u ∧ ∀ v, fails L R ε x y v → u.length ≤ v.length := by
  suffices aux : ∀ n : Nat, ∀ q : List A, q.length=n → fails L R ε x y q →
      ∃ u, fails L R ε x y u ∧ ∀ v, fails L R ε x y v → u.length ≤ v.length from
    aux w.length w rfl bad
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q len hq
    by_cases h : ∃ v : List A, fails L R ε x y v ∧ v.length < q.length
    · obtain ⟨v,hv,shorter⟩ := h
      exact ih v.length (by omega) v rfl hv
    · exact ⟨q,hq,fun v hv => Nat.le_of_not_lt (fun hlt => h ⟨v,hv,hlt⟩)⟩

/-- Delete the current ordered pair from the available pool before moving.
A shorter failing suffix cannot start from that same pair. -/
theorem consume [DecidableEq S] [DecidableEq T] (w : List A) (x : S) (y : T)
    (pool : List (S × T)) (vis : L.view x=R.view y) (bad : fails L R ε x y w)
    (minim : ∀ v, fails L R ε x y v → w.length ≤ v.length)
    (covers : ∀ s t (v : List A), L.view s=R.view t → fails L R ε s t v →
      v.length ≤ w.length → (s,t) ∈ pool) : w.length ≤ pool.length := by
  induction w generalizing x y pool with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    have hp := covers x y (i::w) vis bad (Nat.le_refl _)
    have pos := List.length_pos_of_mem hp
    by_cases edge : reject L R ε x y i
    · have sm := minim [i] (by rw [fails]; exact Or.inl edge)
      simp only [List.length_cons,List.length_nil] at sm ⊢
      omega
    · have nextView : L.view (L.step x i) = R.view (R.step y i) :=
        Classical.byContradiction (fun h => edge (Or.inr h))
      rw [fails] at bad
      have tail := bad.resolve_left edge
      have leastTail : ∀ v, fails L R ε (L.step x i) (R.step y i) v →
          w.length ≤ v.length := by
        intro v hv
        have h := minim (i::v) (by rw [fails]; exact Or.inr hv)
        simpa only [List.length_cons,Nat.succ_le_succ_iff] using h
      have bound := ih _ _ (pool.erase (x,y)) nextView tail leastTail (by
        intro s t v obs hv len
        have other : (s,t) ≠ (x,y) := by
          intro eq
          cases eq
          have shorter := minim v hv
          simp only [List.length_cons] at shorter
          omega
        exact (List.mem_erase_of_ne other).mpr
          (covers s t v obs hv (by simp only [List.length_cons]; omega)))
      rw [List.length_erase_of_mem hp] at bound
      simp only [List.length_cons]
      omega

theorem pair_bound [DecidableEq S] [DecidableEq T] (pool : List (S × T))
    (covers : ∀ x y, L.view x = R.view y → (x,y) ∈ pool)
    (x : S) (y : T) (vis : L.view x=R.view y)
    (w : List A) (bad : fails L R ε x y w) :
    ∃ u, fails L R ε x y u ∧ u.length ≤ pool.length := by
  obtain ⟨u,hu,hmin⟩ := least L R ε x y w bad
  exact ⟨u,hu,consume L R ε u x y pool vis hu hmin
    (fun s t _ obs _ _ => covers s t obs)⟩

def cross (xs : List S) (ys : List T) : List (S × T) :=
  xs.flatMap (fun s => ys.map (fun t => (s,t)))

theorem cross_length (xs : List S) (ys : List T) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    unfold cross at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,
      List.length_cons,Nat.succ_mul]
    omega

theorem product_upper {p q : Nat} (P : Host (Fin p) A V) (Q : Host (Fin q) A V)
    (x : Fin p) (y : Fin q) (vis : P.view x=Q.view y)
    (w : List A) (bad : fails P Q ε x y w) :
    ∃ u, fails P Q ε x y u ∧ u.length ≤ p*q := by
  obtain ⟨u,hu,sm⟩ := pair_bound P Q ε (cross (List.finRange p) (List.finRange q))
    (fun s t _ => List.mem_flatMap.mpr
      ⟨s,List.mem_finRange s,List.mem_map.mpr ⟨t,List.mem_finRange t,rfl⟩⟩)
    x y vis w bad
  rw [cross_length,List.length_finRange,List.length_finRange] at sm
  exact ⟨u,hu,sm⟩

end General

inductive Letter where
  | a | b
open Letter

def fx (p q x : Nat) : Letter → Nat
  | a => if x+1<q then x+1 else 0
  | b => if x+1<q then x else if x+1<p then x+1 else 0

def fy (q y : Nat) : Letter → Nat
  | a => if y+1<q then y+1 else 0
  | b => y

/-- For x,y in range: (min(x,q-1) - y) mod q, using only natural operations. -/
def block (q x y : Nat) : Nat :=
  let u := if x+1<q then x else q-1
  if y≤u then u-y else q+u-y

def level (p q x y : Nat) : Nat := p * block q x y + x

section Construction
variable {p q : Nat}

theorem fx_valid (le : q≤p) {x : Nat} (hx : x<p) (i : Letter) : fx p q x i < p := by
  cases i <;> simp only [fx] <;> repeat' first | split | omega

theorem fy_valid {y : Nat} (hy : y<q) (i : Letter) : fy q y i < q := by
  cases i <;> simp only [fy] <;> repeat' first | split | omega

def left (le : q≤p) : Host (Fin p) Letter Unit where
  step x i := ⟨fx p q x.val i, fx_valid le x.isLt i⟩
  emit x _ := if x.val+1=p then 0 else 1
  view _ := ()

def right (q : Nat) : Host (Fin q) Letter Unit where
  step y i := ⟨fy q y.val i, fy_valid y.isLt i⟩
  emit y _ := if y.val=0 then 2 else 1
  view _ := ()

theorem reject_iff (le : q≤p) (x : Fin p) (y : Fin q) (i : Letter) :
    reject (left le) (right q) 1 x y i ↔ x.val+1=p ∧ y.val=0 := by
  simp only [reject,left,right,gap,ne_eq,not_true_eq_false,or_false]
  repeat' first | split | omega

theorem block_lt {x y : Nat} (hy : y<q) : block q x y < q := by
  unfold block
  dsimp only
  repeat' first | split | omega

theorem level_lt {x y : Nat} (hx : x<p) (hy : y<q) : level p q x y < p*q := by
  have h := Nat.mul_le_mul_left p (show block q x y + 1 ≤ q from block_lt hy)
  rw [Nat.mul_add,Nat.mul_one] at h
  unfold level
  omega

theorem start_level (hq : 2≤q) : level p q 0 0 = 0 := by
  have h : block q 0 0=0 := by simp [block,show 0+1<q by omega]
  simp [level,h]

theorem last_level (hq : 2≤q) (le : q≤p) {x y : Nat}
    (last : x+1=p) (zero : y=0) : level p q x y + 1 = p*q := by
  have h : block q x y = q-1 := by
    unfold block
    dsimp only
    repeat' first | split | omega
  have hk := Nat.mul_add p (q-1) 1
  rw [Nat.sub_add_cancel (show 1≤q by omega),Nat.mul_one] at hk
  rw [level,h]
  omega

theorem low_steps {x y : Nat} (hy : y<q) (low : x+1<q) :
    level p q (fx p q x a) (fy q y a) = level p q x y+1 ∧
    level p q (fx p q x b) (fy q y b) = level p q x y := by
  have h : block q (x+1) (fy q y a) = block q x y := by
    simp only [fy,block]
    repeat' first | split | omega
  simp only [level,fx,low,ite_true,fy] at *
  rw [h]
  simp [Nat.add_assoc]

theorem high_a {x y : Nat} (hy : y<q) (high : ¬x+1<q) :
    level p q (fx p q x a) (fy q y a) = p * block q x y := by
  have h : block q 0 (fy q y a) = block q x y := by
    simp only [block,fy]
    repeat' first | split | omega
  rw [level,show fx p q x a = 0 by simp [fx,high],h,Nat.add_zero]

theorem high_b {x y : Nat} (hx : x<p) (hy : y<q) (high : ¬x+1<q)
    (safe : ¬(x+1=p ∧ y=0)) :
    level p q (fx p q x b) (fy q y b) = level p q x y + 1 := by
  by_cases mid : x+1<p
  · have h : block q (x+1) y = block q x y := by
      simp only [block]
      repeat' first | split | omega
    rw [level,level,show fx p q x b = x+1 by simp [fx,high,mid],show fy q y b = y by rfl,h]
    omega
  · have h : block q 0 y = block q x y+1 := by
      simp only [block]
      repeat' first | split | omega
    rw [level,level,show fx p q x b=0 by simp [fx,high,mid],show fy q y b = y by rfl,
          h,Nat.mul_add,Nat.mul_one]
    omega

theorem increment (le : q≤p) (x : Fin p) (y : Fin q)
    (safe : ¬(x.val+1=p ∧ y.val=0)) :
    (∀ i, level p q ((left le).step x i).val ((right q).step y i).val ≤
          level p q x.val y.val+1) ∧
    (∃ i, level p q ((left le).step x i).val ((right q).step y i).val =
          level p q x.val y.val+1) := by
  simp only [left,right]
  by_cases low : x.val+1<q
  · have h := low_steps (p := p) y.isLt low
    refine ⟨?_,a,h.1⟩
    intro i
    cases i
    · exact Nat.le_of_eq h.1
    · rw [h.2]; omega
  · have h := high_b x.isLt y.isLt low safe
    refine ⟨?_,b,h⟩
    intro i
    cases i
    · rw [high_a y.isLt low,level]
      omega
    · exact Nat.le_of_eq h

/-- Every failing word pays for the final tested symbol, not just arrival. -/
theorem lower (hq : 2≤q) (le : q≤p) (x : Fin p) (y : Fin q)
    (w : List Letter) (bad : fails (left le) (right q) 1 x y w) :
    p*q ≤ level p q x.val y.val+w.length := by
  induction w generalizing x y with
  | nil => simp [fails] at bad
  | cons i w ih =>
    rw [List.length_cons]
    by_cases final : x.val+1=p ∧ y.val=0
    · have h := last_level hq le final.1 final.2
      omega
    · rw [fails, reject_iff] at bad
      have next := ih _ _ (bad.resolve_left final)
      have bound := (increment le x y final).1 i
      omega

theorem achieve (hq : 2≤q) (le : q≤p) (x : Fin p) (y : Fin q) :
    ∃ w, fails (left le) (right q) 1 x y w ∧ w.length=p*q-level p q x.val y.val := by
  suffices aux : ∀ k : Nat, ∀ s : Fin p, ∀ t : Fin q, p*q-level p q s.val t.val=k →
      ∃ w, fails (left le) (right q) 1 s t w ∧ w.length=k from aux _ x y rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s t eq
    by_cases final : s.val+1=p ∧ t.val=0
    · refine ⟨[a],?_,?_⟩
      · rw [fails,reject_iff]; exact Or.inl final
      · have h := last_level hq le final.1 final.2
        rw [List.length_cons,List.length_nil]
        omega
    · obtain ⟨i,plus⟩ := (increment le s t final).2
      have small := level_lt s.isLt t.isLt
      obtain ⟨w,hw,l⟩ := ih _
        (show p*q-level p q ((left le).step s i).val ((right q).step t i).val < k by omega)
        ((left le).step s i) ((right q).step t i) rfl
      refine ⟨i::w,?_,?_⟩
      · rw [fails]; exact Or.inr hw
      · rw [List.length_cons]; omega

def sharp (p q : Nat) : Prop :=
  ∃ P : Host (Fin p) Letter Unit, ∃ Q : Host (Fin q) Letter Unit,
    ∃ x y, P.view x=Q.view y ∧
      (∃ w, fails P Q 1 x y w ∧ w.length=p*q) ∧
      (∀ u, fails P Q 1 x y u → p*q ≤ u.length)

theorem sorted_sharp (hq : 2≤q) (le : q≤p) : sharp p q := by
  let x : Fin p := ⟨0,by omega⟩
  let y : Fin q := ⟨0,by omega⟩
  have start : level p q x.val y.val=0 := start_level hq
  obtain ⟨w,bad,len⟩ := achieve hq le x y
  refine ⟨left le,right q,x,y,rfl,⟨w,bad,?_⟩,?_⟩
  · rw [len,start,Nat.sub_zero]
  · intro u hu
    have h := lower hq le x y u hu
    rw [start,Nat.zero_add] at h
    exact h

theorem binary_sharp (hp : 2≤p) (hq : 2≤q) : sharp p q := by
  by_cases le : q≤p
  · exact sorted_sharp hq le
  · obtain ⟨Q,P,y,x,vis,⟨w,bad,len⟩,noShort⟩ := sorted_sharp hp (Nat.le_of_not_ge le)
    refine ⟨P,Q,x,y,vis.symm,⟨w,(swap_runs Q P 1 y x w).mp bad,?_⟩,?_⟩
    · exact len.trans (Nat.mul_comm q p)
    · intro u hu
      rw [Nat.mul_comm]
      exact noShort u ((swap_runs P Q 1 x y u).mp hu)

end Construction

/-! Strictly separated alternative: scale the emissions by 3, use tolerance 4. -/
section Scaling
variable {S T A V : Type}
def scale3 (M : Host S A V) : Host S A V :=
  {M with emit := fun x i => 3 * M.emit x i}

theorem no_boundary (L : Host S A V) (R : Host T A V) (x : S) (y : T) (i : A) :
    gap ((scale3 L).emit x i) ((scale3 R).emit y i) ≠ 4 ∧
    (reject (scale3 L) (scale3 R) 4 x y i ↔ reject L R 1 x y i) := by
  simp only [reject,scale3,gap]
  exact ⟨by omega, or_congr (by omega) Iff.rfl⟩

theorem scaled_words (L : Host S A V) (R : Host T A V) (x : S) (y : T) (w : List A) :
    fails (scale3 L) (scale3 R) 4 x y w ↔ fails L R 1 x y w := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
    rw [fails,fails,(no_boundary L R x y i).2,ih]
    rfl
end Scaling

#print axioms swap_runs
#print axioms least
#print axioms consume
#print axioms pair_bound
#print axioms cross_length
#print axioms product_upper
#print axioms fx_valid
#print axioms fy_valid
#print axioms reject_iff
#print axioms block_lt
#print axioms level_lt
#print axioms start_level
#print axioms last_level
#print axioms low_steps
#print axioms high_a
#print axioms high_b
#print axioms increment
#print axioms lower
#print axioms achieve
#print axioms sorted_sharp
#print axioms binary_sharp
#print axioms no_boundary
#print axioms scaled_words

end ProductWord

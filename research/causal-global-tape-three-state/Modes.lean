import Bridge

namespace FullCube
set_option maxRecDepth 4096
noncomputable section

variable {D : Type} [Fintype D] {ν : Law D} {n m : ℕ}

theorem anchor {H : List D → Prop} {G : List D → List D → Prop}
    (bulk : 5/8 ≤ mass ν m H)
    (win : 19/20 ≤ E ν m (fun y => mass ν n (fun x => G x y))) :
    ∃ y, y.length=m ∧ H y ∧ 9/10 < mass ν n (fun x => G x y) := by
  by_contra! none
  have b : E ν m (fun y => mass ν n (fun x => G x y)) ≤ 1-1/10 * mass ν m H := by
    unfold mass
    rw [←scale,←constant ν m 1,←minus,constant]
    apply mono
    intro y l
    dsimp only
    by_cases h : H y
    · rw [yes h]
      have e := none y l h
      unfold mass at e
      linarith
    · rw [no h]
      have e := (bounds ν n (fun x => G x y)).2
      unfold mass at e
      linarith
  linarith

variable {μ : Law Row} {s : M} {o : Decoder} {F : Target} {T i j : ℕ}
  {u v w : Tape} {d : Row}

def sameL (s : M) (i : ℕ) (u w : Tape) :=
  ∀ x, x.length=i → run s u x = run s w x
def sameR (o : Decoder) (j : ℕ) (v w : Tape) :=
  ∀ z y, y.length=j → o (run z v y) = o (run z w y)

/-- A single tape in the opposite direction pins the whole map, not
    merely the law of an answer to one word. -/
theorem fixL (win : high μ s o F (n+m)) (bulk : 5/8≤Y μ o m) :
    ∃ u, u.length=n ∧ 9/10 < mass μ n (sameL s n u) := by
  unfold high mass at win
  rw [combine,commute μ n m (fun x y => bit (allWords s o F (x++y)))] at win
  obtain ⟨v,lv,h,p⟩ := anchor (n:=n) (G:=fun x y => allWords s o F (x++y)) bulk win
  obtain ⟨u,lu,g⟩ := positive (lt_trans (by norm_num : (0:ℝ)<9/10) p)
  refine ⟨u,lu,lt_of_lt_of_le p (subset ?_)⟩
  intro w lw good x lx
  by_contra ne
  obtain ⟨y,ly,bad⟩ := h _ _ ne
  exact bad ((actual g x y (lx.trans lu.symm) ly).trans
    (actual good x y (lx.trans lw.symm) ly).symm)

theorem fixR (win : high μ s o F (n+m)) (bulk : 5/8≤X μ s n) :
    ∃ v, v.length=m ∧ 9/10 < mass μ m (sameR o m v) := by
  unfold high mass at win
  rw [combine] at win
  obtain ⟨u,lu,h,p⟩ := anchor (n:=m) (G:=fun y x => allWords s o F (x++y)) bulk win
  obtain ⟨v,lv,g⟩ := positive (lt_trans (by norm_num : (0:ℝ)<9/10) p)
  refine ⟨v,lv,lt_of_lt_of_le p (subset ?_)⟩
  intro w lw good z y ly
  obtain ⟨x,lx,rfl⟩ := h z
  exact (actual g x y lx (ly.trans lv.symm)).trans
    (actual good x y lx (ly.trans lw.symm)).symm

/-- One high-mass successor per key. Ties may be resolved independently,
    and the assembled deterministic table need not be in the support. -/
def frequent (μ : Law Row) (d : Row) :=
  ∀ z x, 1/4 < mass μ 1 (fun v => run z v [x] = d z x)

attribute [local irreducible] E mass

theorem chooseRows (μ : Law Row) : ∃ d, frequent μ d := by
  have p (z : M) (x : Bool) := pick μ 1 (fun ds => run z ds [x])
    (r:=1/4) (by simp [M]; norm_num)
  choose d hd using p
  exact ⟨d,hd⟩

theorem nextL (h : frequent μ d)
    (old : 9/10 < mass μ n (sameL s n (List.replicate n d)))
    (strong : 9/10 < mass μ (n+1) (sameL s (n+1) u)) :
    9/10 < mass μ (n+1) (sameL s (n+1) (List.replicate (n+1) d)) := by
  have eq (y : Word) (l : y.length=n+1) :
      run s (List.replicate (n+1) d) y = run s u y := by
    obtain ⟨x,b,lx,lb,rfl⟩ := factor y (List.replicate n d) [d] (by simp [l])
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp lb
    let z := run s (List.replicate n d) x
    by_contra bad
    have ub : mass μ (n+1) (sameL s (n+1) u) ≤
        1 - mass μ n (sameL s n (List.replicate n d)) *
          mass μ 1 (fun v => run z v [a] = d z a) := by
      apply avoid
      intro p q lp _ pre row same
      apply bad
      rw [same _ l,List.replicate_succ',split _ _ _ lx,
        split s p x (by simpa [lp] using lx),←pre x (by simpa using lx)]
      exact row.symm
    nlinarith [h z a]
  exact lt_of_lt_of_le strong (subset fun _ _ e x l => (eq x l).trans (e x l))

theorem nextR (h : frequent μ d)
    (old : 9/10 < mass μ n (sameR o n (List.replicate n d)))
    (strong : 9/10 < mass μ (n+1) (sameR o (n+1) v)) :
    9/10 < mass μ (n+1) (sameR o (n+1) (List.replicate (n+1) d)) := by
  have eq (z : M) (x : Word) (l : x.length=n+1) :
      o (run z (List.replicate (n+1) d) x) = o (run z v x) := by
    cases x with
    | nil => simp at l
    | cons a y =>
      have ly : y.length=n := by simpa using l
      by_contra bad
      have ub : mass μ (n+1) (sameR o (n+1) v) ≤
          1 - mass μ 1 (fun p => run z p [a] = d z a) *
            mass μ n (sameR o n (List.replicate n d)) := by
        rw [Nat.add_comm n 1]
        apply avoid
        intro p q lp _ row post same
        apply bad
        rw [same _ _ (l.trans (Nat.add_comm n 1)),List.replicate_succ,run,post _ _ ly]
        change _ = o (run z (p++q) ([a]++y))
        rw [split _ _ _ (by simp [lp]),row]
      nlinarith [h z a]
  exact lt_of_lt_of_le strong (subset fun _ _ e z x l => (eq z x l).trans (e z x l))

theorem left_program (win : high μ s o F T) (p : 0<j) (q : j<T) (sat : wide F j (T-j))
    (h : frequent μ d) (ij : i≤j) :
    9/10 < mass μ i (sameL s i (List.replicate i d)) := by
  induction i with
  | zero =>
    have ok : sameL s 0 [] [] := fun _ _ => rfl
    simp [mass,E,yes ok]
    norm_num
  | succ i ih =>
    obtain ⟨_,_,b⟩ := fixL (μ:=μ) (s:=s) (o:=o) (F:=F)
      (by rwa [Nat.add_sub_of_le (by omega : i+1≤T)]) (before win p q sat ij).2
    exact nextL h (ih (by omega)) b

theorem right_program (win : high μ s o F T) (p : 0<j) (q : j<T) (sat : wide F j (T-j))
    (h : frequent μ d) (ij : i≤T-j) :
    9/10 < mass μ i (sameR o i (List.replicate i d)) := by
  induction i with
  | zero =>
    have ok : sameR o 0 [] [] := fun _ _ _ => rfl
    simp [mass,E,yes ok]
    norm_num
  | succ i ih =>
    have bulk := (after (i:=T-(i+1)) win p q sat (by omega) (by omega)).2
    obtain ⟨_,_,b⟩ := fixR (m:=i+1) (μ:=μ) (s:=s) (o:=o) (F:=F)
      (by rwa [Nat.sub_add_cancel (by omega : i+1≤T)]) bulk
    exact nextR h (ih (by omega)) b

theorem erase_clock (win : high μ s o F T) (p : 0<j) (q : j<T) (sat : wide F j (T-j))
    (h : frequent μ d) : allWords s o F (List.replicate T d) := by
  have left := left_program win p q sat h (i:=j) le_rfl
  have right := right_program win p q sat h (i:=T-j) le_rfl
  by_contra bad
  have e : mass μ (j+(T-j)) (allWords s o F) ≤
      1 - mass μ j (sameL s j (List.replicate j d)) *
        mass μ (T-j) (sameR o (T-j) (List.replicate (T-j) d)) := by
    apply avoid
    intro u v lu lv a b good
    apply bad
    rw [←Nat.add_sub_of_le q.le,List.replicate_add]
    intro x len
    obtain ⟨xs,ys,lx,ly,rfl⟩ := factor x _ _ len
    have ax : xs.length=j := by simpa using lx
    have ay : ys.length=T-j := by simpa using ly
    rw [split _ _ _ lx,a xs ax,b _ _ ay]
    exact actual good _ _ (ax.trans lu.symm) (ay.trans lv.symm)
  rw [Nat.add_sub_of_le q.le] at e
  unfold high at win
  nlinarith

theorem derandomize (win : high μ s o F T) (p : 0<j) (q : j<T) (sat : wide F j (T-j)) :
    ∃ d, frequent μ d ∧ allWords s o F (List.replicate T d) := by
  obtain ⟨d,h⟩ := chooseRows μ
  exact ⟨d,h,erase_clock win p q sat h⟩

#print axioms anchor
#print axioms fixL
#print axioms fixR
#print axioms chooseRows
#print axioms nextL
#print axioms nextR
#print axioms left_program
#print axioms right_program
#print axioms erase_clock
#print axioms derandomize
end
end FullCube

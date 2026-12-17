import ForkCert

/-! A two-direction potential for the tolerance witness. No enumeration of pairs. -/
open ForkCert ForkCert.Act

namespace ForkRank

def advance (n x : Nat) : Act → Nat
  | a => if x+1=n then 0 else x+1
  | b => if x+1=n then 0 else x

def output (n x : Nat) : Act → Nat
  | a => 1
  | b => if x=0 then 0 else if x+1=n then 2 else 1

theorem advance_valid {n x : Nat} (hx : x < n) (i : Act) : advance n x i < n := by
  cases i <;> simp only [advance] <;> split <;> omega

def ringM (n : Nat) : Machine (Fin n) Act Unit where
  step x i := ⟨advance n x.val i, advance_valid x.isLt i⟩
  emit x i := output n x.val i
  view _ := ()

/-- Clockwise distance. At equal endpoints this is n (a whole turn), not 0;
only distinct endpoints are used in the constructive witness. -/
def dist (n x y : Nat) : Nat := if x<y then y-x else n-x+y

def pot (n x y : Nat) : Nat := n * dist n x y - x

def rank (n x y : Nat) : Nat := min (pot n x y) (pot n y x)

theorem rotate_dist {n x y : Nat} (hx : x<n) (hy : y<n) :
    dist n (advance n x a) (advance n y a) = dist n x y := by
  simp only [dist, advance]
  split <;> split <;> split <;> split <;> omega

theorem directed_step {n x y : Nat} (hx : x<n) (hy : y<n) (i : Act) :
    pot n x y ≤ pot n (advance n x i) (advance n y i) + 1 := by
  unfold pot
  cases i with
  | a =>
    rw [rotate_dist hx hy]
    have h : advance n x a ≤ x+1 := by simp only [advance]; split <;> omega
    omega
  | b =>
    by_cases last : x+1=n
    · have hd : dist n x y ≤ dist n (advance n x b) (advance n y b) + 1 := by
        simp only [advance, last, ite_true, dist]
        repeat' first | split | omega
      have bound := Nat.mul_le_mul_left n hd
      rw [Nat.mul_add, Nat.mul_one] at bound
      have xp : advance n x b = 0 := by simp [advance,last]
      omega
    · have hd : dist n x y ≤ dist n (advance n x b) (advance n y b) := by
        simp only [advance,last,ite_false,dist]
        repeat' first | split | omega
      have bound := Nat.mul_le_mul_left n hd
      have xp : advance n x b = x := by simp [advance,last]
      omega

theorem rank_step {n x y : Nat} (hx : x<n) (hy : y<n) (i : Act) :
    rank n x y ≤ rank n (advance n x i) (advance n y i) + 1 := by
  have h := directed_step hx hy i
  have h' := directed_step hy hx i
  unfold rank
  omega

theorem terminal_dir {n : Nat} (hn : 2 ≤ n) :
    pot n (n-1) 0 = 1 := by
  have h : dist n (n-1) 0 = 1 := by unfold dist; split <;> omega
  rw [pot,h,Nat.mul_one]
  omega

theorem reject_iff {n : Nat} (hn : 2≤n) (x y : Fin n) (i : Act) :
    (ringM n).reject 1 x y i ↔
      i = b ∧ ((x.val+1=n ∧ y.val=0) ∨ (x.val=0 ∧ y.val+1=n)) := by
  cases i with
  | a => simp [Machine.reject, ringM, output, gap]
  | b =>
    simp only [Machine.reject, ringM, output, gap, ne_eq, not_true_eq_false,
      or_false, true_and]
    repeat' first | split | omega

theorem reject_rank {n : Nat} (hn : 2≤n) (x y : Fin n) (i : Act)
    (h : (ringM n).reject 1 x y i) : rank n x.val y.val = 1 := by
  have large : 1 ≤ pot n 0 (n-1) := by
    have hd : 1 ≤ dist n 0 (n-1) := by unfold dist; split <;> omega
    have hle := Nat.mul_le_mul_left n hd
    rw [Nat.mul_one] at hle
    unfold pot
    omega
  rcases ((reject_iff hn x y i).mp h).2 with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [rank,show x.val=n-1 by omega,hy,terminal_dir hn]; omega
  · rw [rank,hx,show y.val=n-1 by omega,terminal_dir hn]; omega

/-- Every failed word includes its final, detecting symbol. -/
theorem lower {n : Nat} (hn : 2≤n) (x y : Fin n) (w : List Act)
    (bad : (ringM n).fails 1 x y w) : rank n x.val y.val ≤ w.length := by
  induction w generalizing x y with
  | nil => simp [Machine.fails] at bad
  | cons i w ih =>
    rw [Machine.fails] at bad
    rcases bad with instant | later
    · rw [reject_rank hn x y i instant, List.length_cons]
      omega
    · have tail := ih _ _ later
      have step := rank_step x.isLt y.isLt i
      change rank n (advance n x.val i) (advance n y.val i) ≤ w.length at tail
      rw [List.length_cons]
      omega

theorem rotate_decrease {n x y : Nat} (hx : x<n) (hy : y<n) (notLast : x+1≠n) :
    pot n x y = pot n (advance n x a) (advance n y a) + 1 := by
  have hd : 1 ≤ dist n x y := by unfold dist; split <;> omega
  have big := Nat.mul_le_mul_left n hd
  rw [Nat.mul_one] at big
  have xp : advance n x a = x+1 := by simp [advance, notLast]
  rw [pot,pot,rotate_dist hx hy,xp]
  omega

theorem merge_decrease {n x y : Nat} (hy : y<n) (last : x+1=n) (ne : x≠y) (ny : y≠0) :
    pot n x y = pot n (advance n x b) (advance n y b) + 1 := by
  have before : dist n x y = y+1 := by unfold dist; split <;> omega
  have afterD : dist n (advance n x b) (advance n y b) = y := by
    simp only [advance,last,ite_true,dist]
    repeat' first | split | omega
  have xp : advance n x b = 0 := by simp [advance,last]
  rw [pot,pot,before,afterD,xp,Nat.mul_add,Nat.mul_one]
  omega

/-- Pick a until the designated first endpoint is last, then b. Except on
the explicit terminal edge this cannot merge states or fail early. -/
theorem greedy {n : Nat} (hn : 2≤n) (x y : Fin n) (ne : x≠y) :
    ((ringM n).reject 1 x y b ∧ pot n x.val y.val = 1) ∨
    (∃ i : Act, ¬(ringM n).reject 1 x y i ∧
      (ringM n).step x i ≠ (ringM n).step y i ∧
      pot n x.val y.val = pot n ((ringM n).step x i).val ((ringM n).step y i).val + 1) := by
  have neq : x.val ≠ y.val := fun h => ne (Fin.ext h)
  by_cases last : x.val+1 = n
  · by_cases zero : y.val=0
    · left
      refine ⟨(reject_iff hn x y b).mpr ⟨rfl,Or.inl ⟨last,zero⟩⟩, ?_⟩
      rw [show x.val = n-1 by omega,zero,terminal_dir hn]
    · right
      refine ⟨b, ?_, ?_, merge_decrease y.isLt last neq zero⟩
      · rw [reject_iff hn]; omega
      · intro h
        have eq := congrArg Fin.val h
        simp only [ringM, advance] at eq
        split at eq <;> split at eq <;> omega
  · right
    refine ⟨a, ?_, ?_, rotate_decrease x.isLt y.isLt last⟩
    · simp [reject_iff hn]
    · intro h
      have eq := congrArg Fin.val h
      simp only [ringM, advance] at eq
      split at eq <;> split at eq <;> omega

theorem directed_witness {n : Nat} (hn : 2≤n) (x y : Fin n) (ne : x≠y) :
    ∃ w, (ringM n).fails 1 x y w ∧ w.length = pot n x.val y.val := by
  suffices aux : ∀ k : Nat, ∀ s t : Fin n, s ≠ t → pot n s.val t.val = k →
      ∃ w, (ringM n).fails 1 s t w ∧ w.length=k from
    aux _ x y ne rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s t neq val
    rcases greedy hn s t neq with ⟨hit,one⟩ | ⟨i,_,distinct,drop⟩
    · refine ⟨[b], ?_, ?_⟩
      · rw [Machine.fails]; exact Or.inl hit
      · rw [List.length_cons, List.length_nil]; omega
    · obtain ⟨w,bad,len⟩ := ih _ (show pot n ((ringM n).step s i).val
          ((ringM n).step t i).val < k by omega)
          ((ringM n).step s i) ((ringM n).step t i) distinct rfl
      refine ⟨i::w, ?_, ?_⟩
      · rw [Machine.fails]; exact Or.inr bad
      · rw [List.length_cons]; omega

/-- Both directions share a word under exchange of the two runs. -/
theorem exact_rank {n : Nat} (hn : 2≤n) (x y : Fin n) (ne : x≠y) :
    ∃ w, (ringM n).fails 1 x y w ∧ w.length = rank n x.val y.val ∧
      ∀ u, (ringM n).fails 1 x y u → w.length ≤ u.length := by
  have attained : ∃ w, (ringM n).fails 1 x y w ∧ w.length=rank n x.val y.val := by
    unfold rank
    rw [Nat.min_def]
    split
    · exact directed_witness hn x y ne
    · obtain ⟨w,h,l⟩ := directed_witness hn y x (Ne.symm ne)
      exact ⟨w,((ringM n).swapped 1 y x w).mp h,l⟩
  obtain ⟨w,bad,len⟩ := attained
  exact ⟨w,bad,len,fun u h => len ▸ lower hn x y u h⟩

theorem far_rank (n : Nat) (hn : 2≤n) :
    rank n 0 (n/2) = choose2 n := by
  have h0 : 0 < n/2 := by omega
  have main : dist n 0 (n/2) = n/2 := by unfold dist; split <;> omega
  have back : dist n (n/2) 0 = n-n/2 := by unfold dist; split <;> omega
  rw [rank,pot,pot,main,back,Nat.sub_zero]
  have ch := choose2_twice n
  have quad : n*(n-1)+n=n*n := by
    have add := Nat.mul_add n (n-1) 1
    rw [Nat.sub_add_cancel (show 1≤n by omega),Nat.mul_one] at add
    exact add.symm
  rcases (show n=n/2+n/2 ∨ n=n/2+n/2+1 by omega) with even | odd
  · have prod : n*n=n*(n/2)+n*(n/2) := by
      exact (congrArg (fun z => n*z) even).trans (Nat.mul_add n _ _)
    rw [show n-n/2=n/2 by omega]
    omega
  · have prod : n*n=n*(n/2)+n*(n/2)+n := by
      exact (congrArg (fun z => n*z) odd).trans
        (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one])
    rw [show n-n/2=n/2+1 by omega,Nat.mul_add,Nat.mul_one]
    omega

theorem extremal (n : Nat) (hn : 2≤n) :
    let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨n/2, by omega⟩
    ∃ w, (ringM n).fails 1 x y w ∧ w.length=choose2 n ∧
      ∀ u, (ringM n).fails 1 x y u → choose2 n ≤ u.length := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨n/2,by omega⟩
  have ne : x≠y := by
    intro h
    have eq : 0=n/2 := congrArg Fin.val h
    omega
  obtain ⟨w,bad,len,small⟩ := exact_rank hn x y ne
  have val : w.length=choose2 n := len.trans (far_rank n hn)
  exact ⟨w,bad,val,fun u h => val ▸ small u h⟩

/-! Padding by singleton fibres. Both the state type and projection type
are explicit Fin types; the projection is onto. No common-start reachability
assumption is made. -/
section Padding
variable {N m : Nat} (hm : 1 ≤ m) (lt : m < N)

def embed (x : Fin (N-m+1)) : Fin N :=
  ⟨x.val, by have := x.isLt; omega⟩

def padded : Machine (Fin N) Act (Fin m) where
  step s i := if h : s.val < N-m+1 then
      embed hm lt ((ringM (N-m+1)).step ⟨s.val,h⟩ i)
    else s
  emit s i := if s.val < N-m+1 then output (N-m+1) s.val i else 1
  view s := if h : s.val < N-m+1 then ⟨0,hm⟩
    else ⟨s.val-(N-m+1)+1,by omega⟩

theorem padded_view (x : Fin (N-m+1)) :
    (padded hm lt).view (embed hm lt x) = ⟨0,hm⟩ := by
  simp [padded,embed,x.isLt]

theorem padded_step (x : Fin (N-m+1)) (i : Act) :
    (padded hm lt).step (embed hm lt x) i =
       embed hm lt ((ringM (N-m+1)).step x i) := by
  simp [padded,embed,x.isLt]

theorem padded_emit (x : Fin (N-m+1)) (i : Act) :
    (padded hm lt).emit (embed hm lt x) i = (ringM (N-m+1)).emit x i := by
  simp [padded,embed,x.isLt,ringM]

theorem padded_words (x y : Fin (N-m+1)) (w : List Act) :
    (padded hm lt).fails 1 (embed hm lt x) (embed hm lt y) w ↔
      (ringM (N-m+1)).fails 1 x y w := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
    simp only [Machine.fails, Machine.reject, padded_emit, padded_step, padded_view, ih]
    simp [ringM]

theorem padded_onto (v : Fin m) : ∃ s, (padded hm lt).view s = v := by
  by_cases zero : v.val = 0
  · refine ⟨embed hm lt ⟨0,by omega⟩, ?_⟩
    rw [padded_view]
    exact Fin.ext zero.symm
  · refine ⟨⟨N-m+v.val,by omega⟩, ?_⟩
    apply Fin.ext
    simp only [padded]
    split <;> simp only <;> omega

theorem padded_fibre (s t : Fin N) (same : (padded hm lt).view s = (padded hm lt).view t)
    (ne : s ≠ t) : s.val < N-m+1 ∧ t.val < N-m+1 := by
  have val := congrArg Fin.val same
  have neq : s.val ≠ t.val := fun e => ne (Fin.ext e)
  simp only [padded] at val
  split at val <;> split at val <;> simp only at val <;> omega

theorem padded_upper (s t : Fin N) (same : (padded hm lt).view s = (padded hm lt).view t)
    (w : List Act) (bad : (padded hm lt).fails 1 s t w) :
    ∃ v, (padded hm lt).fails 1 s t v ∧ v.length ≤ choose2 (N-m+1) := by
  let core := (List.finRange (N-m+1)).map (embed hm lt)
  have mem : ∀ x : Fin N, x.val < N-m+1 → x ∈ core := by
    intro x h
    exact List.mem_map.mpr ⟨⟨x.val,h⟩,List.mem_finRange _,rfl⟩
  have cover : ∀ x y, (padded hm lt).view x = (padded hm lt).view y → x ≠ y →
      ∃ g ∈ [core], x ∈ g ∧ y ∈ g := by
    intro x y h ne
    have both := padded_fibre hm lt x y h ne
    exact ⟨core,by simp,mem x both.1,mem y both.2⟩
  obtain ⟨v,hv,small,_⟩ := (padded hm lt).fibre_bound 1 [core]
    (by simp [core]) cover s t same w bad
  exact ⟨v,hv,by simpa [core] using small⟩

theorem padded_attained :
    ∃ s t, s ≠ t ∧ (padded hm lt).view s = (padded hm lt).view t ∧
      ∃ w, (padded hm lt).fails 1 s t w ∧ w.length = choose2 (N-m+1) ∧
      ∀ u, (padded hm lt).fails 1 s t u → choose2 (N-m+1) ≤ u.length := by
  let x : Fin (N-m+1) := ⟨0,by omega⟩
  let y : Fin (N-m+1) := ⟨(N-m+1)/2,by omega⟩
  obtain ⟨w,bad,len,least⟩ := extremal (N-m+1) (by omega)
  refine ⟨embed hm lt x,embed hm lt y,?_,?_,w,
    (padded_words hm lt x y w).mpr bad,len,?_⟩
  · intro h
    have eq : 0 = (N-m+1)/2 := congrArg Fin.val h
    omega
  · rw [padded_view,padded_view]
  · exact fun u hu => least u ((padded_words hm lt x y u).mp hu)

end Padding

/-- Same endpoint machine for the universal upper bound and the extremal lower
bound. The first conjunct ensures there are exactly m nonempty visible fibres. -/
theorem tight_family (N m : Nat) (hm : 1 ≤ m) (lt : m < N) :
    ∃ M : Machine (Fin N) Act (Fin m),
      (∀ v : Fin m, ∃ s, M.view s = v) ∧
      (∀ s t, M.view s = M.view t → ∀ w, M.fails 1 s t w →
        ∃ u, M.fails 1 s t u ∧ u.length ≤ choose2 (N-m+1)) ∧
      (∃ s t, s ≠ t ∧ M.view s = M.view t ∧
        ∃ w, M.fails 1 s t w ∧ w.length = choose2 (N-m+1) ∧
        ∀ u, M.fails 1 s t u → choose2 (N-m+1) ≤ u.length) := by
  exact ⟨padded hm lt, padded_onto hm lt, padded_upper hm lt, padded_attained hm lt⟩

/-- For a word of the certified length, no nonempty tail can be discarded. -/
theorem proper_prefix_safe {n : Nat} (hn : 2≤n) (x y : Fin n) (u v : List Act)
    (nonempty : v ≠ []) (len : (u++v).length = rank n x.val y.val) :
    ¬(ringM n).fails 1 x y u := by
  intro bad
  have small := lower hn x y u bad
  have pos : 0 < v.length := List.length_pos_iff.mpr nonempty
  rw [List.length_append] at len
  omega

/-! An exact scaling without threshold ties for any natural-valued output. -/
variable {S A V : Type}

def stretch (M : Machine S A V) : Machine S A V :=
  {M with emit := fun s i => 3 * M.emit s i}

theorem stretch_reject (M : Machine S A V) (x y : S) (i : A) :
    gap ((stretch M).emit x i) ((stretch M).emit y i) ≠ 4 ∧
    ((stretch M).reject 4 x y i ↔ M.reject 1 x y i) := by
  simp only [stretch, Machine.reject, gap]
  exact ⟨by omega, or_congr (by omega) Iff.rfl⟩

theorem stretch_words (M : Machine S A V) (x y : S) (w : List A) :
    (stretch M).fails 4 x y w ↔ M.fails 1 x y w := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
    rw [Machine.fails, Machine.fails, (stretch_reject M x y i).2, ih]
    rfl

/-! Instantiate the previous list-cover theorem on the actual projection
fibres, not just on a supplied bound. The sum is exactly the state count. -/
section Counting
variable {N m : Nat}

def groupsOf (f : Fin N → Fin m) (xs : List (Fin N)) (vs : List (Fin m)) :=
  vs.map (fun v => xs.filter (fun x => v == f x))

theorem group_insert (f : Fin N → Fin m) (x : Fin N) (xs : List (Fin N))
    (vs : List (Fin m)) :
    ((groupsOf f (x::xs) vs).map List.length).sum =
      ((groupsOf f xs vs).map List.length).sum + vs.count (f x) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    unfold groupsOf at *
    simp only [List.map_cons,List.sum_cons,List.count_cons]
    rw [ih,List.filter_cons]
    split
    · rw [List.length_cons]; omega
    · omega

theorem group_total (f : Fin N → Fin m) (xs : List (Fin N)) :
    ((groupsOf f xs (List.finRange m)).map List.length).sum = xs.length := by
  induction xs with
  | nil =>
    generalize List.finRange m = vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      unfold groupsOf at *
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      rfl
  | cons x xs ih =>
    rw [group_insert, ih, (List.nodup_finRange m).count]
    simp [List.mem_finRange]

theorem all_machines_upper (M : Machine (Fin N) A (Fin m)) (ε : Nat)
    (onto : ∀ v, ∃ s, M.view s = v)
    (s t : Fin N) (vis : M.view s = M.view t) (w : List A) (bad : M.fails ε s t w) :
    ∃ v, M.fails ε s t v ∧ v.length ≤ choose2 (N-m+1) := by
  let groups := groupsOf M.view (List.finRange N) (List.finRange m)
  have pos : ∀ g ∈ groups, 0 < g.length := by
    intro g hg
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨x,px⟩ := onto v
    apply List.length_pos_of_mem (a := x)
    exact List.mem_filter.mpr ⟨List.mem_finRange x,by simp [px]⟩
  have cover : ∀ x y, M.view x = M.view y → x ≠ y →
      ∃ g ∈ groups, x ∈ g ∧ y ∈ g := by
    intro x y same _
    refine ⟨_,List.mem_map.mpr ⟨M.view x,List.mem_finRange _,rfl⟩,?_,?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp⟩
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp [same]⟩
  obtain ⟨v,hv,_,bound⟩ := M.fibre_bound ε groups pos cover s t vis w bad
  have size : groups.length=m := by simp [groups,groupsOf]
  have total : (groups.map List.length).sum=N :=
    (group_total M.view (List.finRange N)).trans List.length_finRange
  rw [size,total] at bound
  exact ⟨v,hv,bound⟩

end Counting

#print axioms advance_valid
#print axioms rotate_dist
#print axioms directed_step
#print axioms rank_step
#print axioms terminal_dir
#print axioms reject_iff
#print axioms reject_rank
#print axioms lower
#print axioms rotate_decrease
#print axioms merge_decrease
#print axioms greedy
#print axioms directed_witness
#print axioms exact_rank
#print axioms far_rank
#print axioms extremal
#print axioms padded_view
#print axioms padded_step
#print axioms padded_emit
#print axioms padded_words
#print axioms padded_onto
#print axioms padded_fibre
#print axioms padded_upper
#print axioms padded_attained
#print axioms tight_family
#print axioms proper_prefix_safe
#print axioms stretch_reject
#print axioms stretch_words
#print axioms group_insert
#print axioms group_total
#print axioms all_machines_upper

end ForkRank

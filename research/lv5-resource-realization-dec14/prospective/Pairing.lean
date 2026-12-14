import Global

/- No assumption of a raw read, locality, a policy family or a binary
   packet. For any scalar separated packet with 2L values and L outputs,
   pair lowest and highest absolute residuals. The sum of the two errors
   is at least 2c. Opposite virtual signs therefore yield a binary cut. -/
namespace Cut
set_option maxHeartbeats 3000000

abbrev Mark := Nat × Rat
def mag (x : Mark) := if 0 ≤ x.2 then x.2 else -x.2
def apart (c : Rat) (x y : Mark) :=
  x.1=y.1 → x.2+2*c ≤ y.2 ∨ y.2+2*c ≤ x.2

def wt (c r : Rat) (x : Mark) :=
  (if mag x ≤ r then 1 else 0) + (if mag x < 2*c-r then 1 else 0)

def right (c r : Rat) (x : Mark) :=
  if -r ≤ x.2 ∧ x.2 < 2*c-r then 1 else 0

def left (c r : Rat) (x : Mark) :=
  if r-2*c < x.2 ∧ x.2 ≤ r then 1 else 0

theorem twoShell (c r : Rat) (hr : 0 ≤ r) (hs : r < c) (x : Mark) :
    wt c r x = right c r x + left c r x := by
  unfold wt right left mag
  grind

theorem oneStrip (xs : List Mark) (f : Mark → Nat)
    (unit : ∀ x, f x ≤ 1)
    (sep : xs.Pairwise (fun x y => f x>0 → f y=0)) :
    total xs f ≤ 1 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨h,ht⟩ := List.pairwise_cons.mp sep
    rw [total]
    by_cases hz : f x=0
    · simpa [hz] using ih ht
    have he := congrT xs f (fun _ => 0) (fun y hy => h y hy (by omega))
    rw [he,constant]; simpa using unit x

theorem shellBound (c r : Rat) (hr : 0 ≤ r) (hs : r < c)
    (xs : List Mark) (sep : xs.Pairwise (apart c))
    (L : Nat) (cap : ∀ x ∈ xs, x.1 < L) : total xs (wt c r) ≤ 2*L := by
  let entry := fun k x => eqb (x : Mark).1 k * wt c r x
  have e (x : Mark) (hx : x ∈ xs) : total (List.range L) (fun k => entry k x) = wt c r x := by
    have h := scale (List.range L) (wt c r x) (eqb x.1)
    rw [single _ _ List.nodup_range,ite_eq_left (List.mem_range.mpr (cap x hx)),Nat.mul_one] at h
    rw [← h]; apply congrT; intro y _; unfold entry; exact Nat.mul_comm _ _
  have u (k : Nat) : total xs (entry k) ≤ 2 := by
    have p := oneStrip xs (fun x => eqb x.1 k * right c r x)
      (by intro x; unfold eqb right; grind)
      (sep.imp (by intro x y h; unfold apart at h; unfold eqb right; grind))
    have q := oneStrip xs (fun x => eqb x.1 k * left c r x)
      (by intro x; unfold eqb left; grind)
      (sep.imp (by intro x y h; unfold apart at h; unfold eqb left; grind))
    have he : entry k = fun x => eqb x.1 k * right c r x + eqb x.1 k * left c r x := by
      funext x; unfold entry; rw [twoShell c r hr hs,Nat.mul_add]
    rw [he,plus]; omega
  have hp := mono (List.range L) (fun k => total xs (entry k)) (fun _ => 2) (fun k _ => u k)
  rw [swap,constant,List.length_range,Nat.mul_comm,congrT _ _ _ e] at hp
  exact hp

theorem initialCount (xs : List Mark) (p : Mark → Prop) [DecidablePred p]
    (h : xs.Pairwise (fun a b => mag a ≤ mag b)) (hp : ∀ a b, mag a ≤ mag b → p b → p a)
    (i : Nat) (hi : i<xs.length) (ho : p xs[i]) :
    i+1 ≤ total xs (fun x => if p x then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons z xs ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    cases i with
    | zero =>
      have hz : p z := ho
      rw [total,ite_eq_left hz]; omega
    | succ i =>
      have hu : i < xs.length := by simpa using hi
      rw [List.getElem_cons_succ] at ho
      have hz := hp z xs[i] (h1 _ (List.getElem_mem hu)) ho
      have ht := ih h2 i hu ho
      rw [total,ite_eq_left hz]; omega

theorem oppositePair (c : Rat) (xs : List Mark)
    (sep : xs.Pairwise (apart c)) (ord : xs.Pairwise (fun a b => mag a ≤ mag b))
    (L : Nat) (cap : ∀ x ∈ xs, x.1 < L) (size : xs.length=2*L)
    (i j : Nat) (hi : i<xs.length) (hj : j<xs.length) (sum : i+j+1=xs.length) :
    2*c ≤ mag xs[i] + mag xs[j] := by
  have one (u v : Nat) (hu : u<xs.length) (hv : v<xs.length) (h : u+v+1=xs.length)
      (hsmall : mag xs[u]<c) (hnear : mag xs[v]<2*c-mag xs[u]) : False := by
    have h1 := initialCount xs (fun x => mag x ≤ mag xs[u]) ord (by intros; grind) u hu Rat.le_refl
    have h2 := initialCount xs (fun x => mag x < 2*c-mag xs[u]) ord (by intros; grind) v hv hnear
    have h3 := shellBound c (mag xs[u]) (by unfold mag; grind) hsmall xs sep L cap
    unfold wt at h3; rw [plus] at h3
    omega
  by_cases h : 2*c ≤ mag xs[i]+mag xs[j]
  · exact h
  by_cases lt : mag xs[i]<c
  · exact False.elim (one i j hi hj sum lt (by grind))
  exact False.elim (one j i hj hi (by omega) (by grind) (by grind))

def rankLE (x y : Mark) := decide (mag x ≤ mag y)
def ranked (xs : List Mark) := xs.mergeSort rankLE

theorem packedPair (c : Rat) (hc : 0 ≤ c) (xs : List Mark)
    (sep : xs.Pairwise (apart c))
    (L : Nat) (cap : ∀ x ∈ xs, x.1 < L) (size : xs.length=2*L)
    (i j : Nat) (hi : i<(ranked xs).length) (hj : j<(ranked xs).length)
    (sum : i+j+1=xs.length) :
    let u := mag (ranked xs)[i]
    let v := -mag (ranked xs)[j]
    4*c*c ≤ (u-v)*(u-v) ∧
      u*u = (ranked xs)[i].2*(ranked xs)[i].2 ∧
      v*v = (ranked xs)[j].2*(ranked xs)[j].2 := by
  have hp : (ranked xs).Perm xs := List.mergeSort_perm _ _
  have hs := (hp.pairwise_iff (R:=apart c) (by unfold apart; intros; grind)).mpr sep
  have ho : (ranked xs).Pairwise (fun a b => mag a ≤ mag b) := by
    apply List.Pairwise.imp _ (List.pairwise_mergeSort (le:=rankLE) ?_ ?_ xs)
    · unfold rankLE; intro x y h; exact of_decide_eq_true h
    · unfold rankLE; simp; intros; grind
    · unfold rankLE; simp; intros; exact Rat.le_total
  have hu := oppositePair c _ hs ho L (fun x hx => cap x (hp.mem_iff.mp hx))
      (hp.length_eq.trans size) i j hi hj (sum.trans hp.length_eq.symm)
  have he := Rat.mul_le_mul_of_nonneg_left hu (by grind : 0 ≤ 2*c)
  have hf := Rat.mul_le_mul_of_nonneg_right hu (by grind :
      0 ≤ mag (ranked xs)[i]+mag (ranked xs)[j])
  have sq (x : Mark) : mag x*mag x=x.2*x.2 := by unfold mag; grind
  dsimp
  exact ⟨by grind, sq _,by have hx := sq (ranked xs)[j]; grind⟩

end Cut

import Masked
namespace Probe
open TapeGap Weave Letter Finset
noncomputable section
variable {U R : Type} {m d j n r : ℕ} {F : Word → Bool}

def covered (f : R → Mask d) (a : List R) : Mask d :=
  univ.biUnion fun i : Fin a.length => (f (a.get i)).image (laneAt i.val)

theorem budget (f : R → Mask d) (cap : ∀ x, (f x).card≤r) (a : List R) :
    (covered f a).card≤r*pulses f a := by
  rw [pulse_sum,mul_sum]
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro i _
  apply card_image_le.trans
  by_cases h : f (a.get i) = ∅
  · rw [h]; simp
  · rw [active,ite_eq_right h,mul_one]; exact cap _

variable (e : Core U m F) (f : R → Mask d)
variable {a b : List R} {xs ys : Rows d}

theorem tag_transfer (l : xs.length=ys.length) (len : a.length=xs.length*d)
    (i : Fin d) (miss : i∉covered f a)
    (agree : ∀ j, j≠i → col xs j=col ys j)
    (safe : checked e f (seed e) a (serial xs)) :
    checked e f (seed e) a (serial ys) := by
  rintro t ⟨k,seen,yes⟩
  have ne : laneAt t.val k≠i := by
    intro eq
    exact miss (mem_biUnion.mpr ⟨t,mem_univ _,mem_image.mpr ⟨k,seen,eq⟩⟩)
  have step := address e.D xs ys l (seed e) (seed e) k t.val
    (by rw [←len]; exact t.isLt.le) rfl (agree _ ne)
  exact safe t ⟨k,seen,step.trans yes⟩

theorem audited (ok : win e f (j+n) (a++b)) (la : a.length=j*d) (lb : b.length=n*d)
    (on : e.out e.A=true) (lx : xs.length=j) (ly : ys.length=n)
    (marked : ∀ i, walk e.D e.s (col xs i)=e.A) :
    goal F (xs++ys)=true ↔ checked e f (seed e) a (serial xs) ∧ pulses f b=0 := by
  have same := ok (xs++ys) (by simp [lx,ly])
  dsimp only at same
  rw [←same,serial_cat]
  apply readout _ _ _ _ _ _ (by rw [serial_len,lx,la]) (by rw [serial_len,ly,lb]) on
  funext i
  rw [profile,marked]

theorem altered (w : Witness e j) (u : m≤j) :
    ∃ x : Word, x.length=j ∧ walk e.D e.s x=e.A ∧ ∀ y : Word, F (x++y)=false := by
  obtain ⟨x,l,q⟩ := w.early
  let v := List.replicate (j-m) C
  refine ⟨x++v,by simp [l,v];omega,by rw [walk_join,q,hold e.stable],?_⟩
  intro y
  rw [List.append_assoc,Bool.eq_false_iff,ne_eq,e.spec _ _ l]
  exact fun p => p.1 q

/-- Every successful tape must cover *all* logical lanes before the tail.
    The proof uses the same tape for the positive word and d negative variants. -/
theorem coverage (w : Witness e j) (u : m≤j) (ok : win e f (j+n) (a++b))
    (la : a.length=j*d) (lb : b.length=n*d) :
    covered f a=univ ∧ pulses f b=0 := by
  obtain ⟨x,l,awakeX,good⟩ := w.late
  obtain ⟨v,p,awakeV,bad⟩ := altered e w u
  obtain ⟨xs,lx,base⟩ := all_cols (d:=d) (fun _ => x) (fun _ => l)
  let ys : Rows d := List.replicate n (fun _ => C)
  have ly : ys.length=n := List.length_replicate ..
  have pos : goal F (xs++ys)=true := by
    rw [goal_yes]
    intro i
    rw [col_cat,base]
    exact later e _ _ (by omega) good awakeX
  have proof := (audited e f ok la lb w.on lx ly (by intro i; rw [base,awakeX])).mp pos
  refine ⟨eq_univ_of_forall ?_,proof.2⟩
  intro i
  by_contra missing
  let z := fun k : Fin d => if k=i then v else x
  obtain ⟨ws,lw,changed⟩ := all_cols (n:=j) z (by intro k;unfold z;split;exact p;exact l)
  have same : ∀ k, k≠i → col xs k=col ws k := by
    intro k ne
    rw [base,changed];simp [z,ne]
  have safety := tag_transfer e f (lx.trans lw.symm) (la.trans (by rw [lx])) i missing same proof.1
  have ready (k : Fin d) : walk e.D e.s (col ws k)=e.A := by
    rw [changed];unfold z;split;exact awakeV;exact awakeX
  have hit := (audited e f ok la lb w.on lw ly ready).mpr ⟨safety,proof.2⟩
  have contradiction := (goal_yes _ _).mp hit i
  rw [col_cat,changed,show z i=v by simp [z],bad] at contradiction
  cases contradiction

theorem pathwise (w : Witness e j) (u : m≤j) (ok : win e f (j+n) (a++b))
    (la : a.length=j*d) (lb : b.length=n*d) (cap : ∀ x, (f x).card≤r) :
    d≤r*pulses f a ∧ pulses f b=0 := by
  obtain ⟨h,g⟩ := coverage e f w u ok la lb
  have c := budget f cap a
  rw [h,card_univ,Fintype.card_fin] at c
  exact ⟨c,g⟩

theorem two_hits (w : Witness e j) (u : m≤j) (ok : win e f (j+n) (a++b))
    (la : a.length=j*d) (lb : b.length=n*d) (cap : ∀ x, (f x).card≤r) (short : r<d) :
    1<pulses f a ∧ pulses f b=0 := by
  obtain ⟨h,g⟩ := pathwise e f w u ok la lb cap
  refine ⟨?_,g⟩
  by_contra! one
  have l := Nat.mul_le_mul_left r one
  omega

#print axioms budget
#print axioms tag_transfer
#print axioms audited
#print axioms altered
#print axioms coverage
#print axioms pathwise
#print axioms two_hits
end
end Probe

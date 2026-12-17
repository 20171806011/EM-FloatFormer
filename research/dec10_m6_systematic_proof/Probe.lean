import AffineRadius
set_option autoImplicit false
open AffineRadius
namespace Probe

def trace {I:Type} : Tree I → (I→Bool) → List I
| .leaf _, _ => []
| .ask i l r, bits => i :: (if bits i then trace r bits else trace l bits)

theorem trace_length {I:Type} (t:Tree I) (bits:I→Bool) :
    (trace t bits).length ≤ depth t := by
  induction t with
  | leaf c => simp [trace,depth]
  | ask i l r il ir =>
    cases h:bits i <;> simp [trace,depth,h]
    · omega
    · omega

theorem trace_correct {I:Type} (t:Tree I) (bits other:I→Bool)
    (same:∀ i∈trace t bits, other i=bits i) : run t other=run t bits := by
  induction t with
  | leaf c => rfl
  | ask i l r il ir =>
    have he:=same i (by simp [trace])
    simp only [run,he]
    cases h:bits i <;> simp [h]
    · apply il; intro j hj; apply same; simp [trace,h,hj]
    · apply ir; intro j hj; apply same; simp [trace,h,hj]

def raws {R A:Type} (l:List (Sum R A)) : Nat :=
  (l.filter (fun i => match i with | .inl _ => true | .inr _ => false)).length

def extras {R A:Type} (l:List (Sum R A)) : Nat :=
  (l.filter (fun i => match i with | .inl _ => false | .inr _ => true)).length

theorem partition {R A:Type} (l:List (Sum R A)) : raws l+extras l=l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => cases i <;> simp [raws,extras] at * <;> omega

theorem contains_extra {R A:Type} (l:List (Sum R A))
    (h: 0 < extras l) : ∃ i:A, Sum.inr i ∈ l := by
  induction l with
  | nil => simp [extras] at h
  | cons i l ih =>
    cases i with
    | inl j =>
      obtain ⟨j,hj⟩ := ih (by simpa [extras] using h)
      exact ⟨j, by simp [hj]⟩
    | inr j => exact ⟨j,by simp⟩

theorem one_extra_same {R A:Type} (l:List (Sum R A)) (i j:A)
    (hi:Sum.inr i ∈ l) (hj:Sum.inr j ∈ l) (h:extras l ≤ 1) : i=j := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    cases k with
    | inl k =>
      have H: extras (Sum.inl k::l) = extras l := by simp [extras]
      exact ih (by simpa using hi) (by simpa using hj) (by omega)
    | inr k =>
      have hh: extras (Sum.inr k::l) = extras l + 1 := by simp [extras]
      have z: extras l=0 := by omega
      have no : ∀ j:A, Sum.inr j ∉ l := by
        intro j hj
        have H : Sum.inr j ∈ l.filter (fun i => match i with | Sum.inl _ => false | .inr _ => true) := by
          simp [hj]
        have hn:=List.length_pos_of_mem H
        change 0<extras l at hn; omega
      have h₁:i=k := by simpa [no] using hi
      have h₂:j=k := by simpa [no] using hj
      exact h₁.trans h₂.symm

def firstExtra {R A:Type} (fix:R→Bool) : Tree (Sum R A) → Option A
| .leaf _ => none
| .ask (.inr a) _ _ => some a
| .ask (.inl r) l s => if fix r then firstExtra fix s else firstExtra fix l

theorem first_head {R A:Type} (fix:R→Bool) (t:Tree (Sum R A)) (bits:Sum R A→Bool)
    (ok:∀ r, Sum.inl r∈trace t bits → bits (.inl r)=fix r)
    (h:0<extras (trace t bits)) :
    ∃ a:A, firstExtra fix t=some a ∧ Sum.inr a ∈ trace t bits := by
  induction t with
  | leaf c => simp [trace,extras] at h
  | ask k l r il ir =>
    cases k with
    | inr i => exact ⟨i,rfl,by simp [trace]⟩
    | inl j =>
      have hx:=ok j (by simp [trace])
      cases he:fix j
      · rw [he] at hx
        obtain ⟨a,ha,hm⟩:=il (by
          intro i hi; apply ok; simp [trace,hx,hi]) (by simpa [trace,hx,extras] using h)
        exact ⟨a,by simp [firstExtra,he,ha],by simp [trace,hx,hm]⟩
      · rw [he] at hx
        obtain ⟨a,ha,hm⟩:=ir (by
          intro i hi; apply ok; simp [trace,hx,hi]) (by simpa [trace,hx,extras] using h)
        exact ⟨a,by simp [firstExtra,he,ha],by simp [trace,hx,hm]⟩

-- A branch on a source patch has at most one summary read if it already
-- needs two raw reads. The first summary address then does not depend
-- on the source within that patch, even when the rest of the tree adapts.
theorem single_summary_on_patch {R A S:Type} (t:Tree (Sum R A)) (D:S→Sum R A→Bool)
    (fix:R→Bool) (w:S) (dep:depth t ≤ 3)
    (raw:∀ x y r, Sum.inl r∈trace t (D x) → D y (.inl r)=fix r)
    (many:∀ x, 2 ≤ raws (trace t (D x)))
    (plus:∀ x, 0 < extras (trace t (D x))) :
    ∃ a:A, ∀ x y, D x (.inr a)=D y (.inr a) → run t (D x)=run t (D y) := by
  obtain ⟨a,ha,_⟩ := first_head fix t (D w) (raw w w) (plus w)
  refine ⟨a,?_⟩
  intro x y he
  have hlen:=trace_length t (D y)
  have hpart:=partition (trace t (D y))
  have hraw:=many y
  have hle:extras (trace t (D y)) ≤ 1 := by omega
  obtain ⟨a',ha',hm⟩:=first_head fix t (D y) (raw y y) (plus y)
  rw [ha,Option.some.injEq] at ha'
  subst a'
  apply trace_correct
  intro k hk
  cases k with
  | inl r =>
    exact (raw y x r hk).trans (raw y y r hk).symm
  | inr j =>
    have hj:=one_extra_same _ _ _ hk hm hle
    exact hj ▸ he

/-- Given transcript separation witnesses, a high-weight parity with a
unique complementary direction-two representation cannot use mixed or
adaptive paths to hide a second nonlinear summary read. -/
theorem complementary_pair_obstruction {R A S P:Type} (t:Tree (Sum R A))
    (D:S→Sum R A→Bool) (goal:S→Bool) (patch:P→S) (w:P) (fix:R→Bool)
    (allowed:R→Prop) (dep:depth t ≤ 3) (correct:∀ x, run t (D x)=goal x)
    (raw_impossible:∀ (x:S) (l:List (Sum R A)), l.length≤3 → extras l=0 →
      ∃ y:S, (∀ i∈l, D y i=D x i) ∧ goal y ≠ goal x)
    (wrong_pair:∀ (x:S) (l:List (Sum R A)), l.length≤3 → 0<extras l →
      (raws l < 2 ∨ ∃ r:R, Sum.inl r ∈ l ∧ ¬allowed r) →
      ∃ y:S, (∀ i∈l, D y i=D x i) ∧ goal y ≠ goal x)
    (fixed_patch:∀ r, allowed r → ∀ x:P, D (patch x) (.inl r)=fix r)
    (nonlinear:∀ a:A, ∃ x y:P, D (patch x) (.inr a)=D (patch y) (.inr a) ∧
                                                     goal (patch x)≠goal (patch y)) : False := by
  classical
  have no_collision : ∀ (x:S) (y:S),
      (∀ i∈trace t (D x), D y i=D x i) → goal y=goal x := by
    intro x y h; simpa only [correct] using trace_correct t (D x) (D y) h
  have pathshort : ∀ x:S, (trace t (D x)).length≤3 := fun x =>
    Nat.le_trans (trace_length t (D x)) dep
  have summary : ∀ x:S, 0<extras (trace t (D x)) := by
    intro x
    apply Classical.byContradiction; intro h
    obtain ⟨y,he,hf⟩ := raw_impossible x (trace t (D x)) (pathshort x) (by omega)
    exact hf (no_collision x y he)
  have legal : ∀ x:S, ¬(raws (trace t (D x)) < 2 ∨ ∃ r:R, Sum.inl r ∈ trace t (D x) ∧ ¬allowed r) := by
    intro x h
    obtain ⟨y,he,hf⟩:=wrong_pair x _ (pathshort x) (summary x) h
    exact hf (no_collision x y he)
  have nr : ∀ x y:P, ∀ r:R, Sum.inl r∈trace t (D (patch x)) → D (patch y) (.inl r)=fix r := by
    intro x y r hr
    by_cases ha:allowed r
    · exact fixed_patch r ha y
    · exact False.elim (legal (patch x) (Or.inr ⟨r,hr,ha⟩))
  have ct : ∀ x:P, 2≤raws (trace t (D (patch x))) := by
    intro x; by_cases z:2≤raws (trace t (D (patch x)))
    · exact z
    · exact False.elim (legal (patch x) (Or.inl (by omega)))
  obtain ⟨a,ha⟩:=single_summary_on_patch t (fun x=>D (patch x)) fix w dep nr ct (fun x=>summary (patch x))
  obtain ⟨x,y,hxy,hf⟩:=nonlinear a
  exact hf (by simpa only [correct] using ha x y hxy)

-- This small Boolean lemma supplies the final collision whenever a
-- nonconstant affine target cannot be a literal of the one summary bit.
theorem one_bit_factors {S:Type} (f q:S→Bool)
    (w:∃ x y:S, q x≠q y)
    (noCollision:∀ x y:S, f x=f y → q x=q y) :
    (∀ x:S, q x=f x) ∨ (∀ x:S, q x=(!f x)) := by
  obtain ⟨u,v,h⟩:=w
  have k : f u≠f v := fun h' => h (noCollision u v h')
  cases hu:f u <;> cases hv:f v <;> cases qu:q u <;> cases qv:q v
  all_goals try simp [hu,hv,qu,qv] at k h
  all_goals first
    | left; intro x; cases hx:f x
      all_goals first
      | simpa [qu,hx] using noCollision x u (hx.trans hu.symm)
      | simpa [qv,hx] using noCollision x v (hx.trans hv.symm)
    | right; intro x; cases hx:f x
      all_goals first
      | simpa [qu,hx] using noCollision x u (hx.trans hu.symm)
      | simpa [qv,hx] using noCollision x v (hx.trans hv.symm)

#print axioms trace_correct
#print axioms single_summary_on_patch
#print axioms complementary_pair_obstruction
#print axioms one_bit_factors
end Probe

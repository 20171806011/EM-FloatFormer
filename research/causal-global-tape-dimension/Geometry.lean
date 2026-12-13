import Machine

namespace Dimension
noncomputable section
variable {S A O : Type} {d : Row S A} {s : S} {o : Decoder S O} {u v : Tape S A}
  {H : ℕ}

def leftLen (W : ℕ) := W*(W-1)
def pairCount (W : ℕ) := W*(W-1)/2
def rightLen (W : ℕ) := pairCount W * max 1 (W-2)
def horizon (W : ℕ) := max (leftLen W) (rightLen W)

theorem left_steps (s : S) (u : Tape S A) (d : Row S A) :
    extendible (fun n z => seen s (u++List.replicate n d) z) := by
  intro k n x h
  rw [List.replicate_add,←List.append_assoc] at h
  obtain ⟨a,b,e⟩ := seen_cat.mp h
  refine ⟨a,b,fun t p => ?_⟩
  change seen s (u++List.replicate (t+k) d) x
  rw [List.replicate_add,←List.append_assoc]
  exact seen_cat.mpr ⟨a,p,e⟩

theorem rollbackL [Fintype S] (size : 2 ≤ Fintype.card S)
    (time : leftLen (Fintype.card S) ≤ H)
    (h : reach s (u++List.replicate (H+1) d)) : reach s (u++List.replicate H d) := by
  have cap := point_height (fun n z => seen s (u++List.replicate n d) z)
  have eq : Fintype.card S = Fintype.card S-1+1 := by omega
  rw [eq] at cap
  exact first_fill (left_steps s u d) cap (by omega) time h

section
variable [LinearOrder S]
abbrev Pair (S : Type) [LinearOrder S] := {p : S × S // p.1<p.2}

def diagEq (S : Type) : {p : S × S // p.1=p.2} ≃ S where
  toFun x := x.val.1
  invFun x := ⟨(x,x),rfl⟩
  left_inv := by rintro ⟨⟨x,y⟩,h⟩; exact Subtype.ext (Prod.ext rfl h)
  right_inv _ := rfl

def orient (z : {p : S × S // ¬p.1=p.2}) : Pair S × Bool :=
  if h : z.val.1 < z.val.2 then (⟨z.val,h⟩,false)
  else (⟨z.val.swap,lt_of_le_of_ne (le_of_not_gt h) (Ne.symm z.prop)⟩,true)

def ordered : Pair S × Bool → {p : S × S // ¬p.1=p.2}
  | (p,false) => ⟨p.val,p.prop.ne⟩
  | (p,true) => ⟨p.val.swap,p.prop.ne.symm⟩

def pairEq (S : Type) [LinearOrder S] : Pair S × Bool ≃ {p : S × S // ¬p.1=p.2} where
  toFun := ordered
  invFun := orient
  left_inv := by
    rintro ⟨⟨⟨x,y⟩,lt⟩,b⟩
    change x<y at lt
    cases b
    · simp [ordered,orient,lt]
    · simp [ordered,orient,not_lt.mpr lt.le]
  right_inv := by
    rintro ⟨⟨x,y⟩,h⟩
    simp only [orient]
    split <;> rfl

theorem card_pairs (S : Type) [Fintype S] [LinearOrder S] :
    Fintype.card (Pair S) = pairCount (Fintype.card S) := by
  have eq := Fintype.card_congr (pairEq S)
  rw [Fintype.card_prod,Fintype.card_bool,
    Fintype.card_subtype_compl (fun z : S×S => z.1=z.2),
    Fintype.card_congr (diagEq S),Fintype.card_prod] at eq
  unfold pairCount
  rw [Nat.mul_sub,Nat.mul_one,←eq,Nat.mul_div_cancel _ (by decide)]

def apartPair (o : Decoder S O) (v : Tape S A) (p : Pair S) := apart o v p.val.1 p.val.2

theorem pair_cover : separate o v ↔ ∀ p : Pair S, apartPair o v p := by
  constructor
  · exact fun h p => h _ _ p.prop.ne
  · intro h x y ne
    rcases lt_or_gt_of_ne ne with a|a
    · exact h ⟨(x,y),a⟩
    · exact exchange_pair.mpr (h ⟨(y,x),a⟩)

theorem right_steps (o : Decoder S O) (v : Tape S A) (d : Row S A) :
    extendible (fun n => apartPair o (List.replicate n d++v)) := by
  intro k n p h
  unfold apartPair at h
  rw [Nat.add_comm n k,List.replicate_add,List.append_assoc] at h
  obtain ⟨x,l,sep⟩ := apart_cat.mp h
  let a := run p.val.1 (List.replicate k d) x
  let b := run p.val.2 (List.replicate k d) x
  have ne : a≠b := by
    intro eq
    change apart _ _ a b at sep
    exact irrefl (eq ▸ sep : apart _ _ b b)
  have more (t : ℕ) (g : apart o (List.replicate t d++v) a b) :
      apartPair o (List.replicate (t+k) d++v) p := by
    unfold apartPair
    rw [Nat.add_comm t k,List.replicate_add,List.append_assoc]
    exact apart_cat.mpr ⟨x,l,g⟩
  rcases lt_or_gt_of_ne ne with e|e
  · exact ⟨⟨(a,b),e⟩,sep,more⟩
  · exact ⟨⟨(b,a),e⟩,exchange_pair.mp sep,fun t h => more t (exchange_pair.mp h)⟩

end

def response (o : Decoder S O) (v : Tape S A) (z : S) (x : Word A) : Option O :=
  if x.length=v.length then some (o (run z v x)) else none

theorem response_ne {a b : S} : apart o v a b ↔ response o v a ≠ response o v b := by
  constructor
  · rintro ⟨x,l,k⟩ e
    exact k (by simpa [response,l] using congrFun e x)
  · intro h
    by_contra none
    apply h
    funext x
    by_cases l : x.length=v.length
    · have same : o (run a v x)=o (run b v x) :=
        Classical.byContradiction fun ne => none ⟨x,l,ne⟩
      simp [response,l,same]
    · simp [response,l]

theorem rollbackR [Fintype S] (size : 2 ≤ Fintype.card S)
    (time : rightLen (Fintype.card S) ≤ H)
    (h : separate o (List.replicate (H+1) d++v)) : separate o (List.replicate H d++v) := by
  let : LinearOrder S := LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective
  let : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let f (n : ℕ) := response o (List.replicate n d++v)
  let P (n : ℕ) := apartPair o (List.replicate n d++v)
  have cap : height P (max 1 (Fintype.card S-2)+1) := by
    have e := pair_height (P:=P) f (fun p : Pair S => p.val.1) (fun p => p.val.2)
      (fun _ _ => response_ne)
    exact fun r c n fresh => le_trans (e r c n fresh) (by omega)
  have time' : Fintype.card (Pair S) * max 1 (Fintype.card S-2) ≤ H := by
    rw [card_pairs]; exact time
  exact pair_cover.mpr (first_fill (right_steps o v d) cap (by omega) time' (pair_cover.mp h))

#print axioms left_steps
#print axioms rollbackL
#print axioms card_pairs
#print axioms pair_cover
#print axioms right_steps
#print axioms response_ne
#print axioms rollbackR
end
end Dimension

import Splice
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {b r h : ℕ}
open scoped Classical

abbrev Label (O : Type) (h : ℕ) := (Fin h → O) × O

/-- h symbols identify a batch of words with common intermediate action;
the very next symbol labels the exact word. Its tick counts as a write. -/
theorem staged {code : Truth J → Label O h} (uniq : Names S code)
    (early : 1≤h) (time : h<r) (Q : Board J) (mid : Truth J → Board J)
    (head : ∀ x∈S, ∀ y∈S, (code x).1=(code y).1 → mid x=mid y)
    (step : ∀ w∈S, dist Q (mid w)≤b)
    (tail : ∀ w∈S, dist (mid w) (ideal w)≤b*(r-h)) :
    Nonempty (Dialogue S O b r) := by
  let out := fun (w : Truth J) i => if p : i<h then (code w).1 ⟨i,p⟩ else (code w).2
  let path := fun w => route (mid w) (ideal w) (b*(r-h))
  have paid (w : Truth J) (m : w∈S) : Walk (mid w) (ideal w) (b*(r-h)) (path w) :=
    follows (tail _ m)
  let act := fun (w : Truth J) i => if i<h then Q else path w (b*(i-h))
  have on (w : Truth J) (m : w∈S) : act w h=mid w := by
    simp [act,(paid w m).start]
  have late (w : Truth J) (i : ℕ) (g : h≤i) : act w i=path w (b*(i-h)) := by
    simp [act,not_lt.mpr g]
  refine ⟨⟨Q,out,act,?_,?_,?_,?_⟩⟩
  · intro i x m y n s
    by_cases a : i<h
    · simp [act,a]
    have first : (code x).1=(code y).1 := by
      funext j
      simpa [out,j.isLt] using s j.val (by omega)
    by_cases e : i=h
    · rw [e,on x m,on y n,head x m y n first]
    have last : (code x).2=(code y).2 := by simpa [out] using s h (by omega)
    rw [uniq x m y n (Prod.ext first last)]
  · intro w _
    simp [act,show 0<h by omega]
  · intro w m i lt
    by_cases a : i+1<h
    · simp [act,a,show i<h by omega,self_dist]
    by_cases e : i+1=h
    · rw [e,on w m]
      simpa [act,show i<h by omega] using (show dist Q (mid w)≤b from step w m)
    rw [late _ _ (by omega),late _ _ (by omega),show i+1-h=i-h+1 by omega]
    exact wide_step (paid w m).step (Nat.mul_le_mul_left b (by omega))
  · intro w m
    rw [late _ _ time.le,(paid w m).finish]

omit [Fintype J] [DecidableEq J] in
theorem label_words [Fintype O] (fallback : O)
    (fit : S.card≤Fintype.card O ^ (h+1)) :
    ∃ f : Truth J → Label O h, Names S f := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Actual S)≤Fintype.card (Label O h) by
      unfold Actual Label
      simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,
        Fintype.card_fin,pow_succ] using fit)
  let f := Function.extend (@Subtype.val _ (fun w => w∈S)) e
    (fun _ => ((fun _ => fallback),fallback))
  have g (w : Actual S) : f w.val=e w := Subtype.val_injective.extend_apply _ _ _
  refine ⟨f,?_⟩
  intro x hx y hy same
  rw [show f x=e ⟨x,hx⟩ from g ⟨x,hx⟩,show f y=e ⟨y,hy⟩ from g ⟨y,hy⟩] at same
  exact congrArg Subtype.val (e.injective same)

theorem ordinary [Fintype O] (fallback : O) (early : 1≤h) (time : h<r)
    (live : S.Nonempty) (room : S.card≤Fintype.card O ^ (h+1))
    (short : b*r<width S) {Q : Board J} (fit : Fits S Q (b*(r-h))) :
    Threat S b O := by
  obtain ⟨f,g⟩ := label_words fallback room
  refine ⟨live,r,staged g early time Q (fun _ => Q) ?_ ?_ fit,short⟩
  · exact fun _ _ _ _ _ => rfl
  exact fun _ _ => by rw [self_dist];omega

#print axioms staged
#print axioms label_words
#print axioms ordinary
end Reveal

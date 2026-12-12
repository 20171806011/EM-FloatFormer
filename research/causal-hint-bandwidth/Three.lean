import Provisional
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {a b c : Truth J}

omit [Fintype J] [DecidableEq J] in
theorem second_distinguishes (j : J) (active : ¬(a j=b j ∧ a j=c j)) :
    ∃ B : Truth J → Bool, ∀ u : Truth J, u=a ∨ u=b ∨ u=c →
      ∀ v : Truth J, v=a ∨ v=b ∨ v=c → u j=v j → B u=B v → u=v := by
  classical
  let B : Truth J → Bool := fun w =>
    if w=a then true else if w=b then decide (a j≠b j) else false
  refine ⟨B,?_⟩
  intro u x v y eq seen
  simp only [B] at seen
  grind

theorem binary_three {tag : Bool → O} (inj : Function.Injective tag)
    (x0 : ¬Between b c a) (y0 : ¬Between a c b) (z0 : ¬Between a b c)
    (big : 4≤width (trio a b c)) : Nonempty (Plan (trio a b c) O) := by
  obtain ⟨q,inc,num,small,low⟩ := prepare_three x0 y0 z0
  obtain ⟨j,empty,h⟩ := extra_row inc num big
  obtain ⟨B,splits⟩ := second_distinguishes j h
  let M := fun w : Truth J => insert (j,w j) q
  have low2 (w : Truth J) (m : w∈trio a b c) : (M w \ ideal w).card≤1 := by
    have sub : M w \ ideal w ⊆ q \ ideal w := by
      intro p g
      obtain ⟨i,n⟩ := mem_sdiff.mp g
      rcases mem_insert.mp i with rfl|r
      · exact False.elim (n ((belongs _ _ _).mpr rfl))
      exact mem_sdiff.mpr ⟨r,n⟩
    exact (card_le_card sub).trans (low _ m)
  refine ⟨⟨q,M,fun w => tag (w j),fun w => tag (B w),small,low,?_,low2,?_,?_,?_⟩⟩
  · exact fun w _ => insert_step (empty (w j))
  · intro w m
    apply suffix_room ⟨w,m⟩ _ (low2 w m)
    rw [show M w=insert (j,w j) q by rfl,card_insert_of_notMem (empty _),num]
  · intro u _ v _ e
    simp [M,inj e]
  · intro u m v k e f
    simp only [trio,mem_insert,mem_singleton] at m k
    exact splits _ m _ k (inj e) (inj f)

theorem ternary_three {u v z : O} (uv : u≠v) (uz : u≠z) (vz : v≠z)
    (x0 : ¬Between b c a) (y0 : ¬Between a c b) (z0 : ¬Between a b c) :
    Nonempty (Plan (trio a b c) O) := by
  obtain ⟨q,inc,num,small,low⟩ := prepare_three x0 y0 z0
  let A := fun w : Truth J => if w=a then u else if w=b then v else z
  have unique (w : Truth J) (m : w∈trio a b c) (r : Truth J) (k : r∈trio a b c)
      (e : A w=A r) : w=r := by
    simp only [trio,mem_insert,mem_singleton] at m k
    simp only [A] at e
    grind
  let n := width (trio a b c)-1
  let path := fun w => route q (ideal w) n
  have enough := balance (show (trio a b c).Nonempty from ⟨a,by simp [trio]⟩)
  have pos : 1≤n := by unfold n;omega
  have good (w : Truth J) (m : w∈trio a b c) : Walk q (ideal w) n (path w) := by
    apply follows
    have d := accounting q (ideal w)
    rw [size] at d
    have h := low _ m
    unfold n
    omega
  refine ⟨⟨q,fun w => path w 1,A,fun _ => u,small,low,?_,?_,?_,?_,?_⟩⟩
  · intro w m
    have g := (good w m).step 0 pos
    rwa [(good w m).start] at g
  · intro w m
    exact ((good w m).guard _ _ pos).trans (max_le (low _ m) (by simp))
  · intro w m
    have cost := bounded_path (path w) (good w m).step pos (le_refl n)
    rw [(good w m).finish] at cost
    unfold n at cost pos
    omega
  · intro w m r k e
    rw [unique _ m _ k e]
  · exact fun w m r k e _ => unique w m r k e

#print axioms second_distinguishes
#print axioms binary_three
#print axioms ternary_three
end Reveal

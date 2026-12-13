import Sharp
import Shallow
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {S H C : Book J} {b r t T : ℕ}
open scoped Classical

/-- Only the remaining suffix: one exogenous tape and one physical history per
word of S. Every word starts at the same board, which need not be empty. -/
structure Dialogue (S : Book J) (O : Type) (b r : ℕ) where
  root : Board J
  send : Truth J → ℕ → O
  run : Truth J → ℕ → Board J
  causal : ∀ i u, u∈S → ∀ v, v∈S → (∀ j, j<i → send u j=send v j) → run u i=run v i
  init : ∀ u∈S, run u 0=root
  step : ∀ u∈S, ∀ i, i<r → dist (run u i) (run u (i+1))≤b
  done : ∀ u∈S, run u r=ideal u

def Threat (S : Book J) (b : ℕ) (O : Type) :=
  S.Nonempty ∧ ∃ r, Nonempty (Dialogue S O b r) ∧ b*r<width S

def Minor (H : Book J) (b : ℕ) (O : Type) :=
  Threat H b O ∧ ∀ S, S⊂H → ¬Threat S b O

def Reduced (C : Book J) (b : ℕ) (O : Type) (n : ℕ) :=
  ∀ S, S⊆C → S.card≤n → ¬Threat S b O

def Dialogue.reduce (d : Dialogue H O b r) (sub : S⊆H) : Dialogue S O b r where
  root := d.root
  send := d.send
  run := d.run
  causal i _ g _ h := d.causal i _ (sub g) _ (sub h)
  init _ g := d.init _ (sub g)
  step _ g := d.step _ (sub g)
  done _ g := d.done _ (sub g)

theorem suffix_fits (d : Dialogue S O b r) : Fits S d.root (b*r) := by
  intro w m
  have path (i : ℕ) (hi : i≤r) : dist d.root (d.run w i)≤b*i := by
    induction i with
    | zero => rw [d.init _ m,self_dist];omega
    | succ i ih =>
      have a := triangle d.root (d.run w i) (d.run w (i+1))
      have x := ih (by omega)
      have y := d.step _ m i hi
      rw [Nat.mul_succ]
      omega
  rw [←d.done w m]
  exact path r (le_refl _)

theorem suffix_capacity [Fintype O] (d : Dialogue S O b r) :
    S.card≤Fintype.card O ^ r := by
  let code := fun w : Actual S => fun i : Fin r => d.send w.val i.val
  have inj : Function.Injective code := by
    intro x y same
    have eq := d.causal r _ x.property _ y.property (fun i l => congrFun same ⟨i,l⟩)
    rw [d.done _ x.property,d.done _ y.property] at eq
    apply Subtype.ext
    funext j
    apply (belongs _ _ _).mp
    rw [eq]
    exact (belongs _ _ _).mpr rfl
  have g := Fintype.card_le_of_injective _ inj
  unfold Actual at g
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using g

theorem static_failure (bad : Threat S b O) : Bad S b := by
  obtain ⟨live,r,⟨d⟩,h⟩ := bad
  exact ⟨live,d.root,r,suffix_fits d,h⟩

theorem choose_minor (sub : H⊆C) (fail : Threat H b O) :
    ∃ S⊆C, Minor S b O := by
  let K := C.powerset.filter fun T => Threat T b O
  have live : K.Nonempty := ⟨H,mem_filter.mpr ⟨mem_powerset.mpr sub,fail⟩⟩
  obtain ⟨L,h,least⟩ := exists_min_image K card live
  have m := mem_powerset.mp (mem_filter.mp h).1
  refine ⟨L,m,(mem_filter.mp h).2,?_⟩
  intro R below bad
  have inK : R∈K := mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans below.1 m),bad⟩
  exact (card_lt_card below).not_ge (least R inK)

theorem minor_private (h : Minor H b O) (w : Truth J) (m : w∈H) :
    1≤(fresh H w).card := by
  have stat := static_failure h.1
  have n := count_fresh stat m
  by_contra! miss
  apply h.2 _ (erase_ssubset m)
  obtain ⟨_,R,⟨d⟩,short⟩ := h.1
  exact ⟨erase_live stat _,R,⟨d.reduce (erase_subset _ _)⟩,by omega⟩

theorem inherited {w : Truth J} (sub : S⊆H) (m : w∈S) :
    fresh H w ⊆ fresh S w := by
  intro p k
  obtain ⟨a,c⟩ := (fresh_rule (sub m)).mp k
  exact (fresh_rule m).mpr ⟨a,fun _ f => c _ (sub f)⟩

/-- Retain one representative trajectory for every compatible target. -/
theorem recover {P : Process C X O} {q : Policy X J} (ok : EndB P b T q)
    (x : X) (time : t≤T) : Nonempty (Dialogue (cell P x t) O b (T-t)) := by
  have pick (w : Truth J) : ∃ y, w∈cell P x t → same P t x y ∧ P.goal y=w := by
    by_cases m : w∈cell P x t
    · obtain ⟨y,h,a⟩ := (mem_filter.mp m).2
      exact ⟨y,fun _ => ⟨h,a⟩⟩
    exact ⟨x,fun k => (m k).elim⟩
  choose y g using pick
  refine ⟨⟨q x t,fun w i => P.signal (y w) (t+i),fun w i => q (y w) (t+i),?_,?_,?_,?_⟩⟩
  · intro i u h v k a
    apply ok.causal
    intro j l
    by_cases before : j<t
    · exact ((g _ h).1 j before).symm.trans ((g _ k).1 j before)
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt before)] using a (j-t) (by omega)
  · intro u m
    exact (ok.causal t _ _ (g _ m).1).symm
  · intro u _ i a
    exact ok.speed _ _ (by omega)
  · intro u m
    rw [Nat.add_sub_of_le time,ok.done,(g _ m).2]

#print axioms suffix_fits
#print axioms suffix_capacity
#print axioms static_failure
#print axioms choose_minor
#print axioms minor_private
#print axioms inherited
#print axioms recover
end Reveal

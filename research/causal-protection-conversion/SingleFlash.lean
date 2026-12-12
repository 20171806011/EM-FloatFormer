import SafeOrders
namespace Reveal
open Finset
open scoped Classical
variable {O : Type} {U V : Supply} {s T d p r : ℕ} {tag : Fin d → O} {off : O}

def singleSign (x : Fin d) : Truth (Fin d) := fun j => decide (j≠x)
def singleBook (d : ℕ) : Book (Fin d) := univ.image singleSign

def flash (s : ℕ) (tag : Fin d → O) (off : O) :
    Process (singleBook d) (Fin d) O where
  goal := singleSign
  signal x t := if t=s then tag x else off
  inside x := mem_image.mpr ⟨x,mem_univ _,rfl⟩
  full w h := by obtain ⟨x,_,g⟩ := mem_image.mp h; exact ⟨x,g⟩

theorem flash_known (s : ℕ) (inj : Function.Injective tag) (off : O) :
    KnownAfter (flash s tag off) s (fun x => ideal (singleSign x)) := by
  intro t l x y h
  have g : x=y := inj (by simpa [flash] using h _ l)
  rw [g]

theorem goal_at_prefix {J X O : Type} {C : Book J} {P : Process C X O} {x y : X}
    (g : same P s x y) : P.goal y∈cell P x s :=
  mem_filter.mpr ⟨P.inside y,y,g,rfl⟩

theorem flash_full (wide : 2≤d) (x : Fin d) :
    width (cell (flash s tag off) x s)=d := by
  rw [←pending_size]
  have eq : pending (flash s tag off) x s=univ := by
    apply eq_univ_iff_forall.mpr
    intro j
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro m
    have g (y : Fin d) : singleSign y j=singleSign x j := by
      apply (mem_filter.mp m).2
      apply goal_at_prefix (P:=flash s tag off) (y:=y)
      intro t a
      simp [flash,ne_of_lt a]
    obtain ⟨y,diff⟩ : ∃ y : Fin d, j≠y := by
      by_cases q : j.val=0
      · exact ⟨⟨1,by omega⟩,by intro h;have := congrArg Fin.val h;simp_all⟩
      exact ⟨⟨0,by omega⟩,by intro h;exact q (congrArg Fin.val h)⟩
    have bad := (g j).trans (g y).symm
    simp [singleSign,diff] at bad
  rw [eq,card_univ,Fintype.card_fin]

theorem flash_obligation (wide : 2≤d) (le : s≤T)
    (ok : Limited (flash s tag off) V T 0) :
    V s+d≤V T := by
  let x : Fin d := ⟨0,by omega⟩
  have z := (schedule_floor ⟨_,(flash s tag off).inside x⟩ ok).2 x s le
  rw [flash_full wide] at z
  omega

def prelight (G : Finset (Fin d)) : Board (Fin d) := G.image (fun j => (j,true))

theorem prelight_card (G : Finset (Fin d)) : (prelight G).card=G.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

theorem prelight_miss (G : Finset (Fin d)) (x : Fin d) :
    dist (prelight G) (ideal (singleSign x))+G.card≤d+2 := by
  have sub : prelight G \ ideal (singleSign x)⊆{(x,true)} := by
    intro u m
    obtain ⟨n,h⟩ := mem_sdiff.mp m
    obtain ⟨j,_,rfl⟩ := mem_image.mp n
    by_cases e : j=x
    · simp [e]
    exact (h (by simp [belongs,singleSign,e])).elim
  have a := card_le_card sub
  rw [card_singleton] at a
  have g := accounting (prelight G) (ideal (singleSign x))
  rw [size,Fintype.card_fin,prelight_card] at g
  omega

theorem flash_hard (inj : Function.Injective tag) (off : O)
    (room : U s≤d) (bill : d+2≤U T) :
    Hard (flash s tag off) U T := by
  obtain ⟨G,_,n⟩ := exists_subset_card_eq
    (show U s≤(univ : Finset (Fin d)).card by simpa using room)
  let P := flash s tag off
  have k : KnownAfter P 0 (fun _ => prelight G) := fun _ _ _ _ _ => rfl
  have safe (x : Fin d) : (prelight G \ ideal (P.goal x)).card≤U s :=
    (card_le_card sdiff_subset).trans ((prelight_card G).trans n).le
  obtain ⟨one⟩ := stage (h:=U s) (empty_stage P U (U s)) k
    (by intro x;simp [dist,prelight_card,n]) safe
  have ok : Limited P U T (U s) := by
    apply target_stage (h:=U T-U s) one (flash_known s inj off)
    · intro x
      have g := prelight_miss G x
      rw [n] at g
      change dist (prelight G) (ideal (singleSign x))≤_
      omega
    rw [U.zero]
    omega
  obtain ⟨q,g,_⟩ := ok
  exact ⟨q,g⟩

#print axioms flash_known
#print axioms goal_at_prefix
#print axioms flash_full
#print axioms flash_obligation
#print axioms prelight_card
#print axioms prelight_miss
#print axioms flash_hard
end Reveal

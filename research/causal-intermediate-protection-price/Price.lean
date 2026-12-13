import Lower
namespace Guard
open Finset
variable {s e T h : ℕ}

def guess (s e h : ℕ) := min s (min h (e/2))

def fill (s e r : ℕ) (x : Bool) (g : Key) :=
  if g.1=x then r else if g.2 then min s (r+e+1) else min s (r+e)

def added (s e r : ℕ) := min (2*e+1) (2*(s-r))

theorem fill_bounds {r s : ℕ} (small : r≤s) (e : ℕ) (x : Bool) (g : Key) :
    r ≤ fill s e r x g ∧ fill s e r x g ≤ s := by
  unfold fill
  split
  · omega
  · split <;> omega

theorem fill_count {r s : ℕ} (small : r≤s) (e : ℕ) (x : Bool) :
    ∑ g, fill s e r x g=4*r+added s e r := by
  cases x <;> simp [Key,fill,added,Fintype.sum_prod_type] <;> omega

theorem upper (bound : threshold e s h≤T) :
    Can e T h (world s) := by
  let r := guess s e h
  have small : r≤s := min_le_left _ _
  have allow : r≤h := by unfold r guess;omega
  let a := field s (fun _ => r)
  let m := fun x => field s (fill s e r x)
  have init : a.card=4*r := by
    unfold a
    rw [field_size _ (fun _ => small)]
    simp [Key]
  have mid (x : Bool) : (m x).card=4*r+added s e r := by
    exact (field_size _ (fun g => (fill_bounds small e x g).2)).trans (fill_count small e x)
  have safe (g : Key) : (m g.1 \ target s g).card=r := by
    rw [show m g.1=field s (fill s e r g.1) from rfl]
    rw [field_cost _ _ (fill_bounds small e _ _).2]
    simp [fill]
  have final : both e≤T := by unfold threshold at bound;unfold both;omega
  apply stitch (f:=desired s) (a:=a) (m:=m)
  refine ⟨final,?_,?_,?_,?_,?_⟩
  · simp only [dist,empty_sdiff,card_empty,sdiff_empty,zero_add,init]
    unfold first r guess
    omega
  · intro x
    have sub : a⊆m x := by
      rintro ⟨j,b⟩ g
      have g0 := (field_mem _ _ _ _).mp g
      exact (field_mem _ _ _ _).mpr ⟨lt_of_lt_of_le g0.1 (fill_bounds small e _ _).1,g0.2⟩
    have rel := card_sdiff_add_card_eq_card sub
    rw [init,mid] at rel
    rw [dist,sdiff_eq_empty_iff_subset.mpr sub,card_empty]
    unfold added at rel
    unfold first both
    omega
  · intro g
    change dist (m g.1) (target s g)≤T-both e
    have geom := accounting (m g.1) (target s g)
    rw [mid,target_size,safe] at geom
    have fits : 4*r+added s e r=4*r+min (2*e+1) (2*(s-r)) := rfl
    rw [fits] at geom
    unfold threshold at bound
    unfold both
    have rdef : r=min s (min h (e/2)) := rfl
    omega
  · intro g
    exact (field_cost (fun _ => r) g small).le.trans allow
  · intro g
    exact (safe g).le.trans allow

theorem exact_price (pos : 0<s) :
    Can e T h (world s) ↔ max (4*s+2*e-2*min h (e/2)) (2*s+4*e+1)≤T :=
  ⟨necessary pos,upper⟩

theorem twelve (T h : ℕ) :
    Can 2 T h (world 3) ↔ (if h=0 then 16 else 15)≤T := by
  rw [exact_price (by decide : 0<3)]
  split <;> omega

theorem twelve_endpoint (T : ℕ) :
    (∃ P, Works 2 T (world 3) P) ↔ 15≤T := by
  constructor
  · rintro ⟨P,ok⟩
    exact final_floor (by decide) ok
  · intro h
    obtain ⟨P,ok,_⟩ := (twelve T 1).mpr h
    exact ⟨P,ok⟩

theorem scaling (T h k : ℕ) :
    Can (2*k) T h (world (3*k+1)) ↔ 16*k+4-2*min h k ≤ T := by
  rw [exact_price (by omega : 0<3*k+1)]
  omega

theorem count_harm {J : Type} [Fintype J] [DecidableEq J] (v : Truth J) (q : Board J) :
    (q \ ideal v).card=(univ.filter fun j => (j,!(v j))∈q).card := by
  let loc := fun j => (j,!(v j))
  have inj : Function.Injective loc := fun _ _ h => congrArg Prod.fst h
  have eq : q \ ideal v=(univ.filter fun j => loc j∈q).image loc := by
    ext ⟨j,b⟩
    simp only [mem_sdiff,belongs,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨m,diff⟩
      have same : loc j=(j,b) := by
        unfold loc
        cases a : v j <;> cases b <;> simp_all
      exact ⟨j,same.symm ▸ m,same⟩
    · rintro ⟨x,g,eq⟩
      have a : x=j := congrArg Prod.fst eq
      subst x
      have b0 : (!(v j))=b := congrArg Prod.snd eq
      exact ⟨eq ▸ g,by rw [← b0];simp⟩
  rw [eq,card_image_of_injective _ inj]

theorem endpoint_price (pos : 0<s) :
    (∃ P, Works e T (world s) P) ↔
    max (4*s+2*e-2*(e/2)) (2*s+4*e+1)≤T := by
  have eq : (∃ P, Works e T (world s) P) ↔ Can e T (4*s) (world s) := by
    constructor
    · rintro ⟨P,ok⟩
      refine ⟨P,ok,?_⟩
      intro z u _ t _
      rw [count_harm]
      apply le_trans (card_filter_le _ _)
      simp [Item,Key]
    · rintro ⟨P,ok,_⟩
      exact ⟨P,ok⟩
  rw [eq,exact_price pos]
  omega

#print axioms fill_bounds
#print axioms fill_count
#print axioms upper
#print axioms exact_price
#print axioms twelve
#print axioms twelve_endpoint
#print axioms scaling
#print axioms count_harm
#print axioms endpoint_price
end Guard

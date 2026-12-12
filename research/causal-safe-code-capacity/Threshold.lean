import Deal
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

theorem load (a b c : Truth J) (q : Board J) :
    q.card≤(fixed a b c).card+(q \ ideal a).card+(q \ ideal b).card+(q \ ideal c).card := by
  have inc : q ⊆ (fixed a b c) ∪ (q \ ideal a) ∪ (q \ ideal b) ∪ (q \ ideal c) := by
    intro p h
    simp only [fixed,mem_union,mem_inter,mem_sdiff]
    grind
  have r := card_le_card inc
  have x := card_union_le (fixed a b c) (q \ ideal a)
  have y := card_union_le (fixed a b c ∪ (q \ ideal a)) (q \ ideal b)
  have z := card_union_le (fixed a b c ∪ (q \ ideal a) ∪ (q \ ideal b)) (q \ ideal c)
  omega

variable {C : Book J} {a b c : Truth J} {T h : ℕ}

/-- The early board can be arbitrary, including both bits on a job. -/
theorem delay_lower (ha : a∈C) (hb : b∈C) (hc : c∈C)
    (ok : Feasible (hint C (trio a b c)) T h) :
    Fintype.card J+moves a b c≤T+h := by
  obtain ⟨Q,works,safe⟩ := ok
  let x : Actual C := ⟨a,ha⟩
  let q := Q x (Fintype.card J)
  have full := write_floor works x
  have per (w : Truth J) (m : w∈C) (t : w∈trio a b c) :
      (q \ ideal w).card≤h ∧
      2*Fintype.card J+2*(q \ ideal w).card≤T+q.card := by
    let y : Actual C := ⟨w,m⟩
    have agree : q=Q y (Fintype.card J) :=
      works.causal _ _ _ (alike (show x.val∈trio a b c by simp [x,trio]) t)
    have bound := safe y _ full
    have late := residual works y _ full
    rw [← agree] at bound late
    change dist q (ideal w)≤T-Fintype.card J at late
    have geom := accounting q (ideal w)
    rw [size] at geom
    exact ⟨bound,by omega⟩
  have l := per a ha (by simp [trio])
  have m := per b hb (by simp [trio])
  have n := per c hc (by simp [trio])
  have count := load a b c q
  have eq := fixed_size a b c
  omega

theorem strict_price (ha : a∈C) (hb : b∈C) (hc : c∈C) :
    Feasible (hint C (trio a b c)) T 0 ↔ Fintype.card J+moves a b c≤T := by
  constructor
  · exact fun ok => delay_lower ha hb hc ok
  · exact fun ok => sufficient_delay (plain ok) C

theorem one_price (ha : a∈C) (hb : b∈C) (hc : c∈C)
    (x0 : ¬Between b c a) (y0 : ¬Between a c b) (z0 : ¬Between a b c) :
    Feasible (hint C (trio a b c)) T 1 ↔ Fintype.card J+moves a b c≤T+1 := by
  constructor
  · exact delay_lower ha hb hc
  · intro ok
    obtain ⟨q,good⟩ := gamble x0 y0 z0 ok
    exact sufficient_delay good C

theorem one_to_triple (ok : OneEnough C) : Triple C := by
  intro a ha b hb c hc
  by_contra! no
  let n := Fintype.card J+moves a b c
  have positive : 0<n := by
    obtain ⟨q,x,y,_⟩ := first_deal no.2.2 no.2.1 no.1
    unfold n
    omega
  have cheap : Feasible (hint C (trio a b c)) (n-1) 1 :=
    (one_price ha hb hc no.2.2 no.2.1 no.1).mpr (by unfold n at *;omega)
  have wrong : n≤n-1 := (strict_price ha hb hc).mp (ok _ _ _ _ cheap)
  omega

theorem characterization : Universal C ↔ Triple C :=
  ⟨fun u => one_to_triple (universal_to_one u),fun t => span_to_universal (diameter t)⟩

theorem one_test : Universal C ↔ OneEnough C :=
  ⟨universal_to_one,fun u => characterization.mpr (one_to_triple u)⟩

theorem any_support : Triple C ↔ Spanned C :=
  ⟨diameter,fun s => characterization.mp (span_to_universal s)⟩

#print axioms load
#print axioms delay_lower
#print axioms strict_price
#print axioms one_price
#print axioms one_to_triple
#print axioms characterization
#print axioms one_test
#print axioms any_support
end Reveal

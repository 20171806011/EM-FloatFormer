import CarryHeavy

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M T : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {ε : ℝ} {q : T → Law I} {c : I → ℝ} {S : T → Finset I}
variable {z : I} {V : Finset I}

/-- The last threshold is forced by the budget. Every heavy atom
forces its own threshold by the error guarantee. -/
theorem prescribed_lower [Nonempty T] (o : StrictMono c) (last : ∀ x, x ≤ z)
    (w : ∀ i, i ∈ V ↔ i = z ∨ ∃ t, i ∈ S t)
    (a : ∀ t, Heavy (q t) (S t) ε)
    (g : LateReader q (fun _ => c) (fun _ => 0)
      (fun t r => tv (⟨r,q t⟩ : Pair I) ≤ ε) M) : V.card ≤ Fintype.card M := by
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  obtain ⟨F,G,r⟩ := g
  obtain ⟨h,u⟩ := threshold_names F (q t₀)
  have k : V ⊆ univ.image h := by
    intro i v
    rcases (w i).mp v with eq | ⟨t,j⟩
    · subst i
      obtain ⟨m,l⟩ := positive_member (F z)
      exact mem_image.mpr ⟨m,mem_univ _,le_antisymm (last _) (u _ _ l).1⟩
    · obtain ⟨m,e⟩ := heavy_named o u (r t).1 (r t).2 ((a t).1 i j)
      exact mem_image.mpr ⟨m,mem_univ _,e⟩
  exact (card_le_card k).trans (card_image_le.trans_eq card_univ)

theorem prescribed_upper (o : Monotone c) (last : ∀ x, x ≤ z)
    (w : ∀ i, i ∈ V ↔ i = z ∨ ∃ t, i ∈ S t)
    (a : ∀ t, Heavy (q t) (S t) ε)
    (k : V.card ≤ Fintype.card M) :
    ∃ (f : I → M) (d : M → I),
      Safe c 0 (pureLaw ∘ f) (pureLaw ∘ d) ∧
      ∀ t, tv (⟨outputLaw (q t) (pureLaw ∘ f) (pureLaw ∘ d),q t⟩ : Pair I) ≤ ε := by
  rw [← Fintype.card_coe] at k
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le k
  let pos : V := ⟨z,(w z).mpr (Or.inl rfl)⟩
  let f : I → M := fun x => if h : x ∈ V then e ⟨x,h⟩ else e pos
  let d := Function.extend e (fun x : V => x.1) (fun _ => z)
  have det (j : V) : d (e j) = j.1 := e.injective.extend_apply _ _ j
  have fix (i : I) (h : i ∈ V) : d (f i) = i := by simp [f,h,det]
  refine ⟨f,d,?_,fun t => collapse_tv (a t) f d fun i h =>
    fix i ((w i).mpr (Or.inr ⟨t,h⟩))⟩
  intro i m j l y
  have v := (pure_pos (f i) m).mp l
  have b := (pure_pos (d m) j).mp y
  rw [← b,← v,add_zero]
  apply o
  by_cases k : i ∈ V
  · exact (fix i k).symm.le
  · simpa [f,k,det,pos] using last i

theorem prescribed_price [Nonempty T] (o : StrictMono c) (last : ∀ x, x ≤ z)
    (w : ∀ i, i ∈ V ↔ i = z ∨ ∃ t, i ∈ S t)
    (a : ∀ t, Heavy (q t) (S t) ε) :
    LateReader q (fun _ => c) (fun _ => 0)
      (fun t r => tv (⟨r,q t⟩ : Pair I) ≤ ε) M ↔ V.card ≤ Fintype.card M := by
  refine ⟨prescribed_lower o last w a,fun k => ?_⟩
  obtain ⟨f,d,g,t⟩ := prescribed_upper o.monotone last w a k
  exact ⟨pureLaw ∘ f,fun _ => pureLaw ∘ d,fun i => ⟨g,t i⟩⟩

theorem local_price {q : Law I} {x : I} (o : StrictMono c) (last : ∀ i, i ≤ z)
    (w : x ≠ z) (a : Heavy q {x} ε) :
    Feasible q c 0 (fun r => tv (⟨r,q⟩ : Pair I) ≤ ε) M ↔ 2 ≤ Fintype.card M := by
  have v : ∀ i, i ∈ ({x,z} : Finset I) ↔ i = z ∨ ∃ _ : Unit, i ∈ ({x} : Finset I) := by
    intro i
    simp [or_comm]
  have l := prescribed_price (q := fun _ : Unit => q) (M := M)
    (S := fun _ => {x}) o last v (fun _ => a)
  rw [card_pair w] at l
  constructor
  · rintro ⟨F,G,s,k⟩
    exact l.mp ⟨F,fun _ => G,fun _ => ⟨s,k⟩⟩
  · intro k
    obtain ⟨F,G,r⟩ := l.mpr k
    exact ⟨F,G (),r ()⟩

/-- Every task costs exactly two names separately. With the public
announcement postponed to after writing, every old name is necessary.
The tolerance is any fixed real in (0,1). -/
theorem delayed_price (o : StrictMono c) (last : ∀ i, i ≤ z)
    (some : ∃ x, x ≠ z) (a : 0 < ε) (b : ε < 1) :
    ∃ q : {x : I // x ≠ z} → Law I, (∀ t i, 0 < (q t).p i) ∧
      ∀ (M : Type) [Fintype M],
        (∀ t, Feasible (q t) c 0 (fun r => tv (⟨r,q t⟩ : Pair I) ≤ ε) M ↔
          2 ≤ Fintype.card M) ∧
        (LateReader q (fun _ => c) (fun _ => 0)
          (fun t r => tv (⟨r,q t⟩ : Pair I) ≤ ε) M ↔ Fintype.card I ≤ Fintype.card M) := by
  let T := {x : I // x ≠ z}
  obtain ⟨x,w⟩ := some
  have _ : Nonempty T := ⟨⟨x,w⟩⟩
  have ok (t : T) := make_heavy (S := {t.1}) a (by simpa using b) (singleton_nonempty t.1)
  choose q r k using ok
  refine ⟨q,r,fun M _ => ⟨fun t => local_price o last t.2 (k t),?_⟩⟩
  have g : ∀ i, i ∈ (univ : Finset I) ↔ i = z ∨ ∃ t : T, i ∈ ({t.1} : Finset I) := by
    intro i
    refine ⟨fun _ => ?_,fun _ => mem_univ _⟩
    by_cases v : i = z
    · exact Or.inl v
    · exact Or.inr ⟨⟨i,v⟩,mem_singleton_self _⟩
  rw [← card_univ]
  exact prescribed_price o last g k

end Carry

#print axioms Carry.prescribed_lower
#print axioms Carry.prescribed_upper
#print axioms Carry.prescribed_price
#print axioms Carry.local_price
#print axioms Carry.delayed_price

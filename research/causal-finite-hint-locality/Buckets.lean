import Calendar
namespace Reveal
open Finset
variable {J O : Type} [Fintype O] {S : Book J}
variable {b r h m n q a : ℕ}
open scoped Classical

/-- Reserve whole buckets for the first class. Rounding that class up
costs at most q-1 labels; all leftovers are available to the other class. -/
theorem reserve (pos : 0<q) (room : m+n+(q-1)≤a*q) :
    ∃ z, z≤a ∧ m≤z*q ∧ n≤(a-z)*q := by
  let z := (m+(q-1))/q
  have k := Nat.div_add_mod (m+(q-1)) q
  have lo := Nat.mod_lt (m+(q-1)) pos
  have enough : n+z*q≤a*q := by
    change n+(m+(q-1))/q*q≤a*q
    rw [Nat.mul_comm _ q]
    omega
  have le : z≤a := by
    by_contra! no
    have lt := Nat.mul_lt_mul_of_pos_right no pos
    omega
  refine ⟨z,le,?_,?_⟩
  · unfold z
    rw [Nat.mul_comm _ q]
    omega
  rw [Nat.sub_mul]
  omega

theorem pool (fallback : O) (heads : Finset (Fin h → O))
    (room : S.card≤heads.card*Fintype.card O) :
    ∃ code : Truth J → Label O h, Names S code ∧ ∀ w∈S, (code w).1∈heads := by
  let seats := heads ×ˢ (univ : Finset O)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Actual S)≤Fintype.card (↥seats) by
      unfold Actual seats
      rwa [Fintype.card_coe,Fintype.card_coe,card_product,card_univ])
  let g := fun w : Actual S => (e w).val
  let f := Function.extend (@Subtype.val _ (fun w => w∈S)) g
    (fun _ => ((fun _ => fallback),fallback))
  have key (w : Truth J) (m : w∈S) : f w=(e ⟨w,m⟩).val :=
    Subtype.val_injective.extend_apply _ _ (⟨w,m⟩ : Actual S)
  refine ⟨f,?_,?_⟩
  · intro x hx y hy same
    rw [key x hx,key y hy] at same
    exact congrArg Subtype.val (e.injective (Subtype.ext same))
  intro w m
  rw [key _ m]
  exact (mem_product.mp (e ⟨w,m⟩).property).1

theorem homogeneous (fallback : O) (j : J)
    (room : S.card+(Fintype.card O-1)≤Fintype.card O ^ (h+1)) :
    ∃ code : Truth J → Label O h, Names S code ∧
      ∀ x∈S, ∀ y∈S, (code x).1=(code y).1 → x j=y j := by
  let A := S.filter (fun w => w j=true)
  let B := S \ A
  have cut : A⊆S := filter_subset _ _
  have count := card_sdiff_add_card_eq_card cut
  have pos : 0<Fintype.card O := Fintype.card_pos_iff.mpr ⟨fallback⟩
  have both : A.card+B.card+(Fintype.card O-1)≤Fintype.card (Fin h → O)*Fintype.card O := by
    rw [Fintype.card_fun,Fintype.card_fin,←pow_succ]
    unfold B;omega
  obtain ⟨z,g,ra,rb⟩ := reserve pos both
  obtain ⟨U,sub,u⟩ := exists_subset_card_eq
    (show z≤(univ : Finset (Fin h → O)).card by rw [card_univ];exact g)
  let V := (univ : Finset (Fin h → O)) \ U
  obtain ⟨f,fi,fu⟩ := pool (S:=A) fallback U (by rwa [u])
  obtain ⟨w,wi,wv⟩ := pool (S:=B) fallback V (by
    unfold V
    rwa [card_sdiff_of_subset sub,card_univ,u])
  let code := fun x : Truth J => if x j then f x else w x
  have tag (x : Truth J) (m : x∈S) : (code x).1∈U ↔ x j=true := by
    by_cases t : x j=true
    · simp [code,t,fu x (mem_filter.mpr ⟨m,t⟩)]
    have r : x∈B := mem_sdiff.mpr ⟨m,fun hit => t (mem_filter.mp hit).2⟩
    simp [code,t,(mem_sdiff.mp (wv _ r)).2]
  have same (x : Truth J) (m : x∈S) (y : Truth J) (n : y∈S)
      (eq : (code x).1=(code y).1) : x j=y j := by
    have p : x j=true ↔ y j=true := by rw [←tag _ m,←tag _ n,eq]
    exact Bool.eq_iff_iff.mpr p
  refine ⟨code,?_,same⟩
  intro x m y n eq
  have e := same _ m _ n (congrArg Prod.fst eq)
  by_cases t : y j=true
  · exact fi _ (mem_filter.mpr ⟨m,e.trans t⟩) _ (mem_filter.mpr ⟨n,t⟩)
      (by simpa [code,e,t] using eq)
  have no (a : Truth J) (k : a∈S) (a0 : a j=y j) : a∈B :=
    mem_sdiff.mpr ⟨k,fun v => t (a0.symm.trans (mem_filter.mp v).2)⟩
  exact wi _ (no x m e) _ (no y n rfl) (by simpa [code,e,t] using eq)

variable [Fintype J] [DecidableEq J]
theorem save_flip (fallback : O) (pos : 0<b) (early : 1≤h) (time : h<r)
    (live : S.Nonempty) (room : S.card+(Fintype.card O-1)≤Fintype.card O ^ (h+1))
    (short : b*r<width S) {Q : Board J} (small : Q.card<Fintype.card J)
    (fit : Fits S Q (b*(r-h)+1)) : Threat S b O := by
  obtain ⟨j,empty⟩ := unused_row small
  obtain ⟨f,g,same⟩ := homogeneous fallback j room
  refine ⟨live,r,staged g early time Q (fun w => insert (j,w j) Q) ?_ ?_ ?_,short⟩
  · intro x m y n e
    rw [same _ m _ n e]
  · exact fun w _ => (one_correct empty w).1.trans pos
  intro w m
  have k := fit _ m
  have a := (one_correct empty w).2
  omega

#print axioms reserve
#print axioms pool
#print axioms homogeneous
#print axioms save_flip
end Reveal

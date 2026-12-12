import WriteClean
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {k R L : ℕ} {M : Calendar k} {u : Routes k}
variable {p : Choice (World k) (Gate k)}

def guessed (x : World k) : Truth (Wire k)
  | .inl i => x.1 i
  | .inr _ => true

theorem guessed_error (x : World k) : (diff (guessed x) (word x)).card≤1 := by
  have sub : diff (guessed x) (word x)⊆{Sum.inr x.2} := by
    intro j m
    have h := (in_diff _ _ _).mp m
    cases j with
    | inl j => exact (h rfl).elim
    | inr z =>
      by_contra no
      have ne : z≠x.2 := fun e => no (mem_singleton.mpr (congrArg Sum.inr e))
      simp [guessed,word,ne] at h
  simpa using card_le_card sub

theorem guessed_distance (x : World k) :
    dist (segment x k) (ideal (guessed x))≤4 := by
  have h := accounting (segment x k) (ideal (guessed x))
  have sub : segment x k ⊆ ideal (guessed x) := segment_sub _ _ (fun _ _ => rfl)
  rw [segment_size,size,wire_count,sdiff_eq_empty_iff_subset.mpr sub,card_empty] at h
  omega

theorem plan_repair (M : Calendar k) (u : Routes k)
    (long : 3≤M.length) (pos : 1≤L) :
    Limited (stream M u true) (flatSupply 1) (deadline M) L := by
  let P := stream M u true
  have seen : KnownAfter P k (fun x => ideal (guessed x)) := by
    intro t g x y h
    apply congrArg ideal
    funext j
    cases j with
    | inl j => exact congrFun (address_seen h g.le) j
    | inr _ => rfl
  have safe (x : World k) : (ideal (guessed x) \ ideal (P.goal x)).card≤L := by
    rw [missed]
    exact (guessed_error x).trans pos
  obtain ⟨q⟩ := stage (header_built M u true L) seen guessed_distance safe
  apply target_stage (s:=close M+1) (h:=2) q
  · intro t g x y h
    have a := close_time M
    have eq : x=y := Prod.ext (address_seen h (by omega))
      (Prod.ext (late_first h (by omega)) (second h g))
    rw [eq]
  · intro x
    change dist (ideal (guessed x)) (ideal (word x))≤2
    rw [doubled]
    have g := guessed_error x
    omega
  simp only [flatSupply,one_mul,deadline,close];omega

theorem short_forces_clean (ok : Deploy M R L p) (small : M.length≤2) :
    Deploy M R 0 p := by
  obtain ⟨legal,q,finish,_⟩ := ok
  refine ⟨legal,q,finish,?_⟩
  intro x t le
  have a := timed_travel finish x (Nat.zero_le t) le
  simp only [finish.init,dist,empty_sdiff,sdiff_empty,card_empty,flatSupply,
    one_mul,zero_add,Nat.add_zero] at a
  have b := remaining finish x le
  simp only [flatSupply,one_mul,deadline,close] at b
  have h := accounting (q x t) (ideal ((induced (apparatus M) p).goal x))
  rw [size,wire_count] at h
  omega

theorem loosen (ok : Deploy M R 0 p) (L : ℕ) : Deploy M R L p := by
  obtain ⟨legal,q,finish,safe⟩ := ok
  exact ⟨legal,q,finish,fun x t le => (safe x t le).trans (Nat.zero_le _)⟩

def idle (k : ℕ) : Route k := fun _ => none

theorem idle_cost (M : Calendar k) : gates M (idle k)=0 := by
  simp [gates,idle,charge]

theorem repair_achieved (time : 3≤M.length) (pos : 1≤L) (room : k+2≤R) :
    FixedRead M R L := by
  refine ⟨plan M (fun _ => idle k) true,constant_plan _ _ _,
    plan_legal ?_ ?_,plan_repair _ _ time pos⟩
  · simp [selectable,idle]
  simp [idle_cost,room]

#print axioms guessed_error
#print axioms guessed_distance
#print axioms plan_repair
#print axioms short_forces_clean
#print axioms loosen
#print axioms idle_cost
#print axioms repair_achieved
end Reveal.Acquire

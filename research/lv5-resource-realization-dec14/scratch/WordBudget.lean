import Cut
namespace ScratchComposition
set_option maxHeartbeats 3000000

theorem to_word_count (n s W spare : Nat) (hs : spare<W)
    (h : n*W≤s*W+spare) : n≤s := by
  apply Classical.byContradiction
  intro hbad
  have hm := Nat.mul_le_mul_right W (show s+1≤n by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm
  omega

theorem pow_inj_order {a b : Nat} (h : 2^a≤2^b) : a≤b := by
  apply Classical.byContradiction
  intro hn
  have ht : 2^b < 2^a := Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.not_lt_of_ge h ht

theorem scratch_factor (d b S L : Nat) :
    min (2^(S*(d+b))) (2^(d*L)) ≤
      2^(d*(min S L)+S*b) := by
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) (by omega : d*(min S L)+S*b ≤ d*(min S L)+S*b))
  by_cases h : S≤L
  · have h1 : min S L = S := Nat.min_eq_left h
    rw [h1,show d*S+S*b=S*(d+b) by rw [Nat.mul_add,Nat.mul_comm d S]]
    exact Nat.min_le_left _ _
  · have h1 : min S L = L := Nat.min_eq_right (by omega)
    rw [h1]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.pow_le_pow_right (by decide) (by omega))

def modes (d b S : Nat) (L : List Nat) : Nat :=
    times (L.map (fun l => min (2^(S*(d+b))) (2^(d*l))))

def totalPayload (S : Nat) (L : List Nat) := sumNat L (min S)

theorem peak_product (d b S : Nat) (L : List Nat) :
    modes d b S L ≤
      2^(d*(totalPayload S L)+L.length*S*b) := by
  induction L with
  | nil => simp [modes,totalPayload,times,sumNat]
  | cons l L ih =>
    change min (2^(S*(d+b))) (2^(d*l)) * (modes d b S L) ≤
      2^(d*(totalPayload S (l::L)) + (l::L).length*S*b)
    have h := Nat.mul_le_mul (scratch_factor d b S l) ih
    rw [←Nat.pow_add] at h
    have hassoc : d*(min S l)+S*b+(d*(totalPayload S L)+L.length*S*b) =
        d*(totalPayload S (l::L))+(l::L).length*S*b := by
      simp only [totalPayload,sumNat,Nat.mul_add,List.length_cons,Nat.add_mul,Nat.succ_mul]
      omega
    rwa [hassoc] at h

theorem hard_observation_round (N P B d b : Nat) (hspare : P*b<d)
    (hc : 2^(d*N)≤2^(P*(d+b))*2^(d*B)) : N≤P+B := by
  rw [←Nat.pow_add] at hc
  have h := pow_inj_order hc
  apply to_word_count N (P+B) d (P*b) hspare
  simp only [Nat.mul_add,Nat.add_mul] at h ⊢
  rw [Nat.mul_comm N d,Nat.mul_comm B d]
  omega

theorem global_scratch_round (N P S d b : Nat) (L : List Nat)
    (hspare : (P+L.length*S)*b<d)
    (hc : 2^(d*N)≤2^(P*(d+b))*(modes d b S L)) :
    N≤P+totalPayload S L := by
  have hp := Nat.mul_le_mul_left (2^(P*(d+b))) (peak_product d b S L)
  have hc' := Nat.le_trans hc hp
  rw [←Nat.pow_add] at hc'
  have h := pow_inj_order hc'
  apply to_word_count N (P+totalPayload S L) d ((P+L.length*S)*b) hspare
  simp only [Nat.mul_add,Nat.add_mul] at h ⊢
  rw [Nat.mul_comm N d,Nat.mul_comm (totalPayload S L) d]
  omega

theorem exact_round_necessary (N P S B d b : Nat) (L : List Nat)
    (hspare : (P+L.length*S)*b<d)
    (hc : 2^(d*N)≤2^(P*(d+b))*min (2^(d*B)) (modes d b S L)) :
    N≤P+min B (totalPayload S L) := by
  have h1 := Nat.le_trans hc (Nat.mul_le_mul_left (2^(P*(d+b))) (Nat.min_le_left _ _))
  have h2 := Nat.le_trans hc (Nat.mul_le_mul_left (2^(P*(d+b))) (Nat.min_le_right _ _))
  have hb := Nat.mul_le_mul_right b (show P≤P+L.length*S by omega)
  have ht := hard_observation_round N P B d b (by omega) h1
  have hs := global_scratch_round N P S d b L hspare h2
  omega

/-- All scenario, phase and plan choices fit explicitly in the counted
    label alphabet of s positive-width scratch words. -/
theorem place_control (C S K d b : Nat)
    (hC : C≤2^b) (hs : 1≤S) (hk : K≤S) :
    C*2^(d*K) ≤ 2^(S*(d+b)) := by
  have h2 := Nat.mul_le_mul_left d hk
  have h3 := Nat.mul_le_mul_right b hs
  rw [Nat.one_mul] at h3
  have hM := Nat.mul_le_mul_right (2^(d*K)) hC
  rw [←Nat.pow_add] at hM
  apply Nat.le_trans hM
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_add,Nat.mul_comm S d]
  omega


def fitsAllocation : List Nat → List Nat → Prop
  | [], [] => True
  | c::cs, a::as' => a≤c ∧ fitsAllocation cs as'
  | _, _ => False

theorem integer_allocation (c : List Nat) (k : Nat) (h : k≤sumNat c id) :
    ∃ a, fitsAllocation c a ∧ sumNat a id=k := by
  induction c generalizing k with
  | nil =>
    change k≤0 at h
    have ht : k=0 := by omega
    exact ⟨[],trivial,ht.symm⟩
  | cons c cs ih =>
    let u := min c k
    have h0 : u≤c := Nat.min_le_left _ _
    have h1 : u≤k := Nat.min_le_right _ _
    have hr : k-u≤sumNat cs id := by
      change k≤c+sumNat cs id at h
      unfold u
      omega
    obtain ⟨a,hfit,hk⟩ := ih (k-u) hr
    refine ⟨u::a,⟨h0,hfit⟩,?_⟩
    change u+sumNat a id=k
    omega

theorem choose_reads (N P S B : Nat) (L : List Nat)
    (h : N≤P+min B (totalPayload S L)) :
    ∃ a, fitsAllocation (L.map (min S)) a ∧ sumNat a id=N-P ∧ sumNat a id≤B := by
  have hm : sumNat (L.map (min S)) id = totalPayload S L := by
    clear h
    induction L with
    | nil => rfl
    | cons x xs ih =>
      change min S x+sumNat (xs.map (min S)) id=min S x+totalPayload S xs
      rw [ih]
  have ht : N-P≤sumNat (L.map (min S)) id := by rw [hm]; omega
  obtain ⟨a,ha,hk⟩ := integer_allocation (L.map (min S)) (N-P) ht
  exact ⟨a,ha,hk,by omega⟩

end ScratchComposition

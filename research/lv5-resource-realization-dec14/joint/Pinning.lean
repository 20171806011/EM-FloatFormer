import Tape
/- Weighted subset staircase, all simultaneous questions, and the dual
   side-test obstruction for a noncertified joint task. -/
namespace Tape
set_option maxHeartbeats 1600000
variable {I : Type}

def cost (c x : Fee I) (s : List I) := bill (fun i => c i * x i) s

/-- Low value first, so each suffix is a high-price prefix. -/
def stairs (c : Fee I) (b : Int) : List I → Stair I
  | [] => []
  | i::s => (i::s,c i-b)::stairs c (c i) s

def rises (c : Fee I) (b : Int) : List I → Prop
  | [] => True
  | i::s => b ≤ c i ∧ rises c (c i) s

theorem stair_tags (c : Fee I) (b : Int) (s : List I) (hn : s.Nodup)
    (ho : rises c b s) : ∀ x ∈ stairs c b s, x.1.Nodup ∧ 0 ≤ x.2 := by
  induction s generalizing b with
  | nil => simp [stairs]
  | cons i s ih =>
    rw [stairs]
    intro x hx
    rw [rises] at ho
    rcases List.mem_cons.mp hx with h|h
    · subst x;exact ⟨hn,Int.sub_nonneg_of_le ho.1⟩
    · exact ih _ (List.nodup_cons.mp hn).2 ho.2 x h

theorem stairs_exact (c w : Fee I) (b : Int) (s : List I) :
    area (bill w) (stairs c b s) = cost c w s - b * bill w s := by
  induction s generalizing b with
  | nil => simp [area,stairs,cost,bill]
  | cons i s ih =>
    rw [stairs,area,ih,bill_cons]
    unfold cost
    rw [bill_cons]
    grind

theorem all_weighted_tests {all : List I} {a : View I} {vs : List (Fee I)}
    (h : Chain all a (fun _ => 0) vs) (c : Fee I) (s : List I) (hn : s.Nodup)
    (ho : rises c 0 s) (g : Int) (hg : area a (stairs c 0 s) ≤ g) :
    cost c (charge vs) s ≤ g := by
  have hh := support h _ (stair_tags c 0 s hn ho)
  rw [stairs_exact,Int.zero_mul,Int.sub_zero] at hh
  exact Int.le_trans hh hg

theorem complement (c m : Fee I) (L : Int) (s : List I) :
    cost c m s + cost (fun i => L-c i) m s = L * bill m s := by
  induction s with
  | nil => simp [bill,cost]
  | cons i s ih =>
    unfold cost at *
    rw [bill_cons,bill_cons,bill_cons]
    grind

theorem complementary_budget (c m u : Fee I) (L : Int) (s : List I)
    (hc : ∀ i, c i ≤ L) (hm : ∀ i, m i ≤ u i) :
    cost (fun i => L-c i) m s ≤ cost (fun i => L-c i) u s := by
  apply bill_mono
  intro i
  exact Int.mul_le_mul_of_nonneg_left (hm i) (by exact Int.sub_nonneg_of_le (hc i))

/-- If all pinned individual late errors are met by a raw schedule,
    the joint task must violate its proposed error threshold. -/
theorem pinned_gap (c m u : Fee I) (L budget err : Int) (s : List I)
    (hp : 0 ≤ L) (hc : ∀ i, c i ≤ L) (hb : budget ≤ bill m s)
    (hm : ∀ i, m i ≤ u i)
    (hg : err + cost (fun i => L-c i) u s < L*budget) :
    err < cost c m s := by
  have h1 := complement c m L s
  have h2 := complementary_budget c m u L s hc hm
  have h3 := Int.mul_le_mul_of_nonneg_left hb hp
  omega

theorem pinned_limit (c h : Fee I) (L err : Int) (s : List I) :
    err < cost c h s ↔ err + cost (fun i => L-c i) h s < L * bill h s := by
  have := complement c h L s
  omega

end Tape

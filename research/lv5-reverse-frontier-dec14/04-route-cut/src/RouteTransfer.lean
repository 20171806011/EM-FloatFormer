import RouteCliff

/-! The two optimized prices identify the whole register curve at the specified
interface. A directed pair separates that curve at an unchanged neutral value.
-/
noncomputable section
namespace Route

def frontier (A B : ℝ) (M : Menu) (k : ℕ) :=
  B*M.neutral +
    match k with
    | 0 => 0
    | 1 => 0
    | 2 => max A (B*delta M)
    | 3 => max A (B*delta M) + min A (B*delta M)/2
    | _ => A + B*delta M

theorem prices_determine (A B : ℝ) (M N : Menu) (hb : B ≠ 0) :
    (∀ k : ℕ, 1 ≤ k → frontier A B M k = frontier A B N k) ↔
      M.neutral = N.neutral ∧ delta M = delta N := by
  constructor
  · intro he
    have e1 := he 1 (by decide)
    have e4 := he 4 (by decide)
    simp only [frontier,add_zero] at e1 e4
    refine ⟨mul_left_cancel₀ hb e1,?_⟩
    apply mul_left_cancel₀ hb
    linarith only [e1,e4]
  · rintro ⟨h0,h1⟩ k _
    unfold frontier
    rw [h0,h1]

def right (s t : ℝ) : Port :=
  ⟨(201*s - 33*t)/256, (-9*s - 159*t)/256⟩
def reflect (p : Port) : Port := ⟨p.v,p.u⟩
def mono : Menu := ⟨3/4,117/128,21/32,by norm_num⟩
def duo : Menu := ⟨3/4,117/128,117/128,by norm_num⟩

theorem directed_caps (s t : ℝ) (hs : |s|≤1) (ht : |t|≤1) :
    Allowed mono (right s t) ∧ Allowed duo (right s t) ∧
      Allowed duo (reflect (right s t)) := by
  obtain ⟨a,b⟩ := abs_le.mp hs
  obtain ⟨c,d⟩ := abs_le.mp ht
  unfold Allowed mono duo right reflect
  dsimp
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith

theorem directed_exact :
    (right 1 (-1)).u = mono.hi ∧ (right (-1) (-1)).v = mono.lo ∧
    (right 1 (-1)).u + (right 1 (-1)).v = 2*mono.neutral ∧
    (right 1 (-1)).u = duo.hi ∧ (reflect (right 1 (-1))).v = duo.lo ∧
    (right 1 (-1)).u + (right 1 (-1)).v = 2*duo.neutral := by
  norm_num [mono,duo,right,reflect]

theorem directed_prices :
    mono.neutral = duo.neutral ∧ delta mono = 9/256 ∧ delta duo = 21/128 ∧
    (217/1024)*delta mono < 7/512 ∧ (7/512) < (217/1024)*delta duo := by
  norm_num [mono,duo,delta]

theorem directed_separation :
    1/2 - (217/1024) - frontier (7/512) (217/1024) mono 4 = 28319/262144 ∧
    1/2 - (217/1024) - frontier (7/512) (217/1024) duo 2 = 12371/131072 ∧
    (12371:ℝ)/131072 < 1/10 ∧ (1:ℝ)/10 < 28319/262144 := by
  norm_num [mono,duo,delta,frontier,max_def]

theorem transfer_age (t : ℕ) (risk : ℝ) (h : |risk - full t| ≤ 3/512) :
    risk ≤ 1/8 ↔ t ≤ 2 := by
  obtain ⟨l,u⟩ := abs_le.mp h
  by_cases ht : t ≤ 2
  · have h2 := age_upper ht
    norm_num [age] at h2
    unfold full age at u
    exact iff_of_true (by linarith) ht
  · have h3 := age_upper (show 3 ≤ t by omega)
    norm_num [age] at h3
    unfold full age at l
    exact iff_of_false (by linarith) ht

end Route

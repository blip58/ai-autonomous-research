import Std
/-!
# A sharp initial rank window for two-term Egyptian underapproximations

For a*k = n+1, put q = n*k. The two inequalities defining `InWindow`
are the positive-denominator form of

  1/k + 1/(q+h) ≤ 1/x + 1/y < a/n.

Nathanson's greedy result (https://arxiv.org/abs/2202.00191, Theorem 5
in the journal version) motivates the question of ranks beyond the maximum.
We prove a sufficient threshold for a whole prefix, allowing x = y.
The boundary is exact on an infinite family. This is not a claim about
the full Erdős–Straus conjecture.
-/

namespace EgyptianWindow

def InWindow (a n k h x y : Nat) : Prop :=
  n * (x+y) < a*x*y ∧ (n*k+h+k)*x*y ≤ k*(n*k+h)*(x+y)

private theorem at_offset {a n k h t y : Nat} (hn : a*k = n+1) :
    InWindow a n k h (k+t) y ↔
    n*(k+t)+1 ≤ (a*t+1)*y ∧
    ((n*k+h)*t+k*(k+t))*y ≤ k*(n*k+h)*(k+t) := by
  unfold InWindow
  have h1 : a*(k+t)*y = n*y + (a*t+1)*y := by grind
  have h2 : (n*k+h+k)*(k+t)*y = k*(n*k+h)*y + ((n*k+h)*t+k*(k+t))*y := by grind
  rw [h1, h2, Nat.mul_add n (k+t) y, Nat.mul_add (k*(n*k+h)) (k+t) y]
  omega

private theorem first_lt_double {x y k B : Nat} (hk : 0 < k)
    (hx : 0 < x) (hxy : x ≤ y) (h : (B+k)*x*y ≤ k*B*(x+y)) : x < 2*k := by
  apply Nat.lt_of_not_ge
  intro he
  have hy : 0 < y := by omega
  have h1 : (B+k)*x*y ≤ B*x*y := calc
    _ ≤ k*B*(x+y) := h
    _ ≤ k*B*(2*y) := Nat.mul_le_mul_left _ (by omega)
    _ = B*(2*k)*y := by grind
    _ ≤ B*x*y := Nat.mul_le_mul_right y (Nat.mul_le_mul_left B he)
  have h2 : B+k ≤ B := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right h1 hy) hx
  omega

/-- Clearing the two offset inequalities leaves a quadratic in the offset.
    The terms after the boundary term vanish at the adjacent denominator. -/
private theorem boundary_identity {a n k : Nat} (hn : a*k = n+1) (h t : Nat) :
    ((n*k+h)*(t+1)+k*(k+(t+1)))*(n*(k+(t+1))+1)
      + h*(k+2)*k + t*(h*(2*k+(t+1))) =
    (a*(t+1)+1)*(k*(n*k+h)*(k+(t+1)))
      + (a+1)*k*k + t*(a*(k*k)) := by
  grind

private theorem no_later_first {a n k h t y : Nat} (hn : a*k = n+1)
    (hk : 2 ≤ k) (ht : t+1 < k) (cut : h*(k+2) < (a+1)*k)
    (hw : InWindow a n k h (k+(t+1)) y) : False := by
  obtain ⟨h1, h2⟩ := (at_offset hn).mp hw
  have bound :
      ((n*k+h)*(t+1)+k*(k+(t+1)))*(n*(k+(t+1))+1) ≤
      (a*(t+1)+1)*(k*(n*k+h)*(k+(t+1))) := calc
    _ ≤ ((n*k+h)*(t+1)+k*(k+(t+1)))*((a*(t+1)+1)*y) :=
      Nat.mul_le_mul_left _ h1
    _ = (a*(t+1)+1)*(((n*k+h)*(t+1)+k*(k+(t+1)))*y) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h2
  have hsmall : h ≤ a := by
    have h3 := Nat.mul_le_mul_left h (show k ≤ k+2 by omega)
    have h4 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h3 cut)
    omega
  have remainder : t*(h*(2*k+(t+1))) ≤ t*(a*(k*k)) := by
    by_cases he : t = 0
    · simp [he]
    · have h3 := Nat.mul_le_mul_right k (show 3 ≤ k by omega)
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hsmall (by omega))
  have gap := (Nat.mul_lt_mul_right (show 0 < k by omega)).mpr cut
  have heq := boundary_identity hn h t
  omega

private theorem at_first {a n k h y : Nat} (hn : a*k = n+1) (hk : 2 ≤ k) :
    InWindow a n k h k y ↔ n*k < y ∧ y ≤ n*k+h := by
  have hh := at_offset (h := h) (t := 0) (y := y) hn
  have hk' : 0 < k := by omega
  have he : k*(n*k+h)*k = k*k*(n*k+h) := by ac_rfl
  simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add, Nat.one_mul, he] at hh
  rw [hh]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos hk' hk')⟩,
         fun ⟨h1,h2⟩ => ⟨h1,Nat.mul_le_mul_left _ h2⟩⟩

/-- For positive ordered denominators, the entire qualifying interval is
    exactly the stated list of consecutive second denominators. -/
theorem rank_window {a n k h x y : Nat} (hn : a*k = n+1)
    (hk : 2 ≤ k) (cut : h*(k+2) < (a+1)*k) (hx : 0 < x) (hxy : x ≤ y) :
    InWindow a n k h x y ↔ x=k ∧ n*k < y ∧ y ≤ n*k+h := by
  constructor
  · intro hw
    have hmin : k ≤ x := by
      apply Nat.le_of_not_gt
      intro hs
      have ha : 0 < a := Nat.pos_of_mul_pos_right (by rw [hn]; omega : 0 < a*k)
      have hax := (Nat.mul_lt_mul_left ha).mpr hs
      have h0 : a*x*y ≤ n*(x+y) := calc
        _ ≤ n*y := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      exact Nat.not_lt_of_ge h0 hw.1
    have hmax := first_lt_double (B := n*k+h) (k := k) (by omega) hx hxy hw.2
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hmin
    cases t with
    | zero => exact ⟨rfl, (at_first hn hk).mp hw⟩
    | succ t => exact (no_later_first hn hk (by omega : t+1 < k) cut hw).elim
  · rintro ⟨rfl,hy⟩
    exact (at_first hn hk).mpr hy

/-- In particular the top a values are all on the greedy first branch
    whenever k > 2a. -/
theorem top_numerator {a n k x y : Nat} (hn : a*k = n+1) (hk : 2*a < k)
    (hx : 0 < x) (hxy : x ≤ y) :
    InWindow a n k a x y ↔ x=k ∧ n*k < y ∧ y ≤ n*k+a := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (by rw [hn]; omega : 0 < a*k)
  apply rank_window hn (by omega) _ hx hxy
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_comm a 2]
  omega

/-- Exact threshold when the adjacent denominator has a unit cross-error. -/
theorem adjacent_iff {a n k h y : Nat} (hn : a*k = n+1) (hk : 0 < k)
    (hit : n*(k+1)+1 = (a+1)*y) :
    InWindow a n k h (k+1) y ↔ (a+1)*k ≤ h*(k+2) := by
  have he := boundary_identity hn h 0
  simp only [Nat.zero_add, Nat.mul_one, Nat.zero_mul, Nat.add_zero] at he
  have hmul : ((n*k+h)+k*(k+1))*(n*(k+1)+1) =
      (a+1)*(((n*k+h)+k*(k+1))*y) := by rw [hit]; ac_rfl
  rw [hmul] at he
  rw [at_offset hn]
  simp only [Nat.mul_one, hit, Nat.le_refl, true_and]
  constructor
  · intro h0
    have h1 := Nat.mul_le_mul_left (a+1) h0
    exact Nat.le_of_mul_le_mul_right (by omega : (a+1)*k*k ≤ h*(k+2)*k) hk
  · intro h0
    have h1 := Nat.mul_le_mul_right k h0
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < a+1)
    omega

/-- For each positive a and all multiples k of a+1 above 2a, an ordered
    outsider with first denominator k+1 enters at h=a+1, but not at h=a. -/
theorem sharp_progression {a n k m : Nat} (hn : a*k = n+1) (hk : 2*a < k)
    (hm : k = (a+1)*m) :
    k+1 ≤ m*(n+a) ∧
    InWindow a n k (a+1) (k+1) (m*(n+a)) ∧
    ¬InWindow a n k a (k+1) (m*(n+a)) := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (by rw [hn]; omega : 0 < a*k)
  have hk' : 0 < k := by omega
  have hm' := Nat.pos_of_mul_pos_left (show 0 < (a+1)*m by omega)
  have hk2 := Nat.mul_le_mul_right k (show 1 ≤ a by omega)
  have hxy : k+1 ≤ m*(n+a) := calc
    _ ≤ k + m := by omega
    _ = m*(a+2) := by grind
    _ ≤ m*(n+a) := Nat.mul_le_mul_left _ (by omega)
  have hit : n*(k+1)+1 = (a+1)*(m*(n+a)) := by grind
  refine ⟨hxy, (adjacent_iff hn hk' hit).mpr (Nat.mul_le_mul_left _ (by omega)), ?_⟩
  intro h0
  have bad := ((top_numerator hn hk (by omega) hxy).mp h0).1
  omega

/-- The integer form of a/n = 1/x + 1/y + 1/z. -/
def Triple (a n x y z : Nat) : Prop :=
  a*x*y*z = n*(x+y)*z + n*x*y

private theorem window_of_triple {a n k h x y z : Nat}
    (hn : a*k = n+1) (hn' : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eq : Triple a n x y z) :
    InWindow a n k h x y ↔ n*k*(n*k+h) ≤ h*z := by
  unfold Triple at eq
  have under : n*(x+y) < a*x*y := by
    apply Nat.lt_of_mul_lt_mul_right (a := z)
    rw [eq]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos hn' hx) hy)
  have he : (n*z)*((n*k+h+k)*x*y) + (x*y)*(h*z) =
            (n*z)*(k*(n*k+h)*(x+y)) + (x*y)*(n*k*(n*k+h)) := by grind
  unfold InWindow
  rw [and_iff_right under]
  constructor
  · intro h0
    have h1 := Nat.mul_le_mul_left (n*z) h0
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hx hy)
    omega
  · intro h0
    have h1 := Nat.mul_le_mul_left (x*y) h0
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hn' hz)
    omega

/-- A high-last-denominator test for exact three-term decompositions.
    In particular, a=4 and k≥9 permit h=4. -/
theorem triple_band {a n k h x y z : Nat}
    (hn : a*k = n+1) (hk : 2 ≤ k) (cut : h*(k+2) < (a+1)*k)
    (hx : 0 < x) (hxy : x ≤ y) (hz : 0 < z) (eq : Triple a n x y z) :
    n*k*(n*k+h) ≤ h*z ↔ x=k ∧ n*k < y ∧ y ≤ n*k+h := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (by rw [hn]; omega : 0 < a*k)
  have h1 := Nat.mul_le_mul_right k (show 1 ≤ a by omega)
  rw [← window_of_triple hn (by omega) hx (by omega) hz eq]
  exact rank_window hn hk cut hx hxy

/-- The high-z branch can be enumerated without any division:
    for each qualifying t, test whether t divides (n*k)^2. -/
theorem first_branch {a n k t z : Nat} (hn : a*k = n+1) :
    Triple a n k (n*k+t) z ↔ t*z = n*k*(n*k+t) := by
  unfold Triple
  have he : a*k*(n*k+t)*z = n*(k+(n*k+t))*z + t*z := by grind
  rw [he]
  exact Nat.add_left_cancel_iff

-- For a=4, k=10 an outsider is the triple (11,86,36894).
example : Triple 4 39 11 86 36894 := by unfold Triple; decide
example : InWindow 4 39 10 5 11 86 ∧ ¬InWindow 4 39 10 4 11 86 := by
  unfold InWindow
  decide

#print axioms rank_window
#print axioms top_numerator
#print axioms adjacent_iff
#print axioms sharp_progression
#print axioms triple_band
#print axioms first_branch

end EgyptianWindow

import Std

/-!
Sharp affine rounding with prescribed moments, in Lean 4.28.0 + Std.

The scalar cost is the conditional expected distance from x to a Bernoulli
endpoint with success probability q. Squared cost uses the same rounding.
The formal object is an ordered-field positive linear expectation on all
functions, suitable in particular for finite source laws. The theorem on
coordinate lists gives one family of kernels on a common source. It is not
a construction of a product measure or of the Wasserstein metric itself.
-/

open Lean.Grind
variable {Ω K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Positive normalized linear expectation. For example, take a finite
probability space and E(f) = ∑ wᵢ fᵢ. No measure imports are needed. -/
structure CubeExpectation (Ω K : Type) [Field K] [LE K] where
  E : (Ω → K) → K
  const : ∀ c, E (fun _ => c) = c
  add : ∀ f g, E (fun z => f z + g z) = E f + E g
  scale : ∀ a f, E (fun z => a * f z) = a * E f
  pos : ∀ f, (∀ z, 0 ≤ f z) → 0 ≤ E f

/-- Distance to the farther endpoint. -/
noncomputable def cubeRadius (m : K) : K :=
  open Classical in if m ≤ 1-m then 1-m else m

noncomputable def cubeRound (m x : K) : K :=
  1/2 + (x-m)/(2*cubeRadius m)

def cubeCost (x q : K) : K := (1-q)*x + q*(1-x)
def cubeCostSq (x q : K) : K := (1-q)*x^2 + q*(1-x)^2

theorem cube_radius_facts (m : K) :
    0 < cubeRadius m ∧ m ≤ cubeRadius m ∧ 1-m ≤ cubeRadius m ∧
    cubeRadius m * (1-cubeRadius m) = m*(1-m) := by
  unfold cubeRadius
  split <;> grind

theorem cube_round_admissible (m x : K) (lo : 0 ≤ x) (hi : x ≤ 1) :
    0 ≤ cubeRound m x ∧ cubeRound m x ≤ 1 := by
  obtain ⟨hp, h1, h2, _⟩ := cube_radius_facts m
  have h : 0 < 2 * cubeRadius m := by grind
  have hid : cubeRound m x * (2 * cubeRadius m) = cubeRadius m + x - m := by
    unfold cubeRound
    grind
  constructor
  · apply Classical.byContradiction
    intro hn
    have bad := OrderedRing.mul_lt_mul_of_pos_right (show cubeRound m x < 0 by grind) h
    grind
  · apply Classical.byContradiction
    intro hn
    have bad := OrderedRing.mul_lt_mul_of_pos_right (show 1 < cubeRound m x by grind) h
    grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cube_expect_quadratic (P : CubeExpectation Ω K) (X : Ω → K)
    (f : K → K) (a b c : K) (h : ∀ x, f x = a*x^2 + b*x + c) :
    P.E (fun z => f (X z)) = a * P.E (fun z => X z ^ 2) + b * P.E X + c := by
  have he : (fun z => f (X z)) = (fun z => a * X z ^ 2 + b * X z + c) :=
    funext fun z => h (X z)
  rw [he, P.add, P.add, P.scale, P.scale, P.const]

theorem cube_moments (P : CubeExpectation Ω K) (X : Ω → K) (m v : K)
    (hx : ∀ z, 0 ≤ X z ∧ X z ≤ 1)
    (hm : P.E X = m) (hv : P.E (fun z => X z ^ 2) - m^2 = v) :
    0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ v ∧ v ≤ m*(1-m) := by
  have hl := P.pos X (fun z => (hx z).1)
  have hu := P.pos (fun z => 1 - X z) (fun z => by have := (hx z).2; grind)
  have hw := P.pos (fun z => (X z-m)^2) (fun _ => OrderedRing.sq_nonneg)
  have ht := P.pos (fun z => X z*(1-X z)) (fun z =>
    OrderedRing.mul_nonneg (hx z).1 (show 0 ≤ 1-X z by have := (hx z).2; grind))
  rw [cube_expect_quadratic P X (fun x => 1-x) 0 (-1) 1 (by intros; grind)] at hu
  rw [cube_expect_quadratic P X (fun x => (x-m)^2) 1 (-2*m) (m^2) (by intros; grind)] at hw
  rw [cube_expect_quadratic P X (fun x => x*(1-x)) (-1) 1 0 (by intros; grind)] at ht
  have he : 1 * P.E (fun z => X z ^ 2) + -2*m * P.E X + m^2 = v := by grind
  have hf : -1 * P.E (fun z => X z ^ 2) + 1 * P.E X + 0 = m*(1-m)-v := by grind
  rw [he] at hw
  rw [hf] at ht
  grind

/-- An explicit fair rounding that needs only the first two moments. -/
theorem cube_affine_rounding (P : CubeExpectation Ω K) (X : Ω → K) (m v : K)
    (hx : ∀ z, 0 ≤ X z ∧ X z ≤ 1)
    (hm : P.E X = m) (hv : P.E (fun z => X z ^ 2) - m^2 = v) :
    (∀ z, 0 ≤ cubeRound m (X z) ∧ cubeRound m (X z) ≤ 1) ∧
    P.E (fun z => cubeRound m (X z)) = 1/2 ∧
    P.E (fun z => cubeCost (X z) (cubeRound m (X z))) = 1/2 - v / cubeRadius m ∧
    P.E (fun z => cubeCostSq (X z) (cubeRound m (X z))) =
      1/2 - v / cubeRadius m - (m*(1-m)-v) := by
  have hp := (cube_radius_facts m).1
  have h : 0 < 2 * cubeRadius m := by grind
  refine ⟨fun z => cube_round_admissible _ _ (hx z).1 (hx z).2, ?_, ?_, ?_⟩
  · rw [cube_expect_quadratic P X (cubeRound m) 0 (1/(2*cubeRadius m))
      (1/2 - m/(2*cubeRadius m)) (by intro x; unfold cubeRound; grind)]
    grind
  · rw [cube_expect_quadratic P X (fun x => cubeCost x (cubeRound m x)) (-1/cubeRadius m)
      ((1 + 2*m)/(2*cubeRadius m)) (1/2 - m/(2*cubeRadius m))
      (by intro x; unfold cubeCost cubeRound; grind)]
    grind
  · rw [cube_expect_quadratic P X (fun x => cubeCostSq x (cubeRound m x)) (1-1/cubeRadius m)
      ((1 + 2*m)/(2*cubeRadius m) - 1) (1/2 - m/(2*cubeRadius m))
      (by intro x; unfold cubeCostSq cubeRound; grind)]
    grind

theorem cube_gain (m v : K) (hv : 0 ≤ v) (hb : v ≤ m*(1-m)) :
    1/4 - v - (1/2 - v / cubeRadius m)^2 =
      v * (m*(1-m)-v) / (cubeRadius m)^2 ∧
    v + (1/2 - v / cubeRadius m)^2 ≤ 1/4 := by
  obtain ⟨hp, _, _, hi⟩ := cube_radius_facts m
  have hs : 0 < (cubeRadius m)^2 := by
    rw [show (cubeRadius m)^2 = cubeRadius m * cubeRadius m by grind]
    exact OrderedRing.mul_pos hp hp
  have hd : 1/4 - v - (1/2 - v / cubeRadius m)^2 =
      v * (m*(1-m)-v) / (cubeRadius m)^2 := by grind
  refine ⟨hd, ?_⟩
  apply Classical.byContradiction
  intro hn
  have ht : 1/4 - v - (1/2 - v / cubeRadius m)^2 < 0 := by grind
  have he := OrderedRing.mul_lt_mul_of_pos_right ht hs
  rw [hd, Field.div_mul_cancel (show (cubeRadius m)^2 ≠ 0 by grind)] at he
  have hg := OrderedRing.mul_nonneg hv (show 0 ≤ m*(1-m)-v by grind)
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cube_expect_sum (P : CubeExpectation Ω K) (s : List I) (f : I → Ω → K) :
    P.E (fun z => (s.map (fun i => f i z)).sum) = (s.map (fun i => P.E (f i))).sum := by
  induction s with
  | nil => simp [P.const]
  | cons i s ih => simp only [List.map_cons, List.sum_cons, P.add, ih]

/-- Common-source coordinate kernels. The target only requires fair marginals,
not independent coordinates. The common source may have arbitrary correlations. -/
theorem cube_joint_rounding (P : CubeExpectation Ω K) (s : List I)
    (X : I → Ω → K) (m v : I → K)
    (hx : ∀ i z, 0 ≤ X i z ∧ X i z ≤ 1)
    (hm : ∀ i, P.E (X i) = m i) (hv : ∀ i, P.E (fun z => X i z ^ 2) - (m i)^2 = v i) :
    ∃ q : I → Ω → K, (∀ i z, 0 ≤ q i z ∧ q i z ≤ 1) ∧ (∀ i, P.E (q i) = 1/2) ∧
      P.E (fun z => (s.map fun i => cubeCost (X i z) (q i z)).sum) =
        (s.map fun i => 1/2 - v i / cubeRadius (m i)).sum ∧
      P.E (fun z => (s.map fun i => cubeCostSq (X i z) (q i z)).sum) =
        (s.map fun i => 1/2 - v i / cubeRadius (m i) - (m i*(1-m i)-v i)).sum := by
  let q := fun i z => cubeRound (m i) (X i z)
  have hc := fun i => cube_affine_rounding P (X i) (m i) (v i) (hx i) (hm i) (hv i)
  refine ⟨q, fun i => (hc i).1, fun i => (hc i).2.1, ?_, ?_⟩
  · rw [cube_expect_sum P s (fun i z => cubeCost (X i z) (q i z))]
    have he : (fun i => P.E (fun z => cubeCost (X i z) (q i z))) =
        (fun i => 1/2 - v i / cubeRadius (m i)) := funext fun i => (hc i).2.2.1
    rw [he]
  · rw [cube_expect_sum P s (fun i z => cubeCostSq (X i z) (q i z))]
    have he : (fun i => P.E (fun z => cubeCostSq (X i z) (q i z))) =
        (fun i => 1/2 - v i / cubeRadius (m i) - (m i*(1-m i)-v i)) :=
      funext fun i => (hc i).2.2.2
    rw [he]

/-- Two-point law, with weight w on the second atom. -/
def cubeTwoPoint (w : K) (hw : 0 ≤ w) (hw' : w ≤ 1) : CubeExpectation Bool K where
  E f := (1-w) * f false + w * f true
  const := by intros; grind
  add := by intros; grind
  scale := by intros; grind
  pos := by
    intro f hf
    have hl := OrderedRing.mul_nonneg (show 0 ≤ 1-w by grind) (hf false)
    have hr := OrderedRing.mul_nonneg hw (hf true)
    grind

theorem cube_two_atom_optimal (w a e r p q : K)
    (hw : 0 ≤ w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hf : (1-w)*q+w*p = 1/2)
    (h : (a ≤ e ∧ w*(e-a) = r) ∨ (e ≤ a ∧ w*(a-e) = r)) :
    1/2-r ≤ (1-w)*cubeCost a q + w*cubeCost e p := by
  unfold cubeCost
  cases h with
  | inl h =>
    have hn := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg hw (show 0 ≤ e-a by grind)) (show 0 ≤ 1-p by grind)
    have he : (1-w)*((1-q)*a + q*(1-a)) + w*((1-p)*e + p*(1-e)) =
        1/2-r + 2*(w*(e-a)*(1-p)) := by grind
    rw [he]
    grind
  | inr h =>
    have hn := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg hw (show 0 ≤ a-e by grind)) hp
    have he : (1-w)*((1-q)*a + q*(1-a)) + w*((1-p)*e + p*(1-e)) =
        1/2-r + 2*(w*(a-e)*p) := by grind
    rw [he]
    grind

theorem cube_extremal_geometry (m v : K) (_hm : 0 ≤ m) (hm' : m ≤ 1)
    (hv : 0 ≤ v) (hb : v ≤ m*(1-m)) :
    ∃ w a e : K, 0 ≤ w ∧ w ≤ 1 ∧ 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 ∧
      (1-w)*a + w*e = m ∧ (1-w)*a^2 + w*e^2 - m^2 = v ∧
      ((a ≤ e ∧ w*(e-a) = v/cubeRadius m) ∨ (e ≤ a ∧ w*(a-e) = v/cubeRadius m)) := by
  obtain ⟨hp, _, _, hi⟩ := cube_radius_facts m
  let r := v/cubeRadius m
  have hr : r * cubeRadius m = v := by unfold r; grind
  have hr0 : 0 ≤ r := by
    apply Classical.byContradiction
    intro hn
    have ht := OrderedRing.mul_lt_mul_of_pos_right (show r < 0 by grind) hp
    grind
  have hr1 : r ≤ 1-cubeRadius m := by
    apply Classical.byContradiction
    intro hn
    have ht := OrderedRing.mul_lt_mul_of_pos_left (show 1-cubeRadius m < r by grind) hp
    rw [hi, show cubeRadius m * r = v by grind] at ht
    grind
  let w := r/(cubeRadius m+r)
  have hd : 0 < cubeRadius m+r := by grind
  have hw : w * (cubeRadius m+r) = r := by unfold w; grind
  have hw0 : 0 ≤ w := by
    apply Classical.byContradiction
    intro hn
    have ht := OrderedRing.mul_lt_mul_of_pos_right (show w < 0 by grind) hd
    grind
  have hw1 : w ≤ 1 := by
    apply Classical.byContradiction
    intro hn
    have ht := OrderedRing.mul_lt_mul_of_pos_right (show 1 < w by grind) hd
    grind
  have hs : cubeRadius m = 1-m ∨ cubeRadius m = m := by unfold cubeRadius; split <;> grind
  cases hs with
  | inl h =>
    refine ⟨w, m-r, 1, hw0, hw1, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩ <;> grind
  | inr h =>
    refine ⟨w, m+r, 0, hw0, hw1, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> grind

/-- Every feasible moment pair has a two-point law saturating both bounds.
The universal quantifier ranges over all conditional Bernoulli probabilities
with mean 1/2. An attaining kernel is given by cube_affine_rounding. -/
theorem cube_sharp_moments (m v : K) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hv : 0 ≤ v) (hb : v ≤ m*(1-m)) :
    ∃ (P : CubeExpectation Bool K) (X : Bool → K),
      (∀ z, 0 ≤ X z ∧ X z ≤ 1) ∧ P.E X = m ∧ P.E (fun z => X z ^ 2) - m^2 = v ∧
      ∀ q : Bool → K, (∀ z, 0 ≤ q z ∧ q z ≤ 1) → P.E q = 1/2 →
        1/2 - v / cubeRadius m ≤ P.E (fun z => cubeCost (X z) (q z)) ∧
        1/2 - v / cubeRadius m - (m*(1-m)-v) ≤ P.E (fun z => cubeCostSq (X z) (q z)) := by
  obtain ⟨w, a, e, hw, hw', ha, ha', he, he', hmean, hvar, hsplit⟩ :=
    cube_extremal_geometry m v hm hm' hv hb
  let X : Bool → K := fun z => if z then e else a
  refine ⟨cubeTwoPoint w hw hw', X, ?_, hmean, hvar, ?_⟩
  · intro z
    cases z
    · exact ⟨ha, ha'⟩
    · exact ⟨he, he'⟩
  · intro q hq hf
    have hc := cube_two_atom_optimal w a e (v/cubeRadius m)
      (q true) (q false) hw (hq true).1 (hq true).2 hf hsplit
    refine ⟨hc, ?_⟩
    change 1/2 - v / cubeRadius m - (m*(1-m)-v) ≤
      (1-w)*cubeCostSq a (q false) + w*cubeCostSq e (q true)
    have hi : (1-w)*cubeCostSq a (q false) + w*cubeCostSq e (q true) =
        (1-w)*cubeCost a (q false) + w*cubeCost e (q true) - (m*(1-m)-v) := by
      unfold cubeCostSq cubeCost
      grind
    rw [hi]
    grind

/-- Concrete specialization checking that the abstract hypotheses are inhabited. -/
theorem cube_rational_example :
    ∃ (P : CubeExpectation Bool Rat) (X : Bool → Rat),
      (∀ z, 0 ≤ X z ∧ X z ≤ 1) ∧ P.E X = 1/3 ∧
      P.E (fun z => X z ^ 2) - (1/3)^2 = 1/9 ∧
      ∀ q : Bool → Rat, (∀ z, 0 ≤ q z ∧ q z ≤ 1) → P.E q = 1/2 →
        1/3 ≤ P.E (fun z => cubeCost (X z) (q z)) ∧
        2/9 ≤ P.E (fun z => cubeCostSq (X z) (q z)) := by
  have hr : cubeRadius ((1:Rat)/3) = 2/3 := by
    unfold cubeRadius
    split <;> grind
  have h := cube_sharp_moments ((1:Rat)/3) (1/9) (by grind) (by grind) (by grind) (by grind)
  rw [hr, show (1:Rat)/2 - 1/9 / (2/3) = 1/3 by grind,
    show (1:Rat)/3 - (1/3*(1-1/3)-1/9) = 2/9 by grind] at h
  exact h

#print axioms cube_radius_facts
#print axioms cube_round_admissible
#print axioms cube_expect_quadratic
#print axioms cube_moments
#print axioms cube_affine_rounding
#print axioms cube_gain
#print axioms cube_expect_sum
#print axioms cube_joint_rounding
#print axioms cube_two_atom_optimal
#print axioms cube_extremal_geometry
#print axioms cube_sharp_moments
#print axioms cube_rational_example

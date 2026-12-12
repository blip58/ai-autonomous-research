import Mathlib

/- Algebraic core only; the reduction using conditional distributions and the
   quantile formula is proved in natural language, not formalized here. -/
theorem variance_stability_core (a m b L U : ℝ)
    (ha : 0 ≤ a) (ham : a ≤ m) (hmb : m ≤ b) (hb : b ≤ 1)
    (hL : L ≤ a * (m - a)) (hU : U ≤ (b - m) * (1 - b)) :
    (L + U) / 2 + (b - a)^2 / 4 + ((1 + a - b) / 2)^2 ≤ 1 / 4 := by
  have h1 : 0 ≤ a * (b - m) := mul_nonneg ha (sub_nonneg.mpr hmb)
  have h2 : 0 ≤ (1 - b) * (m - a) :=
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ham)
  have h3 : 0 ≤ a * (m - a) - L := sub_nonneg.mpr hL
  have h4 : 0 ≤ (b - m) * (1 - b) - U := sub_nonneg.mpr hU
  have hid : (1 : ℝ) / 4 - ((L + U) / 2 + (b - a)^2 / 4 + ((1 + a - b) / 2)^2) =
      (a * (b - m) + (1 - b) * (m - a) +
       (a * (m - a) - L) + ((b - m) * (1 - b) - U)) / 2 := by ring
  linarith

theorem bernoulli_sharpness (p : ℝ) :
    p * (1 - p) + (p - 1 / 2)^2 = 1 / 4 := by ring

#print axioms variance_stability_core
#print axioms bernoulli_sharpness


/- Finite weighted Jensen: the CDF part of the alternative proof, for a
   step CDF with normalized interval lengths as weights. -/
open scoped BigOperators

theorem finite_weighted_square_bound {ι : Type*} (s : Finset ι)
    (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : (∑ i ∈ s, w i) = 1) :
    (∑ i ∈ s, w i * z i)^2 ≤ ∑ i ∈ s, w i * (z i)^2 := by
  let m : ℝ := ∑ i ∈ s, w i * z i
  have h : 0 ≤ ∑ i ∈ s, w i * (z i - m)^2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hid : (∑ i ∈ s, w i * (z i - m)^2) =
      (∑ i ∈ s, w i * (z i)^2) -
      2 * m * (∑ i ∈ s, w i * z i) + m^2 * (∑ i ∈ s, w i) := by
    calc
      _ = ∑ i ∈ s, (w i * (z i)^2 - (2*m) * (w i*z i) + m^2*w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hid, hs] at h
  dsimp [m] at h
  nlinarith only [h]

/- Scalar form of the exact deficit decomposition. V is variance, d is W1,
   q is the integrated square of the centered CDF. -/
theorem cdf_deficit_core (V d q : ℝ)
    (hJ : d^2 ≤ q) (hP : V + q ≤ 1/4) :
    V + d^2 ≤ 1/4 := by linarith

theorem cdf_deficit_identity (V d q : ℝ) :
    1/4 - V - d^2 = (q - d^2) + (1/4 - V - q) := by ring

theorem cdf_deficit_eq_iff (V d q : ℝ)
    (hJ : d^2 ≤ q) (hP : V + q ≤ 1/4) :
    V + d^2 = 1/4 ↔ d^2 = q ∧ V + q = 1/4 := by
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    linarith

theorem rescale_variance_bound (V d R : ℝ)
    (h : V + d^2 ≤ 1/4) :
    R^2 * V + (R*d)^2 ≤ R^2 / 4 := by
  nlinarith only [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr h)]

#print axioms finite_weighted_square_bound
#print axioms cdf_deficit_core
#print axioms cdf_deficit_identity
#print axioms cdf_deficit_eq_iff
#print axioms rescale_variance_bound

/- H = E|X-c|, D = E(X-c), T = E[(X-c)^2]. The two upper
   bounds come from pointwise chord inequalities on [0,1]. -/
theorem centered_moment_bound (c H D T : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hlow : (1 - 2*c)*D ≤ H) (hchord : H - (1 - 2*c)*D ≤ 2*c*(1-c))
    (hsecond : 2*T ≤ H + (1 - 2*c)*D) :
    T - D^2 ≤ H*(1-H) := by
  let p := H - (1 - 2*c)*D
  have h : 2*(H^2 - D^2) ≤ p := by
    by_cases hp : 0 < p
    · have hR : 0 < 2*c*(1-c) := lt_of_lt_of_le hp hchord
      apply le_of_mul_le_mul_left _ hR
      calc
        _ ≤ p^2 := by
          unfold p
          nlinarith only [sq_nonneg (D - (1 - 2*c)*H)]
        _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hchord hp.le
    · have hz : p = 0 := le_antisymm (le_of_not_gt hp) (sub_nonneg.mpr hlow)
      have hk : ((1 - 2*c)*D)^2 ≤ D^2 := by
        nlinarith only [mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hc')) (sq_nonneg D)]
      rw [hz, sub_eq_zero.mp hz]
      linarith only [hk]
  unfold p at h
  linarith only [h, hsecond]

theorem finite_variance_absolute_deviation {ι : Type*} (s : Finset ι)
    (w x : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : (∑ i ∈ s, w i) = 1)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ s, w i * (x i - c)^2) - (∑ i ∈ s, w i * (x i - c))^2 ≤
      (∑ i ∈ s, w i * |x i - c|) * (1 - ∑ i ∈ s, w i * |x i - c|) := by
  apply centered_moment_bound c _ _ _ hc hc'
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    rcases le_total c (x i) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith
  · calc
      _ ≤ ∑ i ∈ s, w i * (2*c*(1-c)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro i hi
        rw [mul_left_comm (1 - 2*c), ← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (hw i hi)
        obtain ⟨h0, h1⟩ := hx i hi
        rcases le_total c (x i) with h | h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          nlinarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]
          nlinarith
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_left_comm (2 : ℝ), mul_left_comm (1 - 2*c), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    obtain ⟨h0, h1⟩ := hx i hi
    rcases le_total c (x i) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith

#print axioms centered_moment_bound
#print axioms finite_variance_absolute_deviation

open MeasureTheory

/-- Arbitrary probability laws, using centered raw moments for the variance.
The center need not be a median. -/
theorem variance_absolute_deviation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hx : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (∫ ω, (X ω - c)^2 ∂μ) - (∫ ω, X ω - c ∂μ)^2 ≤
      (∫ ω, |X ω - c| ∂μ) * (1 - ∫ ω, |X ω - c| ∂μ) := by
  have hi : Integrable (fun ω => X ω - c) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hX.sub measurable_const).aestronglyMeasurable
    filter_upwards [hx] with ω h
    obtain ⟨h0, h1⟩ := h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hi2 : Integrable (fun ω => (X ω - c)^2) μ := by
    apply (integrable_const (1 : ℝ)).mono' ((hX.sub measurable_const).pow_const 2).aestronglyMeasurable
    filter_upwards [hx] with ω h
    obtain ⟨h0, h1⟩ := h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [show -1 ≤ X ω - c by linarith, show X ω - c ≤ 1 by linarith]
  have hk := hi.const_mul (1 - 2*c)
  apply centered_moment_bound c _ _ _ hc hc'
  · rw [← integral_const_mul]
    apply integral_mono_ae hk hi.abs
    filter_upwards with ω
    rcases le_total c (X ω) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith
  · rw [← integral_const_mul, ← integral_sub hi.abs hk]
    calc
      _ ≤ ∫ _ : Ω, 2*c*(1-c) ∂μ := by
        apply integral_mono_ae (hi.abs.sub hk) (integrable_const _)
        filter_upwards [hx] with ω h
        change |X ω - c| - (1 - 2*c)*(X ω - c) ≤ 2*c*(1-c)
        obtain ⟨h0, h1⟩ := h
        rcases le_total c (X ω) with h | h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          nlinarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]
          nlinarith
      _ = _ := by simp
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi.abs hk]
    apply integral_mono_ae (hi2.const_mul 2) (hi.abs.add hk)
    filter_upwards [hx] with ω h
    change 2*(X ω - c)^2 ≤ |X ω - c| + (1 - 2*c)*(X ω - c)
    obtain ⟨h0, h1⟩ := h
    rcases le_total c (X ω) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith

#print axioms variance_absolute_deviation

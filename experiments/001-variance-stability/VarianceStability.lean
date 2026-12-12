import Mathlib

/- Algebraic core only; the reduction using conditional distributions and the
   quantile formula is proved in natural language, not formalized here.
   This file has not been compiled in the chat environment. -/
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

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

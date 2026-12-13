import Std

namespace WeightedPaths

/-- Symbolic sign expression after the two-tail Chebyshev denominator is cleared. -/
theorem bothEnds_main_identity (r s c : Rat)
    (hc : 2*c = r*(r^2+3-3*s)) :
    -(r*(s+2))-r^3 + r^2*(s-1)*(2*c+r^3)
       = -r*(s+2+r^2)+r^3*(s-1)*(2*r^2+3-3*s) := by
  have key : 2*c+r^3 = r*(2*r^2+3-3*s) := by grind
  rw [key]
  grind

/-- Completing the square gives a uniform bound on the sign correction. -/
theorem correction_bound (u s : Rat) :
    3*((s-1)*(2*u+3-3*s)) ≤ u^2 := by
  have id : u^2 - 3*((s-1)*(2*u+3-3*s)) =
      (3*(s-1)-u)^2 := by grind
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  rw [id]
  let q := 3*(s-1)-u
  have hq : 0 ≤ q^2 := by
    rcases Rat.nonneg_total q with hp | hn
    · exact Rat.pow_nonneg hp
    · have z : (-q)^2 = q^2 := by grind
      rw [← z]
      exact Rat.pow_nonneg hn
  exact hq

/-- Multiplication by the geometric one-pole denominator. -/
theorem numerator_compression (r s c : Rat)
    (ρ F₁ F₂ : Rat)
    (hr : ρ=r^3)
    (hF₁ : F₁=-r*(s+2)-ρ)
    (hF₂ : F₂=r^2*(s-1)-ρ*F₁) :
    F₁*(1+2*c*ρ+ρ^2) + F₂*(2*c+ρ)
    = -r*(s+2)-r^3 + r^2*(s-1)*(2*c+r^3) := by
  rw [hF₂, hF₁, hr]
  grind

#print axioms bothEnds_main_identity
#print axioms correction_bound
#print axioms numerator_compression

end WeightedPaths

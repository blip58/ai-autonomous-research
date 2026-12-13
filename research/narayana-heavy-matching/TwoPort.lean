import Std
/-!
Two-port Appell block: algebraic certificates only.
Neither the analytic Jacobi facts, the upper half-plane principle,
nor the combinatorial reduction to these formulas are formalized.
-/
namespace TwoPort
open Lean Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

theorem second_centered (f t u : R)
    (h : f = 1 + t*u*f - u^2*f^2) :
    -f^2 + t*u*f^2 = -f + u^2*f^3 := by
  grind

theorem opposite_ports (A D E t x y : R) :
    A*x*y + (t*A+D)*(x+y) + (t^2*A+2*t*D+E) =
    A*(t+x)*(t+y) + D*((t+x)+(t+y)) + E := by
  grind

theorem same_ports (A D E t x y : R) :
    A*x*y + (t*A+D)*(x+y) + (t^2*A+2*t*D+E-A) =
    A*(t+x)*(t+y) + D*((t+x)+(t+y)) + (E-A) := by
  grind

theorem glue (a b c d s : R) :
    (a+s*b)*(c+s*d) = a*c + s*(b*c+a*d) + s^2*(b*d) := by grind

theorem polarize (a b w v : R) :
    (w-a)*(v-b)+(w-b)*(v-a) = 2*w*v-(a+b)*(w+v)+2*a*b := by grind

def A (m d β X : R) := (m+5)*(m+6)*d^2*β*X
def D (m d β Y : R) := -(3*(m+6)*d*β*Y)
def E (β Z : R) := 8*β*Z

theorem discriminant_identity (m d β X Y Z δ : R) :
    (D m d β Y)^2 - (A m d β X)*(E β Z - δ*A m d β X) =
    (m+6)*d^2*β^2*(8*(m+5)*(Y^2-X*Z)+(m+14)*Y^2) + δ*(A m d β X)^2 := by
  unfold A D E
  grind

section Order
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem discriminant_nonnegative (m d β X Y Z δ : R)
    (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hL : 0 ≤ Y^2-X*Z) :
    0 ≤ (D m d β Y)^2 - (A m d β X)*(E β Z - δ*A m d β X) := by
  rw [discriminant_identity]
  have hp : 0 ≤ 8*(m+5)*(Y^2-X*Z) :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind)) hL
  have hq : 0 ≤ (m+14)*Y^2 :=
    OrderedRing.mul_nonneg (by grind) OrderedRing.sq_nonneg
  have hu : 0 ≤ (m+6)*d^2*β^2 :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) OrderedRing.sq_nonneg)
      OrderedRing.sq_nonneg
  have hs : 0 ≤ (m+6)*d^2*β^2*(8*(m+5)*(Y^2-X*Z)+(m+14)*Y^2) :=
    OrderedRing.mul_nonneg hu (by grind)
  have ht : 0 ≤ δ*(A m d β X)^2 :=
    OrderedRing.mul_nonneg hδ OrderedRing.sq_nonneg
  grind
end Order

#print axioms second_centered
#print axioms opposite_ports
#print axioms same_ports
#print axioms glue
#print axioms polarize
#print axioms discriminant_identity
#print axioms discriminant_nonnegative
end TwoPort

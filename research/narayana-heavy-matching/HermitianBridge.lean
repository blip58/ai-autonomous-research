import Std
/-!
Real algebra behind the two-by-two Hermitian residue argument.
E' denotes E or E−A, before forming the discriminant.
-/
namespace HermitianBridge
open Lean Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

theorem determinant (A D E' P Q w v : R)
    (h : P^2+Q^2 = D^2 - A*E') :
    (A*w+D)*(A*v+D) - (P^2+Q^2) =
    A*(A*w*v+D*(w+v)+E') := by grind

def quad (r p q x y u v : R) :=
  r*(x^2+y^2+u^2+v^2)+2*p*(x*u+y*v)+2*q*(y*u-x*v)

theorem residue_identity (r p q x y u v : R) (h : r^2 = p^2+q^2) :
    r*quad r p q x y u v =
    (r*x+p*u-q*v)^2+(r*y+q*u+p*v)^2 := by
  unfold quad
  grind

section Order
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem residue_negative_semidefinite (r p q x y u v : R)
    (hr : r < 0) (h : r^2 = p^2+q^2) :
    quad r p q x y u v ≤ 0 := by
  have h₁ : 0 ≤ (r*x+p*u-q*v)^2 := OrderedRing.sq_nonneg
  have h₂ : 0 ≤ (r*y+q*u+p*v)^2 := OrderedRing.sq_nonneg
  have h₃ : 0 ≤ r*quad r p q x y u v := by
    rw [residue_identity r p q x y u v h]
    grind
  by_cases hn : quad r p q x y u v ≤ 0
  · exact hn
  · have hp : 0 < quad r p q x y u v := by grind
    have hc := OrderedRing.mul_lt_mul_of_pos_right hr hp
    grind
end Order

#print axioms determinant
#print axioms residue_identity
#print axioms residue_negative_semidefinite
end HermitianBridge

import Std

/-! A kernel-checked algebraic Laguerre inequality. Represent the Taylor
polynomial through degree two by its three coefficients. Products are
computed modulo X^3. -/
namespace LaguerreJet
open Lean
structure Jet (R : Type) where
  c0 : R
  c1 : R
  c2 : R

variable {R : Type} [Grind.CommRing R]

def mul (p q : Jet R) : Jet R :=
  ⟨p.c0*q.c0, p.c0*q.c1+p.c1*q.c0, p.c0*q.c2+p.c1*q.c1+p.c2*q.c0⟩
def discr (p : Jet R) : R := p.c1^2 - 2*p.c0*p.c2
def linear (a b : R) : Jet R := ⟨a,b,0⟩
def factorProduct (c : R) : List (R × R) → Jet R
  | [] => linear c 0
  | (a,b) :: ps => mul (linear a b) (factorProduct c ps)

theorem discr_mul (p q : Jet R) :
    discr (mul p q) = p.c0^2 * discr q + q.c0^2 * discr p := by
  unfold discr mul
  grind

theorem discr_linear (a b : R) : discr (linear a b) = b^2 := by
  unfold discr linear
  grind

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Grind.OrderedRing R]

theorem discr_factorProduct_nonneg (c : R) (ps : List (R × R)) :
    0 ≤ discr (factorProduct c ps) := by
  induction ps with
  | nil =>
    rw [factorProduct, discr_linear]
    exact Grind.OrderedRing.sq_nonneg
  | cons ab ps ih =>
    rcases ab with ⟨a,b⟩
    rw [factorProduct, discr_mul, discr_linear]
    have u := Grind.OrderedRing.mul_nonneg
        (Grind.OrderedRing.sq_nonneg (a := (linear a b).c0)) ih
    have v := Grind.OrderedRing.mul_nonneg
        (Grind.OrderedRing.sq_nonneg (a := (factorProduct c ps).c0))
        (Grind.OrderedRing.sq_nonneg (a := b))
    grind

theorem no_linear_factorization_of_discr_neg (p : Jet R) (h : discr p < 0) :
    ¬ ∃ c ps, p = factorProduct c ps := by
  rintro ⟨c, ps, rfl⟩
  have v := discr_factorProduct_nonneg c ps
  grind

#print axioms discr_mul
#print axioms discr_factorProduct_nonneg
#print axioms no_linear_factorization_of_discr_neg
end LaguerreJet

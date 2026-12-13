/-
Ordered-ring/combinatorial-algebra checks for the 1–2 weighted path argument.
Lean 4.35.0, no external packages. The complex-analytic step and root
interlacing argument are on paper; these checks need no analytic axioms.
-/
import Std
open Lean.Grind Std Lean.Grind.OrderedRing
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
namespace BinaryPath
section Algebra
variable {K : Type} [CommRing K]

structure V (F : Type) where
 a : F
 b : F
 d : F

/-- Appell transfer T = (p_{i+2-j}) for one vertex. -/
def step (x : K) (v : V K) : V K :=
 ⟨(x^2-1)*v.a + x*v.b + v.d,
  (x^3-3*x)*v.a + (x^2-1)*v.b + x*v.d,
  (x^4-6*x^2+2)*v.a + (x^3-3*x)*v.b + (x^2-1)*v.d⟩

def col (x : K) (v : V K) : Nat → V K
 | 0 => v
 | n+1 => step x (col x v n)

def u : V K := ⟨0,1,0⟩
def v : V K := ⟨0,0,1⟩

def p (x : K) (m : Nat) := (col x v m).a
def q (x : K) (m : Nat) := (col x v m).b
def r (x : K) (m : Nat) := (col x u m).b

/-- T is self-adjoint relative to the reversing permutation matrix. -/
def pair (i j : V K) := i.d*j.a + i.b*j.b + i.a*j.d

theorem pair_step (x : K) (i j : V K) :
 pair i (step x j) = pair (step x i) j := by
 simp only [pair, step]
 grind

theorem col_step (x : K) (j : V K) (m : Nat) :
 col x (step x j) m = step x (col x j m) := by
 induction m with
 | zero => rfl
 | succ n ih => rw [col, ih, col]

theorem pair_col (x : K) (i j : V K) (m : Nat) :
 pair i (col x j m) = pair (col x i m) j := by
 induction m generalizing i with
 | zero => rfl
 | succ n ih => rw [col, pair_step, ih, col_step, col]

theorem boundary_symmetry (x : K) (m : Nat) :
  (col x u m).a = q x m := by
 have e := pair_col x u v m
 unfold q
 simp only [pair, u, v] at e ⊢
 grind

/-- Cofactor transfer (adj T)^t. -/
def cofactor (x : K) (w : V K) : V K :=
 ⟨(x^2+1)*w.a + (-2*x^3-x)*w.b + (x^4+x^2+2)*w.d,
  (-2*x)*w.a + (4*x^2-1)*w.b + (-2*x^3-x)*w.d,
  w.a + (-2*x)*w.b + (x^2+1)*w.d⟩

def wedge (i j : V K) : V K :=
 ⟨i.b*j.d-i.d*j.b, i.d*j.a-i.a*j.d, i.a*j.b-i.b*j.a⟩

theorem cofactor_step (x : K) (i j : V K) :
 wedge (step x i) (step x j) = cofactor x (wedge i j) := by
 simp only [wedge, step, cofactor, V.mk.injEq]
 grind

def minors (x : K) : Nat → V K
 | 0 => ⟨1,0,0⟩
 | n+1 => cofactor x (minors x n)

theorem minor_identity (x : K) (m : Nat) :
 wedge (col x u m) (col x v m) = minors x m := by
 induction m with
 | zero =>
   simp only [col, u, v, wedge, minors, V.mk.injEq]
   grind
 | succ n ih => rw [col, col, cofactor_step, ih, minors]

def delta (x : K) (m : Nat) := (minors x m).d

theorem delta_eq (x : K) (m : Nat) :
 delta x m = q x m ^ 2 - p x m * r x m := by
 rw [delta, ← minor_identity]
 simp only [wedge, boundary_symmetry, r, p, q]
 grind

theorem delta_base (x : K) :
 delta x 0 = 0 ∧ delta x 1 = 1 ∧ delta x 2 = 6*x^2+2 := by
 simp only [delta, minors, cofactor]
 grind

theorem delta_cubic (x : K) (n : Nat) :
 delta x (n+3) - delta x (n+2) =
 3*x^2*(2*delta x (n+2) - delta x (n+1)) + 3*delta x (n+1) + delta x n := by
 unfold delta
 rw [minors, minors, minors]
 simp only [cofactor]
 grind


/-- h y n = [t^(n−1)] 1/(1−3(1+y)t+(1−6y)t²+t³), with a zero sentinel. -/
def h (y : K) : Nat → K
 | 0 => 0
 | 1 => 1
 | 2 => 3*(1+y)
 | n+3 => 3*(1+y)*h y (n+2) - (1-6*y)*h y (n+1) - h y n

def reconstruct (x s a b c : K) : V K :=
 ⟨s*(b-a), s*x*(b+2*a), s*((2-2*x^2)*b-(x^2+1)*a-c)⟩

theorem reconstruct_step (x s a b c : K) :
 step x (reconstruct x s a b c) =
 reconstruct x (s*(-1)) b c (3*(1+(-x^2))*c - (1-6*(-x^2))*b - a) := by
 simp only [step, reconstruct, V.mk.injEq]
 grind

theorem transfer_reconstruct (x : K) (n : Nat) :
 col x v (n+1) = reconstruct x ((-1)^n) (h (-x^2) n)
                 (h (-x^2) (n+1)) (h (-x^2) (n+2)) := by
 induction n with
 | zero =>
   simp only [col, step, v, reconstruct, h, V.mk.injEq]
   grind
 | succ n ih =>
   rw [col, ih, reconstruct_step, Semiring.pow_succ (-1 : K) n]
   change _ = reconstruct x _ _ _ (h (-x^2) (n+3))
   rfl

theorem core_numerators (x : K) (n : Nat) :
 p x (n+1) = (-1)^n * (h (-x^2) (n+1)-h (-x^2) n) ∧
 q x (n+1) = (-1)^n * x * (h (-x^2) (n+1)+2*h (-x^2) n) := by
 rw [p, q, transfer_reconstruct]
 exact ⟨rfl,rfl⟩

/-- Cleared 2×2 determinant used in the upper-half-plane argument.
    a,b are values of coefficientwise conjugate factors of Δ. -/
theorem mobius_determinant (P Q R a b w t : K)
 (hab : a*b = Q^2-P*R) (ht : (P*w+Q)*t = Q*w+R) :
 (Q+P*w)*(Q-P*t)-a*b = 0 := by
 have e := congrArg (fun z => P*z) ht
 rw [hab]
 grind

/-- The unit split is complementary across the cut, so M acts on (v1,v0). -/
theorem glue (P Q R v0 v1 w t : K)
 (hv : v1=v0*w) (ht : (P*w+Q)*t = Q*w+R) :
 P*v1+Q*v0 = v0*(P*w+Q) ∧ Q*v1+R*v0 = (P*v1+Q*v0)*t := by
 rw [hv]
 have e := congrArg (fun z => v0*z) ht
 grind

end Algebra

section Positivity
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem delta_increasing (x : R) (n : Nat) :
 0 ≤ delta x n ∧ delta x n < delta x (n+1) ∧ delta x (n+1) < delta x (n+2) := by
 induction n with
 | zero =>
   have e := delta_base x
   have hx : 0 ≤ x^2 := sq_nonneg
   grind
 | succ n ih =>
   refine ⟨by grind, ih.2.2, ?_⟩
   have e := delta_cubic x n
   have hx : 0 ≤ x^2 := sq_nonneg
   have h := mul_nonneg (show 0 ≤ 3*x^2 by grind)
                        (show 0 ≤ 2*delta x (n+2)-delta x (n+1) by grind)
   grind

theorem boundary_minor_positive (x : R) (n : Nat) :
 0 < q x (n+1) ^ 2 - p x (n+1) * r x (n+1) := by
 rw [← delta_eq]
 have h := delta_increasing x n
 grind
end Positivity

end BinaryPath
#print axioms BinaryPath.delta_cubic
#print axioms BinaryPath.boundary_minor_positive
#print axioms BinaryPath.core_numerators
#print axioms BinaryPath.mobius_determinant
#print axioms BinaryPath.glue

/-
A scalar, ordered-field version of the upper-half-plane gluing step.
Lean 4.35.0, no external packages. Does not construct the polynomial
factors or partial fractions; these are supplied by the paper argument.
-/
import Std
open Lean.Grind Std Lean.Grind.OrderedRing
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace PickCone
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The imaginary parts of a=q/p, b=A/p, c=B/p, respectively. -/
structure Vec (K : Type) where
 u : K
 v : K
 t : K

def cone (V : Vec R) := 0 < V.u ∧ V.v^2+V.t^2 < V.u^2

/-- A real pole a and the *negatives* d,e,f of the residues of a,b,c.
    Since q²=A²+B² at the pole, d²=e²+f². -/
structure Pole (K : Type) [Field K] [LT K] where
 loc : K
 d : K
 e : K
 f : K
 hd : 0 < d
 heq : d^2 = e^2+f^2

theorem cancel_pos (a b : R) (hb : 0 < b) (hm : 0 < a*b) : 0 < a := by
 by_cases hn : a ≤ 0
 · have h := mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ b by grind)
   grind
 grind

theorem quotient_eq (a b : R) (hb : 0 < b) : a/b*b = a := by
 have i := Field.inv_mul_cancel (show b ≠ 0 by grind)
 rw [Field.div_eq_mul_inv]
 have e := congrArg (fun z => a*z) i
 grind

theorem quotient_pos (a b : R) (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
 apply cancel_pos _ b hb
 rw [quotient_eq a b hb]
 exact ha

theorem crossed (u v t d e f : R)
 (hu : 0 < u) (hv : v^2+t^2 < u^2) (hd : 0 < d) (he : d^2=e^2+f^2) :
 v*e+t*f < u*d := by
 have h1 := mul_pos hu hd
 have h2 := mul_pos (mul_pos hd hd) (show 0 < u^2-v^2-t^2 by grind)
 have h3 : 0 ≤ (v*f-t*e)^2 := sq_nonneg
 have eq : (u*d)^2 - (v*e+t*f)^2 =
             (d*d)*(u^2-v^2-t^2)+(v*f-t*e)^2 := by
   have e1 := congrArg (fun z => (v^2+t^2)*z) he
   grind
 have h4 : (v*e+t*f)^2 < (u*d)^2 := by grind
 by_cases h5 : u*d ≤ v*e+t*f
 · have h6 := mul_nonneg (show 0 ≤ v*e+t*f-u*d by grind)
                          (show 0 ≤ v*e+t*f+u*d by grind)
   grind
 grind

theorem cone_add (V : Vec R) (hV : cone V)
 (d e f : R) (hd : 0 < d) (he : d^2=e^2+f^2) :
 cone ⟨V.u+d,V.v+e,V.t+f⟩ := by
 have h := crossed V.u V.v V.t d e f hV.1 hV.2 hd he
 simp only [cone] at hV ⊢
 grind

def addPole (x y : R) (P : Pole R) (V : Vec R) : Vec R :=
 let h := y/((x-P.loc)^2+y^2)
 ⟨V.u+h*P.d, V.v+h*P.e, V.t+h*P.f⟩

theorem cone_addPole (x y : R) (hy : 0 < y) (P : Pole R)
 (V : Vec R) (hV : cone V) : cone (addPole x y P V) := by
 let h := y/((x-P.loc)^2+y^2)
 have hh : 0 < h := by
   have ha : 0 ≤ (x-P.loc)^2 := sq_nonneg
   have hb := mul_pos hy hy
   exact quotient_pos _ _ hy (by grind)
 have h2 : (h*P.d)^2=(h*P.e)^2+(h*P.f)^2 := by
   have e := congrArg (fun z => h^2*z) P.heq
   grind
 exact cone_add V hV (h*P.d) (h*P.e) (h*P.f) (mul_pos hh P.hd) h2

/-- For X=x+iy in H sum the imaginary parts of the partial fractions. -/
def expansion (x y : R) : List (Pole R) → Vec R
 | [] => ⟨y,0,0⟩
 | P :: L => addPole x y P (expansion x y L)

theorem cone_expansion (x y : R) (hy : 0 < y) (L : List (Pole R)) :
 cone (expansion x y L) := by
 induction L with
 | nil =>
    have h := mul_pos hy hy
    simp only [expansion, cone]
    grind
 | cons P L ih => exact cone_addPole x y hy P _ ih

/-- br,cr are real parts of b,c. z+i h=a+w is the denominator.
    This expression is Im(a-(b²+c²)/(a+w)). -/
def output (V : Vec R) (br cr z h : R) :=
 V.u - (2*z*(br*V.v+cr*V.t) - h*(br^2+cr^2-V.v^2-V.t^2))/(z^2+h^2)

theorem completion (V : Vec R) (br cr z h : R) (hh : 0 < h) :
 output V br cr z h * ((z^2+h^2)*h) =
 (V.u*h-V.v^2-V.t^2)*(z^2+h^2) + (br*h-V.v*z)^2 + (cr*h-V.t*z)^2 := by
 have hz : 0 ≤ z^2 := sq_nonneg
 have h2 := mul_pos hh hh
 have h3 := quotient_eq (2*z*(br*V.v+cr*V.t) - h*(br^2+cr^2-V.v^2-V.t^2))
                        (z^2+h^2) (by grind)
 have h4 := congrArg (fun r => r*h) h3
 unfold output
 grind

theorem output_pos (V : Vec R) (hV : cone V) (br cr z h : R) (hh : V.u ≤ h) :
 0 < output V br cr z h := by
 have hi : 0 < h := by have := hV.1; grind
 have hx : 0 ≤ z^2 := sq_nonneg
 have hy := mul_pos hi hi
 have hz : 0 < z^2+h^2 := by grind
 apply cancel_pos _ _ (mul_pos hz hi)
 rw [completion _ _ _ _ _ hi]
 have hv := hV.2
 have hu := mul_nonneg (show 0 ≤ V.u by have := hV.1; grind)
                       (show 0 ≤ h-V.u by grind)
 have hp := mul_pos (show 0 < V.u*h-V.v^2-V.t^2 by grind) hz
 have he : 0 ≤ (br*h-V.v*z)^2 := sq_nonneg
 have hf : 0 ≤ (cr*h-V.t*z)^2 := sq_nonneg
 grind

theorem pick_gluing (x y : R) (hy : 0 < y) (L : List (Pole R))
 (br cr z w : R) (hw : 0 ≤ w) :
 0 < (expansion x y L).u+w ∧
 0 < output (expansion x y L) br cr z ((expansion x y L).u+w) := by
 have hV := cone_expansion x y hy L
 have := hV.1
 exact ⟨by grind, output_pos _ hV br cr z _ (by grind)⟩

end PickCone
#print axioms PickCone.cone_expansion
#print axioms PickCone.completion
#print axioms PickCone.pick_gluing

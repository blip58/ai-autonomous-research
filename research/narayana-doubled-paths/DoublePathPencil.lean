/-
Kernel-checkable algebra/order certificate for doubled-edge paths.
No external package required. Tested with Lean 4.35.0.
The transfer derivation from lattice points, existence of real nodes,
trigonometric location, root counting, and Newton are paper arguments.
-/
import Std
open Lean.Grind Std Lean.Grind.OrderedRing
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
namespace DoublePath
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

section Recurrence
variable {F : Type} [CommRing F]

/-- α + w z, over (1+b z)(1−2c z+z²).  Abstract U_{−1}=0. -/
def U (c : F) : Nat → F
 | 0 => 1
 | 1 => 2*c
 | n+2 => 2*c*U c (n+1) - U c n

def Q (c b α w : F) : Nat → F
 | 0 => α
 | n+1 => α*U c (n+1) + w*U c n - b*Q c b α w n

theorem coefficient_formula (c b α w : F) (n : Nat) :
 (1+2*c*b+b^2) * Q c b α w (n+1) =
 (α+2*c*α*b+w*b)*U c (n+1) + (w-α*b)*(U c n + (-b)^(n+2)) := by
 induction n with
 | zero => simp only [Q, U]; grind
 | succ n ih =>
    rw [Q, U, Semiring.pow_succ (-b) (n+2)]
    grind

/-- Consistency with the order-three recurrence from the cubic. -/
theorem cubic_recurrence (c b α w : F) (n : Nat) :
 Q c b α w (n+3) + (b-2*c)*Q c b α w (n+2) +
   (1-2*c*b)*Q c b α w (n+1) + b*Q c b α w n = 0 := by
 rw [Q, Q, Q, U, U]
 grind

theorem at_zero (c b α w : F) (n : Nat) (hu : U c (n+1)=0) :
 (1+2*c*b+b^2) * Q c b α w (n+1) =
 (w-α*b)*(U c n + (-b)^(n+2)) := by
 rw [coefficient_formula, hu]; grind
end Recurrence

section Transfer
variable {K : Type} [CommRing K]

structure Triple (F : Type) where
  a : F
  b : F
  d : F

def transition (y : K) (v : Triple K) : Triple K :=
 ⟨(y+1)*v.a+y*v.b+v.d,
  (y+3)*v.a+(y+1)*v.b+v.d,
  (y^2+6*y+2)*v.a+(y^2+3*y)*v.b+(y+1)*v.d⟩

def pathVec (y : K) : Nat → Triple K
 | 0 => ⟨1,1,y+1⟩
 | n+1 => transition y (pathVec y n)

def path (y h : K) (n : Nat) := (pathVec y n).a + h*(pathVec y n).b

theorem path_cubic (y h : K) (n : Nat) :
 path y h (n+3) - 3*(1+y)*path y h (n+2) +
 (1-6*y)*path y h (n+1) + path y h n = 0 := by
 unfold path
 rw [pathVec, pathVec, pathVec]
 simp only [transition]
 grind

theorem path_base (y h : K) :
 path y h 0 = 1+h ∧
 path y h 1 - 3*(1+y)*path y h 0 = 2*h-1 ∧
 path y h 2 - 3*(1+y)*path y h 1 + (1-6*y)*path y h 0 = 0 := by
 simp only [path, pathVec, transition]
 grind

def W (r s h : K) (n : Nat) := r^n * path (-s) h n

theorem W_base (r s h : K) :
 W r s h 0 = 1+h ∧
 W r s h 1 + ((-3+3*s)*r)*W r s h 0 = (2*h-1)*r ∧
 W r s h 2 + ((-3+3*s)*r)*W r s h 1 + ((1+6*s)*r^2)*W r s h 0 = 0 := by
 have e := path_base (-s) h
 unfold W
 grind

theorem W_cubic (r s h : K) (n : Nat) :
 W r s h (n+3) + ((-3+3*s)*r)*W r s h (n+2) +
 ((1+6*s)*r^2)*W r s h (n+1) + r^3*W r s h n = 0 := by
 have e := path_cubic (-s) h n
 have d := congrArg (fun a => r^n*r^3 * a) e
 unfold W
 rw [Semiring.pow_succ r (n+2), Semiring.pow_succ r (n+1), Semiring.pow_succ r n]
 grind

theorem Q_base (c b α w : K) :
 Q c b α w 0 = α ∧
 Q c b α w 1 + (b-2*c)*Q c b α w 0 = w ∧
 Q c b α w 2 + (b-2*c)*Q c b α w 1 + (1-2*c*b)*Q c b α w 0 = 0 := by
 simp only [Q,U]
 grind

private theorem cancel₁ {a a' b : K} (hp : a+b=a'+b) : a=a' := by grind
private theorem cancel₂ {a a' b d : K} (hp : a+b+d=a'+b+d) : a=a' := by grind
private theorem cancel₃ {a a' b d e : K} (hp : a+b+d+e=a'+b+d+e) : a=a' := by grind
theorem representation (r s h c : K)
 (h1 : (-3+3*s)*r=r^3-2*c)
 (h2 : (1+6*s)*r^2=1-2*c*r^3) (n : Nat) :
 W r s h n = Q c (r^3) (1+h) ((2*h-1)*r) n := by
 let H := fun i => W r s h i = Q c (r^3) (1+h) ((2*h-1)*r) i
 suffices e : H n ∧ H (n+1) ∧ H (n+2) from e.1
 induction n with
 | zero =>
    have e := W_base r s h
    rw [h1,h2] at e
    have f := Q_base c (r^3) (1+h) ((2*h-1)*r)
    have e0 := e.1.trans f.1.symm
    have e1 := e.2.1.trans f.2.1.symm
    rw [e0] at e1
    have e1' := cancel₁ e1
    have e2 := e.2.2.trans f.2.2.symm
    rw [e0,e1'] at e2
    exact ⟨e0,e1',cancel₂ e2⟩
 | succ n ih =>
    refine ⟨ih.2.1,ih.2.2,?_⟩
    have e := W_cubic r s h n
    rw [h1,h2,ih.1,ih.2.1,ih.2.2] at e
    have f := cubic_recurrence c (r^3) (1+h) ((2*h-1)*r) n
    exact cancel₃ (e.trans f.symm)

/-- The 3×3 transfer before reversing the gamma polynomial. -/
def rawStep (x : K) (v : Triple K) : Triple K :=
 ⟨(1+x)*v.a + v.b + v.d,
   (1+3*x)*v.a + (1+x)*v.b + v.d,
   (1+6*x+2*x^2)*v.a + (1+3*x)*v.b + (1+x)*v.d⟩

def rawVec (x : K) : Nat → Triple K
 | 0 => ⟨1,1,1+x⟩
 | n+1 => rawStep x (rawVec x n)

def scale (y z : K) (v : Triple K) : Triple K :=
 ⟨z*v.a, z*v.b, z*y*v.d⟩

theorem scale_step (x y z : K) (v : Triple K) (h : x*y=1) :
    scale y (z*y) (rawStep x v) = transition y (scale y z v) := by
 simp only [scale,rawStep,transition,Triple.mk.injEq]
 grind

theorem reversal (x y : K) (n : Nat) (h : x*y=1) :
    pathVec y n = scale y (y^n) (rawVec x n) := by
 induction n with
 | zero =>
   simp only [pathVec,rawVec,scale,Triple.mk.injEq]
   grind
 | succ n ih =>
   rw [pathVec,rawVec,Semiring.pow_succ,ih,scale_step _ _ _ _ h]

theorem path_reverse (x y h : K) (n : Nat) (hxy : x*y=1) :
    path y h n = y^n * ((rawVec x n).a + h*(rawVec x n).b) := by
 rw [path, reversal _ _ _ hxy]
 simp only [scale]
 grind

end Transfer

def cn (x : R) := 2*x^4 + 7*x^2 - 1
def cd (x : R) := 4*x - 2*x^3
def sn (x : R) := 1 - x^2 - 3*x^4 - x^6
def sd (x : R) := 3*x^2*(2-x^2)


theorem factor_identity (r c s z : R) :
 r*(2-r^2) * (1 + (-3+3*s)*(r*z) + (1+6*s)*(r*z)^2 + (r*z)^3
                 - (1+r^3*z)*(1-2*c*z+z^2)) =
 (cd r*c-cn r + (sd r*s-sn r))*z +
 r*(r^2*(cd r*c-cn r)+2*(sd r*s-sn r))*z^2 := by
 unfold cd cn sd sn; grind

theorem C_compare (x y : R) :
 cn y * cd x - cn x * cd y =
 2*(y-x)*(2-x^2-y^2+x*y*(4*x^2+4*y^2+13+x*y*(11-2*x*y))) := by
 unfold cn cd; grind

theorem S_compare (x y : R) :
 sn x * sd y - sn y * sd x =
 3*(y-x)*(x+y)*(2-x^2-y^2+(x*y)^2*(2*x^2+2*y^2+7-(x*y)^2)) := by
 unfold sn sd; grind

theorem sq_bd (r : R) (hr : 0<r) (hrb : 8*r<5) :
 0<r^2 ∧ 5*r^2<2 ∧ 0<r^3 ∧ r^3<r ∧ 2*r^3<r := by
 have h1 := mul_lt_mul_of_pos_right hrb hr
 have h2 := mul_pos hr hr
 have h3 := mul_lt_mul_of_pos_right h1 hr
 have h4 := mul_pos h2 hr
 have h5 : 5*r^2<2 := by grind
 have h6 := mul_lt_mul_of_pos_right h5 hr
 grind

theorem admissible (r : R) (hr : 0<r) (hrb : 8*r<5) :
 0<cd r ∧ 0<sd r ∧ 0<sn r := by
 obtain ⟨h2,h3,h4,h5,_⟩ := sq_bd r hr hrb
 have h6 := mul_lt_mul_of_pos_right h3 h2
 have h7 := mul_pos (show 0<1+r^2 by grind) (show 0<1-2*r^2-r^4 by grind)
 have h8 := mul_pos h2 (show 0<2-r^2 by grind)
 unfold cd sd sn; grind

theorem scaled_factorization (r c s z : R)
 (hr : 0 < r) (hrb : 8*r<5) (hC : cd r*c=cn r) (hS : sd r*s=sn r) :
 1 + (-3+3*s)*(r*z) + (1+6*s)*(r*z)^2 + (r*z)^3 =
 (1+r^3*z)*(1-2*c*z+z^2) := by
 have h := factor_identity r c s z
 rw [hC,hS] at h
 have v : 0 < r*(2-r^2) := mul_pos hr (by have := sq_bd r hr hrb; grind)
 generalize (1 + (-3+3*s)*(r*z) + (1+6*s)*(r*z)^2 + (r*z)^3) = a at h ⊢
 generalize (1+r^3*z)*(1-2*c*z+z^2) = b at h ⊢
 have he : r*(2-r^2) * (a-b)=0 := by rw [h]; grind
 have hz : a-b=0 := by
  by_cases hp : 0 < a-b
  · have hv := mul_pos v hp; rw [he] at hv; grind
  by_cases hn : a-b < 0
  · have hv := mul_lt_mul_of_pos_left hn v; rw [he] at hv; grind
  grind
 grind

theorem strict_cross (x y : R) (hx : 0<x) (h : x<y) (hyb : 8*y<5) :
 cn x * cd y < cn y * cd x ∧ sn y * sd x < sn x * sd y := by
 have hy : 0<y := by grind
 obtain ⟨hxx,hxxb,_,_,_⟩ := sq_bd x hx (by grind)
 obtain ⟨hyy,hyyb,_,_,_⟩ := sq_bd y hy hyb
 have hxy := mul_pos hx hy
 have hxyb : x*y<1 := by
   have := mul_lt_mul_of_pos_right h hy
   grind
 have hxy2 := mul_pos hxy hxy
 have hxy2b := mul_lt_mul_of_pos_right hxyb hxy
 have hck := mul_pos hxy (show 0<11-2*x*y by grind)
 have hct := mul_pos hxy (show 0<4*x^2+4*y^2+13+x*y*(11-2*x*y) by grind)
 have hst := mul_pos (show 0<(x*y)^2 by grind) (show 0<2*x^2+2*y^2+7-(x*y)^2 by grind)
 constructor
 · have e : 0 < cn y * cd x - cn x * cd y := by
    rw [C_compare]
    exact mul_pos (by grind) (by grind)
   grind
 · have e : 0 < sn x * sd y - sn y * sd x := by
    rw [S_compare]
    exact mul_pos (mul_pos (by grind) (by grind)) (by grind)
   grind

theorem ratio_order (a b c d A B : R) (hb : 0<b) (hd : 0<d)
    (ha : b*A=a) (hc : d*B=c) (h : a*d < c*b) : A<B := by
 rw [←ha, ←hc] at h
 have he : b*d*A < b*d*B := by
   rw [show b*d*A=b*A*d by grind, show b*d*B=d*B*b by grind]; exact h
 have hp := mul_pos hb hd
 by_cases hba : B<A
 · have := mul_lt_mul_of_pos_left hba hp; grind
 by_cases heq : B=A
 · rw [heq] at he; grind
 grind

theorem strict_monotonicity (x y c₁ c₂ s₁ s₂ : R)
    (hx : 0<x) (h : x<y) (hyb : 8*y<5)
    (hc₁ : cd x*c₁=cn x) (hc₂ : cd y*c₂=cn y)
    (hs₁ : sd x*s₁=sn x) (hs₂ : sd y*s₂=sn y) :
    c₁<c₂ ∧ s₂<s₁ := by
 obtain ⟨cx,sx,_⟩ := admissible x hx (by grind)
 obtain ⟨cy,sy,_⟩ := admissible y (by grind) hyb
 have e := strict_cross x y hx h hyb
 exact ⟨ratio_order _ _ _ _ _ _ cx cy hc₁ hc₂ e.1,
        ratio_order _ _ _ _ _ _ sy sx hs₂ hs₁ e.2⟩

theorem admissible_s_positive (r s : R) (hr : 0<r) (hrb : 8*r<5)
   (hs : sd r*s = sn r) : 0<s := by
 obtain ⟨_,hd,hn⟩ := admissible r hr hrb
 by_cases h : s < 0
 · have hx := mul_lt_mul_of_pos_left h hd
   rw [hs] at hx; grind
 by_cases he : s=0
 · rw [he] at hs; grind
 grind

theorem cheb_norm {K : Type} [CommRing K] (c : K) (n : Nat) :
   U c (n+1)^2+U c n^2-2*c*U c (n+1)*U c n=1 := by
 induction n with
 | zero => simp only [U]; grind
 | succ n ih => rw [U]; grind

theorem neg_power_bound (b : R) (hb : 0<b) (hb1 : b<1) (n : Nat) :
  -1<(-b)^(n+1) ∧ (-b)^(n+1)<1 := by
 induction n with
 | zero => grind
 | succ n ih =>
   have hL := mul_lt_mul_of_pos_right ih.1 hb
   have hU := mul_lt_mul_of_pos_right ih.2 hb
   rw [Semiring.pow_succ (-b) (n+1)]
   grind

theorem delta_positive (c b : R) (hc : -1≤c) (hb : 0<b) (hb1 : b<1) :
  0<1+2*c*b+b^2 := by
 have h := mul_pos (show 0<1-b by grind) (show 0<1-b by grind)
 by_cases h0 : c= -1
 · rw [h0]; grind
 have h1 := mul_lt_mul_of_pos_right (show -1<c by grind) hb
 grind

theorem signed_bracket (c b : R) (hb : 0<b) (hb1 : b<1) (n : Nat) (hu : U c (n+1)=0) :
 0 < (U c n + (-b)^(n+2))*U c n := by
 have e := cheb_norm c n
 rw [hu] at e
 have u2 : U c n ^2=1 := by grind
 have p := neg_power_bound b hb hb1 (n+1)
 have hpm : U c n = 1 ∨ U c n = -1 := by grind
 rcases hpm with h | h <;> rw [h] <;> grind

theorem transfer_positive (x y : R) (hx : 0<x) (h : 0<x*y) : 0<y := by
 by_cases he : y=0
 · rw [he] at h; grind
 by_cases hneg : y<0
 · have := mul_lt_mul_of_pos_left hneg hx; grind
 grind

theorem two_endpoint_signs (c r : R) (n : Nat) (hr : 0<r) (hrb : 8*r<5)
    (hc : -1≤c) (hu : U c (n+1)=0) :
    Q c (r^3) 1 (-r) (n+1)*U c n < 0 ∧
    0 < Q c (r^3) 2 r (n+1)*U c n := by
 obtain ⟨_,_,hb,hbr,hbr2⟩ := sq_bd r hr hrb
 have hb1 : r^3 < 1 := by grind
 have hd := delta_positive c (r^3) hc hb hb1
 have hk := signed_bracket c (r^3) hb hb1 n hu
 constructor
 · have e := at_zero c (r^3) 1 (-r) n hu
   have j := mul_pos (show 0<r+r^3 by grind) hk
   have x := congrArg (fun a : R => a * U c n) e
   have hn : 0 < -(Q c (r^3) 1 (-r) (n+1)*U c n) :=
     transfer_positive _ _ hd (by grind)
   grind
 · have e := at_zero c (r^3) 2 r n hu
   have j := mul_pos (show 0<r-2*r^3 by grind) hk
   have x := congrArg (fun a : R => a * U c n) e
   exact transfer_positive _ _ hd (by grind)

private theorem recover (a d b g : R)
    (hp : 1+a+d+g=(1+g)*(1-b+1))
    (hn : 1-a+d-g=(1-g)*(1+b+1)) :
    a=g-b ∧ d=1-b*g := by grind

theorem cubic_coefficients (r c s : R)
    (hr : 0 < r) (hrb : 8*r<5) (hC : cd r*c=cn r) (hS : sd r*s=sn r) :
    (-3+3*s)*r=r^3-2*c ∧ (1+6*s)*r^2=1-2*c*r^3 := by
 have hp := scaled_factorization r c s 1 hr hrb hC hS
 have hn := scaled_factorization r c s (-1) hr hrb hC hS
 clear hC hS hr hrb
 apply recover _ _ (2*c) (r^3)
 · grind
 · grind

private theorem pow_positive (r : R) (hr : 0<r) (n : Nat) : 0<r^n := by
 induction n with
 | zero => grind
 | succ n ih => rw [Semiring.pow_succ]; exact mul_pos ih hr

private theorem drop_scalar (z p t u : R) (hz : 0<z) (hp : (z*p)*u<0) (ht : 0<(z*t)*u) :
 p*u<0 ∧ 0<t*u := by
 have hn := transfer_positive z (-(p*u)) hz (by grind)
 have hj := transfer_positive z (t*u) hz (by grind)
 grind

/-- Both signs at Chebyshev nodes for arbitrary path length.
    h=0: m doubled edges. h=1: m doubled edges, then one unit edge. -/
theorem path_signs (r c s : R) (n : Nat)
    (hr : 0<r) (hrb : 8*r<5) (hc : -1≤c)
    (hC : cd r*c=cn r) (hS : sd r*s=sn r) (hu : U c (n+1)=0) :
 path (-s) 0 (n+1)*U c n < 0 ∧ 0 < path (-s) 1 (n+1)*U c n := by
 obtain ⟨h1,h2⟩ := cubic_coefficients r c s hr hrb hC hS
 have e := representation r s 0 c h1 h2 (n+1)
 have f := representation r s 1 c h1 h2 (n+1)
 rw [show (1:R)+0=1 by grind, show (2*0-1)*r = -r by grind] at e
 rw [show (1:R)+1=2 by grind, show (2*1-1)*r=r by grind] at f
 have v := two_endpoint_signs c r n hr hrb hc hu
 rw [←e,←f] at v
 exact drop_scalar (r^(n+1)) _ _ _ (pow_positive r hr (n+1)) v.1 v.2


/-- A general real pencil: it is three times the coefficient of
   (1+λt)/D_y(t); the multiplier avoids division, with λ named v. -/
def pencil {K : Type} [CommRing K] (y v : K) (m : Nat) :=
   (1-2*v)*path y 0 m + (1+v)*path y 1 m

theorem Q_linear {K : Type} [CommRing K] (c b r v : K) (m : Nat) :
 (1-2*v)*Q c b 1 (-r) m + (1+v)*Q c b 2 r m = 3*Q c b 1 (v*r) m := by
 induction m with
 | zero => simp only [Q]; grind
 | succ n ih =>
   rw [Q,Q,Q]
   grind

theorem pencil_scaled (r c s v : R) (m : Nat)
    (hr : 0<r) (hrb : 8*r<5)
    (hC : cd r*c=cn r) (hS : sd r*s=sn r) :
    r^m*pencil (-s) v m = 3*Q c (r^3) 1 (v*r) m := by
 obtain ⟨h1,h2⟩ := cubic_coefficients r c s hr hrb hC hS
 have e := representation r s 0 c h1 h2 m
 have f := representation r s 1 c h1 h2 m
 rw [show (1:R)+0=1 by grind, show (2*0-1)*r = -r by grind] at e
 rw [show (1:R)+1=2 by grind, show (2*1-1)*r=r by grind] at f
 rw [←Q_linear c (r^3) r v m, ←e, ←f]
 unfold W pencil
 grind

private theorem sign_of_prod (p x t z : R) (hp : 0<p) (ht : 0<t)
    (h : p*x=z*t) :
    (z<0 → x<0) ∧ (z=0 → x=0) ∧ (0<z → 0<x) := by
 have a : z<0 → x<0 := by
   intro hz
   have j := mul_lt_mul_of_pos_right hz ht
   have k := transfer_positive p (-x) hp (by grind)
   grind
 have b : 0<z → 0<x := by
   intro hz
   apply transfer_positive p x hp
   rw [h]; exact mul_pos hz ht
 refine ⟨a,?_,b⟩
 intro hz
 rw [hz] at h
 by_cases hn : x<0
 · have := mul_lt_mul_of_pos_left hn hp; grind
 by_cases hj : 0<x
 · have := mul_pos hp hj; grind
 grind

/-- Exact node sign for any real member of the cubic pencil. -/
theorem pencil_signs (r c s v : R) (n : Nat) (hr : 0<r) (hrb : 8*r<5)
    (hc : -1≤c) (hC : cd r*c=cn r) (hS : sd r*s=sn r) (hu : U c (n+1)=0) :
 (v<r^2 → pencil (-s) v (n+1)*U c n < 0) ∧
 (v=r^2 → pencil (-s) v (n+1)*U c n = 0) ∧
 (r^2<v → 0 < pencil (-s) v (n+1)*U c n) := by
 obtain ⟨_,_,hb,hbr,_⟩ := sq_bd r hr hrb
 have hb1 : r^3 < 1 := by grind
 have hd := delta_positive c (r^3) hc hb hb1
 have hk := signed_bracket c (r^3) hb hb1 n hu
 have hpos := mul_pos hd (pow_positive r hr (n+1))
 have hpos₂ := mul_pos (show 0<3*r by grind) hk
 have key : ((1 + 2*c*r^3 + (r^3)^2) * r^(n+1)) * (pencil (-s) v (n+1)*U c n) =
            (v-r^2)*((3*r)*((U c n+(-(r^3 : R) : R)^(n+2))*U c n)) := by
   have e := pencil_scaled r c s v (n+1) hr hrb hC hS
   have f := at_zero c (r^3) 1 (v*r) n hu
   calc
    _ = 3 * ((1 + 2*c*r^3 + (r^3)^2) * Q c (r^3) 1 (v*r) (n+1))*U c n := by
        rw [show (1+2*c*r^3+(r^3)^2)*r^(n+1)*(pencil (-s) v (n+1)*U c n) =
            (1+2*c*r^3+(r^3)^2)*(r^(n+1)*pencil (-s) v (n+1))*U c n by grind, e]
        grind
    _ = _ := by rw [f]; grind
 have aux := sign_of_prod _ _ _ _ hpos hpos₂ key
 exact ⟨fun hv => aux.1 (by grind),fun hv => aux.2.1 (by grind),fun hv => aux.2.2 (by grind)⟩

#print axioms pencil_signs

#print axioms path_reverse
#print axioms path_signs
#print axioms scaled_factorization
#print axioms strict_monotonicity
#print axioms admissible_s_positive
#print axioms path_cubic
#print axioms coefficient_formula
end DoublePath

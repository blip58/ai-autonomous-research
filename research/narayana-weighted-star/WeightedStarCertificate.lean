import Std

/-! Finite, integer-only evaluation of a Laguerre obstruction for a weighted star.
Index p/q is the rational evaluation point. Each entry of degree d stores
(q^d f, q^(d-1) f', q^(d-2) f'') at p/q. -/

/-
The algebraic link to the Narayana polynomial and the no-carry estimate
are paper arguments. This file checks the concrete integer expression.

For η_d(t)=sum_j (-1)^j Catalan_j choose(d,2j) t^(d-2j), let
 B(z)=sum_{i=0}^{11} η_{11-i} z^i, C(z)=η_15+η_14 z,
 E(z)=sum_{j=0}^{365} η_{365-j} z^j.
The desired signed polynomial is [z^365] B(z)^15 C(z)^200 E(z).
Pack all three components as signed integers at radix R=2^32768.

The total η degree of every summand is at most 3165 + 365 = 3530.
At p=257,q=32, the absolute scaled η_d is bounded by
(p + 2q)^d < 2^(9d) for d>0, by Catalan_j <= 4^j.
Scaled derivatives of order 1 and 2 cost at most factors 3530
and 3530^2 per product by Leibniz's rule. Fewer than 2^269 terms
(12^15 * 2^200 * 366) occur even before grouping by z-degree.
Hence every signed digit is < 2^(9*3530 + 24 + 269) = 2^32063 in
absolute value. In particular the lower-order digits contribute less
than half a unit at position 365, so rounding then taking the balanced
residue modulo R recovers exactly the central coefficient.
-/

namespace Star

structure Jet where
  v : Int
  d : Int
  s : Int

def zero : Jet := ⟨0,0,0⟩
def one : Jet := ⟨1,0,0⟩
def add (a b : Jet) : Jet := ⟨a.v+b.v, a.d+b.d, a.s+b.s⟩
def mul (a b : Jet) : Jet :=
  ⟨a.v*b.v, a.d*b.v+a.v*b.d, a.s*b.v + 2*a.d*b.d + a.v*b.s⟩

/-- [η_n, η_(n−1), …, η_0] as jets at p/q. -/
def etas (p q : Int) : Nat → List Jet
  | 0 => [one]
  | n+1 =>
    let xs := etas p q n
    let a := xs.headD zero
    let b := xs.tail.headD zero
    let d : Int := n
    let c := ((2*d+3)*p*a.v - d*(p*p + 4*q*q)*b.v)/(d+3)
    ⟨c,(d+1)*a.v,(d+1)*d*b.v⟩ :: xs


def pair (r : Int) : List Jet → List Jet
  | [] => []
  | [a] => [a]
  | a::b::xs => ⟨a.v+r*b.v, a.d+r*b.d, a.s+r*b.s⟩ :: pair r xs

def combine : Nat → Int → List Jet → Jet
  | 0, _, xs => xs.headD zero
  | n+1, r, xs => match xs with
    | [] => zero
    | [a] => a
    | _::_::_ => combine n (r*r) (pair r xs)

def pack (r : Int) (xs : List Jet) : Jet := combine xs.length r xs

def pow (a : Jet) : Nat → Jet
  | 0 => one
  | n+1 =>
    let b := pow a ((n+1)/2)
    let c := mul b b
    if (n+1)%2 = 0 then c else mul c a
termination_by n => n

/-- Balanced Kronecker substitution. All coefficients are strictly below
half the radix in absolute value, so rounding recovers the requested one. -/
def unpack (r s : Int) (x : Int) : Int := ((x+s/2)/s+r/2)%r - r/2

def eval (k m n l : Nat) (p q : Int) : Jet :=
  let r : Int := ((2:Nat)^512)^64
  let s : Int := (r.toNat)^(k*m+l)
  let b := pack r (etas p q m)
  let c := pack r ((etas p q (n+1)).take 2)
  let e := pack r (etas p q (k*m+l))
  let h := mul (mul (pow b k) (pow c l)) e
  ⟨unpack r s h.v, unpack r s h.d, unpack r s h.s⟩

def violation (k m n l : Nat) (p q : Int) : Prop :=
  let z := eval k m n l p q
  z.v * z.s > z.d * z.d

end Star

set_option maxRecDepth 300000
set_option maxHeartbeats 5000000
theorem weighted_star_laguerre_witness :  Star.violation 15 11 14 200 257 32 := by
  unfold Star.violation
  decide +kernel
#print axioms weighted_star_laguerre_witness


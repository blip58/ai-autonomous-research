import Lean
import Std

namespace CollatzCertificates

/-- Accelerated Collatz map. Odd steps include one division by two. -/
def T (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2

def iter (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => iter (T n) t

def coeff (n : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => (if n%2=0 then 1 else 3)*coeff (T n) t

theorem step_shift (n q : Nat) :
    T (n+2*q)=T n+(if n%2=0 then 1 else 3)*q := by
  have hm : (n+2*q)%2=n%2 := by omega
  unfold T
  rw [hm]
  split <;> simp <;> omega

/-- Exact affine lifting along an entire residue class, not a
    finite verification of individual starting values. -/
theorem affine_lift (n t q : Nat) :
    iter (n+2^t*q) t=iter n t+coeff n t*q := by
  induction t generalizing n q with
  | zero => simp [iter,coeff]
  | succ t ih =>
    have hp : 2^(t+1)*q=2*(2^t*q) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hp]
    simp only [iter,coeff,step_shift]
    by_cases h : n%2=0
    · simp only [h,if_true,Nat.one_mul]
      exact ih (T n) q
    · simp only [h,if_false]
      have he : 3*(2^t*q)=2^t*(3*q) := by ac_rfl
      rw [he,ih (T n) (3*q)]
      congr 1
      ac_rfl

def cert (n t : Nat) : Bool :=
  decide (coeff n t < 2^t ∧ iter n t < n)

theorem cert_descends (n t q : Nat) (h : cert n t=true) :
    iter (n+2^t*q) t < n+2^t*q := by
  have hh : coeff n t < 2^t ∧ iter n t < n := by
    simpa [cert] using h
  have hc := Nat.mul_le_mul_right q (Nat.le_of_lt hh.1)
  rw [affine_lift]
  omega

/-- A stronger certificate handles residues 0 and 1 and other small
    representatives whose own trajectories have not yet strictly descended.
    The minimum lift q=1 is tested; all larger lifts inherit descent. -/
def liftedCert (n t : Nat) : Bool :=
  decide (coeff n t < 2^t ∧ iter n t+coeff n t < n+2^t)

theorem lifted_descends (n t q : Nat) (hq : 1≤q)
    (h : liftedCert n t=true) :
    iter (n+2^t*q) t < n+2^t*q := by
  have hh : coeff n t < 2^t ∧ iter n t+coeff n t < n+2^t := by
    simpa [liftedCert] using h
  have hc := Nat.mul_le_mul_right (q-1) (Nat.le_of_lt hh.1)
  have he : q-1+1=q := by omega
  have ha : coeff n t*(q-1)+coeff n t=coeff n t*q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one,he]
  have hb : 2^t*(q-1)+2^t=2^t*q := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,he]
  rw [affine_lift]
  omega

/-- At scale 2^s, seek a certified descent of length at most s.
    Representatives are lifted by at least one period. -/
def good (s a : Nat) : Bool :=
  (List.range (s+1)).any (fun t => liftedCert (a+2^s) t)

theorem shift_period (n s t q : Nat) (ht : t≤s)
    (h : liftedCert n t=true) :
    iter (n+2^s*(q+1)) t < n+2^s*(q+1) := by
  have he : t+(s-t)=s := by omega
  have hp : 2^s=2^t*2^(s-t) := by
    rw [← Nat.pow_add,he]
  have hq : 1≤2^(s-t)*(q+1) := by
    have hpos : 0<2^(s-t) := Nat.pow_pos (by decide)
    have hpos' : 0<q+1 := by omega
    have := Nat.mul_pos hpos hpos'
    omega
  rw [hp,Nat.mul_assoc]
  exact lifted_descends n t _ hq h

/-- Every certified residue represents infinitely many starting values.
    Here the representative is 2^s+a, so its own descent follows from
    a second direct check when q=0; this theorem covers all higher lifts. -/
theorem good_residue_descends (s a q : Nat) (h : good s a=true) :
    ∃ t, t≤s ∧ iter (a+2^s+2^s*(q+1)) t < a+2^s+2^s*(q+1) := by
  obtain ⟨t,ht,hc⟩ := List.any_eq_true.mp h
  have ht' : t≤s := by
    have hh := List.mem_range.mp ht
    omega
  exact ⟨t,ht',shift_period (a+2^s) s t q ht' hc⟩

def coverage (s : Nat) : Nat := ((List.range (2^s)).filter (good s)).length

-- Exact finite certificate count; evaluate with kernel reduction.
#eval coverage 12
#print axioms affine_lift
#print axioms lifted_descends
#print axioms good_residue_descends
end CollatzCertificates

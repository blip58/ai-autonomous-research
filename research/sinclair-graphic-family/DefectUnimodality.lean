import Std
namespace Sinclair
def B : Nat → Nat → Nat
 | 0, 0 => 1
 | 0, _+1 => 0
 | _+1, 0 => 1
 | n+1, k+1 => B n k + B n (k+1)
@[simp] theorem B_zero (n : Nat) : B n 0 = 1 := by cases n <;> rfl
theorem B_overshoot (n k : Nat) (h : n < k) : B n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [B]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change B n k + B n (k+1) = 0
      rw [ih k (by omega), ih (k+1) (by omega)]

theorem B_one (n : Nat) : B n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change B n 0 + B n 1 = n + 1
    rw [B_zero, ih, Nat.add_comm]

theorem ratio (n k : Nat) : (k+1) * B n (k+1) = (n-k) * B n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [B]
  | succ n ih =>
    cases k with
    | zero => simp [B_one]
    | succ k =>
      by_cases h : k < n
      · change (k+2) * (B n (k+1) + B n (k+2)) =
            ((n+1)-(k+1)) * (B n k + B n (k+1))
        have h1 := ih k
        have h2 := ih (k+1)
        have h3 : n-k = (n-(k+1)) + 1 := by omega
        have h4 : n+1-(k+1) = n-k := by omega
        rw [h4]
        grind
      · rw [B_overshoot (n+1) (k+1+1) (by omega)]
        have hh : n+1-(k+1) = 0 := by omega
        rw [hh]
        simp

theorem rising (n k : Nat) (h : 2*k+1 ≤ n) : B n k ≤ B n (k+1) := by
  have hc : k+1 ≤ n-k := by omega
  have m := Nat.mul_le_mul_right (B n k) hc
  rw [← ratio] at m
  exact Nat.le_of_mul_le_mul_left m (by omega)

theorem falling (n k : Nat) (h : n ≤ 2*k+1) : B n (k+1) ≤ B n k := by
  have hc : n-k ≤ k+1 := by omega
  have m := Nat.mul_le_mul_right (B n k) hc
  rw [← ratio] at m
  exact Nat.le_of_mul_le_mul_left m (by omega)
end Sinclair

namespace Sinclair

def I (m : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => min (B m (k+1)) (B m k)

def pad (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => f k

def defectShift (s k : Nat) : Nat :=
  B s k + s * (I (s-1) k + 2 * pad (I (s-1)) k)

def Up (f : Nat → Nat) (p : Nat) : Prop :=
  ∀ k, k < p → f k ≤ f (k+1)

def Down (f : Nat → Nat) (p : Nat) : Prop :=
  ∀ k, p ≤ k → f (k+1) ≤ f k

def Unimodal (f : Nat → Nat) : Prop := ∃ p, Up f p ∧ Down f p

theorem I_up (m k : Nat) (h : 2*k+1 ≤ m) : I m k ≤ I m (k+1) := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    have h1 := rising m k (by omega)
    have h2 := rising m (k+1) (by omega)
    change min (B m (k+1)) (B m k) ≤ min (B m (k+2)) (B m (k+1))
    rw [Nat.min_eq_right h1, Nat.min_eq_right h2]
    exact h1

theorem I_down (m k : Nat) (hk : k ≥ 1) (h : m+1 ≤ 2*k) : I m (k+1) ≤ I m k := by
  cases k with
  | zero => omega
  | succ k =>
    have h1 := falling m k (by omega)
    have h2 := falling m (k+1) (by omega)
    change min (B m (k+2)) (B m (k+1)) ≤ min (B m (k+1)) (B m k)
    rw [Nat.min_eq_left h1, Nat.min_eq_left h2]
    exact h2

theorem I_mid (a : Nat) : I (2*a) a = I (2*a) (a+1) := by
  cases a with
  | zero => decide
  | succ a =>
    have h1 := rising (2*(a+1)) a (by omega)
    have h2 := falling (2*(a+1)) (a+1) (by omega)
    change min (B (2*(a+1)) (a+1)) (B (2*(a+1)) a) =
      min (B (2*(a+1)) (a+2)) (B (2*(a+1)) (a+1))
    rw [Nat.min_eq_right h1, Nat.min_eq_left h2]
    have h3 := ratio (2*(a+1)) a
    have h4 := ratio (2*(a+1)) (a+1)
    have h5 : 2*(a+1)-a = a+2 := by omega
    have h6 : 2*(a+1)-(a+1) = a+1 := by omega
    rw [h5] at h3
    rw [h6] at h4
    exact Nat.eq_of_mul_eq_mul_left (by omega) (h3.symm.trans h4.symm)

theorem pad_up (f : Nat → Nat) (a : Nat) (h : Up f a) : Up (pad f) (a+1) := by
  intro k hk
  cases k with
  | zero => exact Nat.zero_le _
  | succ j => exact h j (by omega)

theorem pad_down (f : Nat → Nat) (a : Nat) (h : Down f a) : Down (pad f) (a+1) := by
  intro k hk
  cases k with
  | zero => omega
  | succ j => exact h j (by omega)

theorem combine_le (s : Nat) {a b c d e f : Nat}
    (h1 : a ≤ b) (h2 : c ≤ d) (h3 : e ≤ f) :
      a + s*(c+2*e) ≤ b + s*(d+2*f) :=
  Nat.add_le_add h1 (Nat.mul_le_mul_left s (Nat.add_le_add h2 (Nat.mul_le_mul_left 2 h3)))

theorem even_defect (a : Nat) (ha : 1 ≤ a) : Unimodal (defectShift (2*a)) := by
  have up1 : Up (I (2*a-1)) a := fun k hk => I_up _ _ (by omega)
  have dn1 : Down (I (2*a-1)) a := fun k hk => I_down _ _ (by omega) (by omega)
  have up2 := pad_up _ _ up1
  have dn2 := pad_down _ _ dn1
  have up : Up (defectShift (2*a)) a := by
    intro k hk
    exact combine_le _ (rising _ _ (by omega)) (up1 _ hk) (up2 _ (by omega))
  have dn : Down (defectShift (2*a)) (a+1) := by
    intro k hk
    exact combine_le _ (falling _ _ (by omega)) (dn1 _ (by omega)) (dn2 _ hk)
  by_cases h : defectShift (2*a) a ≤ defectShift (2*a) (a+1)
  · refine ⟨a+1, ?_, dn⟩
    intro k hk
    by_cases hka : k < a
    · exact up _ hka
    · have hEq : k=a := by omega
      simpa [hEq] using h
  · refine ⟨a, up, ?_⟩
    intro k hk
    by_cases hka : a+1 ≤ k
    · exact dn _ hka
    · have hEq : k=a := by omega
      have hh := Nat.le_of_lt (Nat.lt_of_not_ge h)
      simpa [hEq] using hh

theorem odd_defect (a : Nat) : Unimodal (defectShift (2*a+1)) := by
  have e : 2*a+1-1=2*a := by omega
  have up1 : Up (I (2*a)) a := fun k hk => I_up _ _ (by omega)
  have dn1 : Down (I (2*a)) (a+1) := fun k hk => I_down _ _ (by omega) (by omega)
  have mid := I_mid a
  have upp : Up (I (2*a)) (a+1) := by
    intro k hk
    by_cases hka : k < a
    · exact up1 _ hka
    · have hEq : k=a := by omega
      simpa [hEq] using Nat.le_of_eq mid
  have dnp : Down (I (2*a)) a := by
    intro k hk
    by_cases hka : a+1 ≤ k
    · exact dn1 _ hka
    · have hEq : k=a := by omega
      simpa [hEq] using Nat.le_of_eq mid.symm
  have up2 := pad_up _ _ up1
  have dn2 := pad_down _ _ dnp
  refine ⟨a+1, ?_, ?_⟩
  · intro k hk
    simp only [defectShift,e]
    exact combine_le _ (rising _ _ (by omega)) (upp _ hk) (up2 _ hk)
  · intro k hk
    simp only [defectShift,e]
    exact combine_le _ (falling _ _ (by omega)) (dn1 _ hk) (dn2 _ hk)

theorem actual_defect_unimodal (s : Nat) (hs : 1 ≤ s) : Unimodal (pad (defectShift s)) := by
  have h : Unimodal (defectShift s) := by
    by_cases hpar : s % 2 = 0
    · have he : s=2*(s/2) := by omega
      have hh : 1 ≤ s/2 := by omega
      simpa only [←he] using even_defect (s/2) hh
    · have ho : s=2*(s/2)+1 := by omega
      simpa only [←ho] using odd_defect (s/2)
  obtain ⟨p,hup,hdn⟩ := h
  exact ⟨p+1,pad_up _ _ hup,pad_down _ _ hdn⟩

#print axioms actual_defect_unimodal
end Sinclair


namespace Sinclair

theorem B_top (n : Nat) : B n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change B n n + B n (n+1)=1
    rw [ih,B_overshoot _ _ (by omega)]

theorem B_refl (n k : Nat) (h : k ≤ n) : B n (n-k)=B n k := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => simpa using B_top (n+1)
    | succ k =>
      by_cases hh : k<n
      · have ns : n+1-(k+1) = (n-(k+1))+1 := by omega
        have nn : (n-(k+1))+1 = n-k := by omega
        rw [ns]
        change B n (n-(k+1)) + B n ((n-(k+1))+1) = B n k + B n (k+1)
        rw [nn, ih (k+1) (by omega), ih k (by omega), Nat.add_comm]
      · have nk : k=n := by omega
        subst k
        simp [B_top]

def BI (n : Nat) (k : Int) : Nat := if k<0 then 0 else B n k.toNat

theorem BI_cast (n k : Nat) : BI n (k:Int)=B n k := by
  have h : ¬ (k:Int)<0 := by omega
  simp [BI,h]

theorem BI_refl (n : Nat) (k : Int) : BI n ((n:Int)-k) = BI n k := by
  by_cases hk : k<0
  · have hh : ¬ (n:Int)-k<0 := by omega
    simp [BI,hk,hh,B_overshoot n ((n:Int)-k).toNat (by omega)]
  · by_cases hh : (n:Int)-k<0
    · simp [BI,hk,hh,B_overshoot n k.toNat (by omega)]
    · simp only [BI,hk,hh,ite_false]
      have ht : ((n:Int)-k).toNat=n-k.toNat := by omega
      rw [ht]
      exact B_refl n k.toNat (by omega)

def II (m : Nat) (k : Int) : Nat := min (BI m k) (BI m (k-1))

theorem II_cast (m k : Nat) : II m (k:Int)=I m k := by
  cases k with
  | zero => simp [II,BI,I]
  | succ k =>
    have hh : ((k+1:Nat):Int)-1=(k:Int) := by omega
    simp only [II,hh,BI_cast,I]

def explicitDefect (s d : Nat) : Nat :=
  BI s ((d:Int)-1) + s*(II (s-1) ((d:Int)-1)+2*II (s-1) ((d:Int)-2))

theorem explicitDefect_eq (s d : Nat) : explicitDefect s d = pad (defectShift s) d := by
  cases d with
  | zero => simp [explicitDefect,BI,II,pad]
  | succ d =>
    have h1 : ((d+1:Nat):Int)-1=(d:Int) := by omega
    have h2 : ((d+1:Nat):Int)-2=(d:Int)-1 := by omega
    simp only [explicitDefect,h1,h2,BI_cast,II_cast,pad,defectShift]
    cases d with
    | zero => simp [II,BI]
    | succ d =>
      have h3 : ((d+1:Nat):Int)-1=(d:Int) := by omega
      rw [h3,II_cast]

def classical (s d : Nat) : Nat :=
  let r : Int := (s:Int)+3
  BI s (r-d) + 6*BI s (r-d-1)+6*BI s (r-d-2)+BI s (r-d-3)
  +s*(BI (s-1) ((d:Int)-1)+3*BI (s-1) ((d:Int)-2)+BI (s-1) ((d:Int)-3))

def weighted (s d : Nat) : Nat :=
  let r : Int := (s:Int)+3
  BI s (r-d) + 6*BI s (r-d-1)+7*BI s (r-d-2)+BI s (r-d-3)
  +s*(BI (s-1) ((d:Int)-1)+3*BI (s-1) ((d:Int)-2)+BI (s-1) ((d:Int)-3)
    +II (s-1) ((d:Int)-1)+2*II (s-1) ((d:Int)-2))

theorem difference (s d : Nat) : weighted s d = classical s d + explicitDefect s d := by
  have hr2 := BI_refl s ((d:Int)-1)
  have he : (s:Int)-((d:Int)-1)=(s:Int)+3-(d:Int)-2 := by omega
  rw [he] at hr2
  simp only [weighted,classical,explicitDefect,←hr2]
  grind

/-- Chahal–Gupta's weighted formula minus the independently derived classical formula
    is unimodal for every parameter s ≥ 1. -/
theorem published_family_formula_unimodal (s : Nat) (hs : 1 ≤ s) :
    Unimodal (fun d => weighted s d - classical s d) := by
  have h := actual_defect_unimodal s hs
  have hf : (fun d => weighted s d - classical s d) = pad (defectShift s) := by
    funext d
    rw [difference, explicitDefect_eq]
    omega
  rw [hf]
  exact h

#print axioms published_family_formula_unimodal
end Sinclair



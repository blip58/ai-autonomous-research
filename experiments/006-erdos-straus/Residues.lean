import Lean
import Std

namespace Egyptian

/-- Exact common-denominator certificate for 4/n = 1/x + 1/y + 1/z. -/
def Solution (n : Nat) : Prop :=
  ∃ x y z D a b c : Nat,
    0<x ∧ 0<y ∧ 0<z ∧ 0<D ∧
    x*a=D ∧ y*b=D ∧ z*c=D ∧ 4*D=n*(a+b+c)

theorem scale {n : Nat} (h : Solution n) (t : Nat) (ht : 0<t) :
    Solution (n*t) := by
  obtain ⟨x,y,z,D,a,b,c,hx,hy,hz,hD,ha,hb,hc,he⟩ := h
  refine ⟨x*t,y*t,z*t,D*t,a,b,c,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Nat.mul_pos hx ht
  · exact Nat.mul_pos hy ht
  · exact Nat.mul_pos hz ht
  · exact Nat.mul_pos hD ht
  · calc
      x*t*a = (x*a)*t := by ac_rfl
      _ = D*t := by rw [ha]
  · calc
      y*t*b = (y*b)*t := by ac_rfl
      _ = D*t := by rw [hb]
  · calc
      z*t*c = (z*c)*t := by ac_rfl
      _ = D*t := by rw [hc]
  · calc
      4*(D*t) = (4*D)*t := by ac_rfl
      _ = (n*(a+b+c))*t := by rw [he]
      _ = (n*t)*(a+b+c) := by ac_rfl

theorem two : Solution 2 := by
  exact ⟨1,2,2,2,2,1,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem three : Solution 3 := by
  exact ⟨1,6,6,6,6,1,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

/-- n=3t+2: denominators t+1, n, n(t+1). -/
theorem mod3_two (t : Nat) : Solution (3*t+2) := by
  let n := 3*t+2
  let u := t+1
  have hn : 0<n := by dsimp [n]; omega
  have hu : 0<u := by dsimp [u]; omega
  have hsum : n+u+1=4*u := by dsimp [n,u]; omega
  refine ⟨u,n,n*u,n*u,n,u,1,hu,hn,Nat.mul_pos hn hu,Nat.mul_pos hn hu,?_,rfl,by simp,?_⟩
  · exact Nat.mul_comm _ _
  · change 4*(n*u)=n*(n+u+1)
    rw [hsum]
    ac_rfl

/-- n=4t+3: denominators t+1, 2n(t+1), 2n(t+1). -/
theorem mod4_three (t : Nat) : Solution (4*t+3) := by
  let n := 4*t+3
  let u := t+1
  have hn : 0<n := by dsimp [n]; omega
  have hu : 0<u := by dsimp [u]; omega
  have hD : 0<2*n*u := Nat.mul_pos (Nat.mul_pos (by decide) hn) hu
  have hsum : 2*n+1+1=4*(2*u) := by dsimp [n,u]; omega
  refine ⟨u,2*n*u,2*n*u,2*n*u,2*n,1,1,hu,hD,hD,hD,?_,by simp,by simp,?_⟩
  · ac_rfl
  · change 4*(2*n*u)=n*(2*n+1+1)
    rw [hsum]
    ac_rfl

/-- n=8t+5: denominators 2(t+1), n(t+1), 2n(t+1). -/
theorem mod8_five (t : Nat) : Solution (8*t+5) := by
  let n := 8*t+5
  let u := t+1
  have hn : 0<n := by dsimp [n]; omega
  have hu : 0<u := by dsimp [u]; omega
  have hD : 0<2*n*u := Nat.mul_pos (Nat.mul_pos (by decide) hn) hu
  have hsum : n+2+1=4*(2*u) := by dsimp [n,u]; omega
  refine ⟨2*u,n*u,2*n*u,2*n*u,n,2,1,Nat.mul_pos (by decide) hu,Nat.mul_pos hn hu,hD,hD,?_,?_,by simp,?_⟩
  · ac_rfl
  · ac_rfl
  · change 4*(2*n*u)=n*(n+2+1)
    rw [hsum]
    ac_rfl

/-- Classical infinite residue-class coverage; not the full conjecture. -/
theorem erdos_straus_except_one (n : Nat) (hn : 2≤n) (h : n%24 ≠ 1) :
    Solution n := by
  by_cases h2 : n%2=0
  · have ht : 0<n/2 := by omega
    have he : 2*(n/2)=n := by omega
    rw [← he]
    exact scale two _ ht
  · by_cases h3 : n%3=0
    · have ht : 0<n/3 := by omega
      have he : 3*(n/3)=n := by omega
      rw [← he]
      exact scale three _ ht
    · by_cases h32 : n%3=2
      · have he : 3*(n/3)+2=n := by omega
        rw [← he]
        exact mod3_two _
      · by_cases h43 : n%4=3
        · have he : 4*(n/4)+3=n := by omega
          rw [← he]
          exact mod4_three _
        · have h85 : n%8=5 := by omega
          have he : 8*(n/8)+5=n := by omega
          rw [← he]
          exact mod8_five _

/-- The common-denominator certificate implies the conventional
    cross-multiplied positive-denominator equation. -/
theorem standard_equation {n : Nat} (h : Solution n) :
    ∃ x y z : Nat, 0<x ∧ 0<y ∧ 0<z ∧
      4*x*y*z=n*(y*z+x*z+x*y) := by
  obtain ⟨x,y,z,D,a,b,c,hx,hy,hz,hD,ha,hb,hc,he⟩ := h
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hD
  calc
    D*(4*x*y*z) = (4*D)*(x*y*z) := by ac_rfl
    _ = (n*(a+b+c))*(x*y*z) := by rw [he]
    _ = n*((x*a)*(y*z)+(y*b)*(x*z)+(z*c)*(x*y)) := by
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl
    _ = D*(n*(y*z+x*z+x*y)) := by
      rw [ha,hb,hc]
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl

theorem erdos_straus_standard (n : Nat) (hn : 2≤n) (h : n%24≠1) :
    ∃ x y z : Nat, 0<x ∧ 0<y ∧ 0<z ∧
      4*x*y*z=n*(y*z+x*z+x*y) :=
  standard_equation (erdos_straus_except_one n hn h)

#print axioms erdos_straus_standard
end Egyptian

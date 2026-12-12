import Lean
import Std

namespace Erdos424

/-- The set in Erdős problem 424: start at 2,3 and close under xy-1
    for distinct elements x,y. -/
inductive Generated : Nat → Prop
  | two : Generated 2
  | three : Generated 3
  | combine {x y : Nat} : Generated x → Generated y → x ≠ y → Generated (x*y-1)

def A (x : Nat) := 2*x-1
def B (x : Nat) := 6*x-3

theorem seed : Generated 5 := by
  exact Generated.combine Generated.two Generated.three (by decide)

theorem a_closed {x : Nat} (hx : Generated x) (h : 5≤x) : Generated (A x) := by
  exact Generated.combine Generated.two hx (by omega)

theorem b_closed {x : Nat} (hx : Generated x) (h : 5≤x) : Generated (B x) := by
  have hy : Generated (3*x-1) := Generated.combine Generated.three hx (by omega)
  have hz : Generated (2*(3*x-1)-1) := Generated.combine Generated.two hy (by omega)
  have he : 2*(3*x-1)-1=B x := by unfold B; omega
  rw [he] at hz
  exact hz

/-- Exact cost code: A costs one binary scale step, B costs three.
    Both maps preserve odd numbers and have disjoint images modulo 4. -/
def vals : Nat → List Nat
  | 0 => [5]
  | 1 => [A 5]
  | 2 => [A (A 5)]
  | n+3 => (vals (n+2)).map A ++ (vals n).map B

theorem vals_properties (n : Nat) :
    ∀ x ∈ vals n, Generated x ∧ 5≤x ∧ x%2=1 ∧ x≤5*2^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx
    cases n with
    | zero =>
      simp [vals] at hx
      subst x
      exact ⟨seed,by decide,by decide,by decide⟩
    | succ n =>
      cases n with
      | zero =>
        simp [vals] at hx
        subst x
        exact ⟨a_closed seed (by decide),by decide,by decide,by decide⟩
      | succ n =>
        cases n with
        | zero =>
          simp [vals] at hx
          subst x
          exact ⟨a_closed (a_closed seed (by decide)) (by decide),by decide,by decide,by decide⟩
        | succ n =>
          change x ∈ (vals (n+2)).map A ++ (vals n).map B at hx
          have hp : 2^(n+3)=8*2^n := by
            rw [Nat.pow_add]
            simp [Nat.mul_comm]
          have hp2 : 2^(n+3)=2*2^(n+2) := by
            rw [show n+3=(n+2)+1 by omega,Nat.pow_succ]
            omega
          cases List.mem_append.mp hx with
          | inl h =>
            obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
            obtain ⟨hg,hl,ho,hu⟩ := ih (n+2) (by omega) y hy
            refine ⟨a_closed hg hl,?_,?_,?_⟩ <;> unfold A <;> omega
          | inr h =>
            obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
            obtain ⟨hg,hl,ho,hu⟩ := ih n (by omega) y hy
            refine ⟨b_closed hg hl,?_,?_,?_⟩ <;> unfold B <;> omega

theorem vals_nodup (n : Nat) : (vals n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [vals]
    | succ n =>
      cases n with
      | zero => simp [vals]
      | succ n =>
        cases n with
        | zero => simp [vals]
        | succ n =>
          change ((vals (n+2)).map A ++ (vals n).map B).Nodup
          apply List.pairwise_append.mpr
          refine ⟨?_,?_,?_⟩
          · apply List.pairwise_map.mpr
            apply (ih (n+2) (by omega)).imp_of_mem
            intro x y hx hy hne he
            have h1 := (vals_properties (n+2) x hx).2.1
            have h2 := (vals_properties (n+2) y hy).2.1
            unfold A at he
            omega
          · apply List.pairwise_map.mpr
            apply (ih n (by omega)).imp_of_mem
            intro x y hx hy hne he
            have h1 := (vals_properties n x hx).2.1
            have h2 := (vals_properties n y hy).2.1
            unfold B at he
            omega
          · intro x hx y hy he
            obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
            obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
            have h1 := (vals_properties (n+2) a ha).2.2.1
            have h2 := (vals_properties n b hb).2.2.1
            unfold A B at he
            omega

def count (n : Nat) : Nat := (vals n).length

theorem count_rec (n : Nat) : count (n+3)=count (n+2)+count n := by
  simp [count,vals]

theorem count_mono_step (n : Nat) : count n ≤ count (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      change count (n+2) ≤ count (n+3)
      rw [count_rec]
      omega

theorem count_growth (n : Nat) : 3*count (n+3) ≤ count (n+6) := by
  have h0 := count_rec n
  have h1 : count (n+4)=count (n+3)+count (n+1) := by
    simpa [Nat.add_assoc] using count_rec (n+1)
  have h2 : count (n+5)=count (n+4)+count (n+2) := by
    simpa [Nat.add_assoc] using count_rec (n+2)
  have h3 : count (n+6)=count (n+5)+count (n+3) := by
    simpa [Nat.add_assoc] using count_rec (n+3)
  have hm := count_mono_step n
  omega

theorem count_exp (j : Nat) : 3^j ≤ count (3*j+3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := count_growth (3*j)
    have hh := Nat.mul_le_mul_left 3 ih
    rw [Nat.pow_succ]
    have he : 3*(j+1)+3=3*j+6 := by omega
    rw [he]
    omega

/-- For every j, there are at least 3^j distinct generated integers
    below 40*8^j.  This is an infinite quantitative lower bound, not
    the positive-density conjecture. -/
theorem quantitative_growth (j : Nat) :
    ∃ xs : List Nat, xs.Nodup ∧ 3^j ≤ xs.length ∧
      ∀ x ∈ xs, Generated x ∧ x≤40*8^j := by
  refine ⟨vals (3*j+3),vals_nodup _,count_exp j,?_⟩
  intro x hx
  obtain ⟨hg,_,_,hb⟩ := vals_properties _ x hx
  refine ⟨hg,?_⟩
  have he : 2^(3*j+3)=8*8^j := by
    rw [Nat.pow_add,Nat.pow_mul]
    simp [Nat.mul_comm]
  rw [he] at hb
  omega

#print axioms quantitative_growth
end Erdos424

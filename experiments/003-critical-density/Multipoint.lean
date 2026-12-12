import Lean
import Std

namespace Multipoint

variable {V : Type} (d : V → V → Nat)

def sumFrom (x : V) : List V → Nat
  | [] => 0
  | y :: ys => d x y + sumFrom x ys

def energy : List V → Nat
  | [] => 0
  | x :: xs => sumFrom d x xs + energy xs

/-- Twice the sharp target, avoiding division and parity. -/
def budget : Nat → Nat
  | 0 => 0
  | n+1 => budget n + 4*n + 1

theorem budget_formula (n : Nat) : budget n + n = 2*n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [budget, Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul,
      Nat.mul_one, Nat.one_mul]
    omega

theorem sumFrom_bound (x : V) (xs : List V) (b : Nat)
    (h : ∀ y ∈ xs, d x y ≤ b) :
    sumFrom d x xs ≤ b * xs.length := by
  induction xs with
  | nil => simp [sumFrom]
  | cons y ys ih =>
    have hy := h y (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    simp only [sumFrom, List.length_cons, Nat.mul_succ]
    omega

theorem combined_bound (x y : V) (xs : List V)
    (h : ∀ z, d x z + d y z ≤ 4) :
    sumFrom d x xs + sumFrom d y xs ≤ 4*xs.length := by
  induction xs with
  | nil => simp [sumFrom]
  | cons z zs ih =>
    have hz := h z
    simp only [sumFrom, List.length_cons, Nat.mul_succ]
    omega

/-- Deleting a single selected occurrence preserves the sum decomposition,
    for every probe vertex, and preserves the internal pair sum. -/
theorem extract_far (hs : ∀ x y, d x y = d y x) (x : V) (xs : List V)
    (h : ∃ y ∈ xs, d x y = 3) :
    ∃ y rest, d x y = 3 ∧ xs.length = rest.length+1 ∧
      (∀ w, sumFrom d w xs = d w y + sumFrom d w rest) ∧
      energy d xs = sumFrom d y rest + energy d rest := by
  induction xs with
  | nil => simp at h
  | cons z zs ih =>
    by_cases hz : d x z = 3
    · exact ⟨z,zs,hz,rfl,fun _ => rfl,rfl⟩
    · have htail : ∃ y ∈ zs, d x y = 3 := by
        obtain ⟨y,hy,hd⟩ := h
        have hy' : y = z ∨ y ∈ zs := by simpa only [List.mem_cons] using hy
        cases hy' with
        | inl he =>
          subst y
          exact False.elim (hz hd)
        | inr ht => exact ⟨y,ht,hd⟩
      obtain ⟨y,rest,hy,hlen,hprobe,he⟩ := ih htail
      refine ⟨y,z::rest,hy,by simp only [List.length_cons]; omega,?_,?_⟩
      · intro w
        simp only [sumFrom, hprobe w]
        omega
      · simp only [energy, sumFrom]
        have hz' := hprobe z
        have hsym := hs z y
        omega

/-- Abstract pair-removal inequality. It applies even to lists with repetitions. -/
theorem universal_bound (hs : ∀ x y, d x y = d y x)
    (hmax : ∀ x y, d x y ≤ 3)
    (hfar : ∀ x y, d x y = 3 → ∀ z, d x z + d y z ≤ 4)
    (xs : List V) : 2*energy d xs ≤ budget xs.length := by
  classical
  have aux : ∀ n (ys : List V), ys.length = n → 2*energy d ys ≤ budget n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys hn
      cases ys with
      | nil =>
        simp at hn
        subst n
        rfl
      | cons x tail =>
        have hlen : tail.length+1 = n := by simpa using hn
        by_cases h : ∃ y ∈ tail, d x y = 3
        · obtain ⟨y,rest,hy,hr,hprobe,he⟩ := extract_far d hs x tail h
          have hrec := ih rest.length (by omega) rest rfl
          have hc := combined_bound d x y rest (hfar x y hy)
          have hx := hprobe x
          have hn' : n = rest.length+1+1 := by omega
          rw [hn']
          simp only [budget, energy]
          omega
        · have hb : ∀ y ∈ tail, d x y ≤ 2 := by
            intro y hy
            have hh := hmax x y
            have hne : d x y ≠ 3 := fun he => h ⟨y,hy,he⟩
            omega
          have hsum := sumFrom_bound d x tail 2 hb
          have hrec := ih tail.length (by omega) tail rfl
          rw [← hlen]
          simp only [budget, energy]
          omega
  exact aux xs.length xs rfl

theorem sharp_formula (hs : ∀ x y, d x y = d y x)
    (hmax : ∀ x y, d x y ≤ 3)
    (hfar : ∀ x y, d x y = 3 → ∀ z, d x z + d y z ≤ 4)
    (xs : List V) : 2*energy d xs + xs.length ≤ 2*xs.length*xs.length := by
  have hb := universal_bound d hs hmax hfar xs
  have hf := budget_formula xs.length
  omega

#print axioms universal_bound
#print axioms sharp_formula
end Multipoint

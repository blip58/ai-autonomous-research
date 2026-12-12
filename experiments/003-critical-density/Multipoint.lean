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
        simp [energy, budget]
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

/- Critical-density graph model, with genuine shortest walks. -/
namespace Critical

def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + if f n then 1 else 0

theorem count_le (f : Nat → Bool) (n : Nat) : count f n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    split <;> omega

theorem count_missing (f : Nat → Bool) (n a : Nat)
    (ha : a < n) (hf : f a = false) : count f n + 1 ≤ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases h : a = n
    · subst a
      simp [hf]
      have := count_le f n
      omega
    · have hlt : a < n := by omega
      have hh := ih hlt
      split <;> omega

theorem count_union (f g : Nat → Bool) (n : Nat)
    (h : ∀ i < n, ¬ (f i = true ∧ g i = true)) :
    count f n + count g n = count (fun i => f i || g i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    simp only [count]
    by_cases hf : f n = true
    · by_cases hg : g n = true
      · exact False.elim (hn ⟨hf,hg⟩)
      · have hg' : g n = false := by simpa using hg
        simp [hf,hg']
        omega
    · have hf' : f n = false := by simpa using hf
      by_cases hg : g n = true
      · simp [hf',hg]
        omega
      · have hg' : g n = false := by simpa using hg
        simp [hf',hg']
        omega

structure Graph (n : Nat) where
  adj : Nat → Nat → Bool
  refl : ∀ x < n, adj x x = true
  symm : ∀ x y, adj x y = adj y x

def minClosed {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∀ x < n, k ≤ count (G.adj x) n

inductive Walk {n : Nat} (G : Graph n) : Nat → Nat → Nat → Prop
  | nil (x : Nat) (hx : x < n) : Walk G x x 0
  | step {x y z l : Nat} (hx : x < n) (hy : y < n)
      (hne : x ≠ y) (hxy : G.adj x y = true)
      (tail : Walk G y z l) : Walk G x z (l+1)

def connected {n : Nat} (G : Graph n) : Prop :=
  ∀ x y, x < n → y < n → ∃ l, Walk G x y l

def common {n : Nat} (G : Graph n) (x y : Nat) : Prop :=
  ∃ z < n, G.adj x z = true ∧ G.adj y z = true

noncomputable def dist {n : Nat} (G : Graph n) (x y : Nat) : Nat := by
  classical
  exact if x = y then 0 else if G.adj x y then 1 else if common G x y then 2 else 3

theorem dist_le_three {n : Nat} (G : Graph n) (x y : Nat) : dist G x y ≤ 3 := by
  classical
  unfold dist
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem dist_symm {n : Nat} (G : Graph n) (x y : Nat) : dist G x y = dist G y x := by
  classical
  have hc : common G x y = common G y x := propext (by
    constructor <;> intro h <;> obtain ⟨z,hz,h1,h2⟩ := h
    · exact ⟨z,hz,h2,h1⟩
    · exact ⟨z,hz,h2,h1⟩)
  by_cases he : x = y
  · subst y
    rfl
  · have he' := Ne.symm he
    simp only [dist, he, he', if_false]
    rw [G.symm x y, hc]

theorem cover {k : Nat} (G : Graph (2*k)) (hm : minClosed G k)
    {x y z : Nat} (hx : x < 2*k) (hy : y < 2*k) (hz : z < 2*k)
    (hc : ¬ common G x y) : G.adj x z = true ∨ G.adj y z = true := by
  have hd : ∀ i < 2*k, ¬ (G.adj x i = true ∧ G.adj y i = true) := by
    intro i hi h
    exact hc ⟨i,hi,h⟩
  have hsum := count_union (G.adj x) (G.adj y) (2*k) hd
  have h1 := hm x hx
  have h2 := hm y hy
  cases ha : G.adj x z <;> cases hb : G.adj y z
  · have hmiss := count_missing (fun i => G.adj x i || G.adj y i) (2*k) z hz (by simp [ha,hb])
    omega
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem adj_distance_le_one {n : Nat} (G : Graph n) {x y : Nat}
    (h : G.adj x y = true) : dist G x y ≤ 1 := by
  classical
  by_cases he : x = y <;> simp [dist,he,h]

theorem far_pair {k : Nat} (G : Graph (2*k)) (hm : minClosed G k)
    {x y z : Nat} (hx : x < 2*k) (hy : y < 2*k) (hz : z < 2*k)
    (h : dist G x y = 3) : dist G x z + dist G y z ≤ 4 := by
  classical
  have hc : ¬ common G x y := by
    intro hh
    by_cases he : x = y
    · simp [dist,he] at h
    · cases ha : G.adj x y <;> simp [dist,he,ha,hh] at h
  have hh := cover G hm hx hy hz hc
  cases hh with
  | inl ha =>
    have h1 := adj_distance_le_one G ha
    have h2 := dist_le_three G y z
    omega
  | inr hb =>
    have h1 := dist_le_three G x z
    have h2 := adj_distance_le_one G hb
    omega

/-- Any walk from one side of a Boolean partition to the other contains
    an actual crossing edge. -/
theorem crossing {n : Nat} (G : Graph n) (f : Nat → Bool)
    {x y l : Nat} (w : Walk G x y l) (hx : f x = true) (hy : f y = false) :
    ∃ a b, a < n ∧ b < n ∧ a ≠ b ∧ G.adj a b = true ∧
      f a = true ∧ f b = false := by
  induction w with
  | nil x h =>
    rw [hx] at hy
    contradiction
  | step hxa hya hne hab tail ih =>
    rename_i a b c len
    cases hb : f b
    · exact ⟨a,b,hxa,hya,hne,hab,hx,hb⟩
    · exact ih hb hy

theorem walk_at_dist {k : Nat} (G : Graph (2*k)) (hm : minClosed G k)
    (hconn : connected G) {x y : Nat} (hx : x < 2*k) (hy : y < 2*k) :
    Walk G x y (dist G x y) := by
  classical
  by_cases he : x = y
  · subst y
    simpa [dist] using (Walk.nil x hx (G := G))
  · cases ha : G.adj x y with
    | true =>
      simpa [dist,he,ha] using (Walk.step hx hy he ha (Walk.nil y hy) : Walk G x y 1)
    | false =>
      by_cases hc : common G x y
      · obtain ⟨z,hz,hxz,hyz⟩ := hc
        have hzy := (G.symm z y).trans hyz
        have hxz' : x ≠ z := by
          intro hh
          subst z
          rw [G.symm y x,ha] at hyz
          contradiction
        have hzy' : z ≠ y := by
          intro hh
          subst z
          rw [ha] at hxz
          contradiction
        have hcc : common G x y := ⟨z,hz,hxz,hyz⟩
        simpa [dist,he,ha,hcc] using
          (Walk.step hx hz hxz' hxz (Walk.step hz hy hzy' hzy (Walk.nil y hy)) : Walk G x y 2)
      · obtain ⟨l,w⟩ := hconn x y hx hy
        obtain ⟨a,b,ha',hb',hab',hab,hxa,hxb⟩ := crossing G (G.adj x) w (G.refl x hx) ha
        have hyb : G.adj y b = true := by
          cases cover G hm hx hy hb' hc with
          | inl h => rw [hxb] at h; contradiction
          | inr h => exact h
        have hax : x ≠ a := by
          intro h
          subst a
          rw [hxb] at hab
          contradiction
        have hby : b ≠ y := by
          intro h
          subst b
          have hya := (G.symm y a).trans hab
          exact hc ⟨a,ha',hxa,hya⟩
        have hby' := (G.symm b y).trans hyb
        simpa [dist,he,ha,hc] using
          (Walk.step hx ha' hax hxa (Walk.step ha' hb' hab' hab
            (Walk.step hb' hy hby hby' (Walk.nil y hy))) : Walk G x y 3)

theorem dist_le_walk {n : Nat} (G : Graph n) {x y l : Nat}
    (w : Walk G x y l) : dist G x y ≤ l := by
  classical
  cases l with
  | zero =>
    cases w
    simp [dist]
  | succ l =>
    cases l with
    | zero =>
      cases w with
      | step hx hy hne hxy tail =>
        cases tail
        simp [dist,hne,hxy]
    | succ l =>
      cases l with
      | zero =>
        cases w with
        | step hx hz hne hxz tail =>
          cases tail with
          | step hz' hy hne' hzy tail' =>
            cases tail'
            have hc : common G x y := by
              refine ⟨_,hz,hxz,?_⟩
              exact (G.symm _ _).trans hzy
            by_cases he : x = y
            · simp [dist,he]
            · cases ha : G.adj x y <;> simp [dist,he,ha,hc]
      | succ l =>
        have h := dist_le_three G x y
        omega

theorem shortest_distance {k : Nat} (G : Graph (2*k)) (hm : minClosed G k)
    (hconn : connected G) {x y : Nat} (hx : x < 2*k) (hy : y < 2*k) :
    Walk G x y (dist G x y) ∧ ∀ l, Walk G x y l → dist G x y ≤ l :=
  ⟨walk_at_dist G hm hconn hx hy, fun _ w => dist_le_walk G w⟩

/-- Exact universal upper bound for arbitrary lists of vertices of a
    connected graph at the critical density n=2k, δ≥k−1. -/
theorem graph_bound {k : Nat} (G : Graph (2*k)) (hm : minClosed G k)
    (xs : List (Fin (2*k))) :
    2*Multipoint.energy (fun x y => dist G x.val y.val) xs + xs.length ≤
      2*xs.length*xs.length :=
  Multipoint.sharp_formula (V := Fin (2*k)) (fun x y => dist G x.val y.val)
    (fun x y => dist_symm G x.val y.val)
    (fun x y => dist_le_three G x.val y.val)
    (fun x y h z => far_pair G hm x.isLt y.isLt z.isLt h) xs

#print axioms shortest_distance
#print axioms graph_bound
end Critical

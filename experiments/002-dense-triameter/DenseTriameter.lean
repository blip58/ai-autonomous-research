import Lean
import Std

namespace DenseTriameter

/-- Count the true entries among 0,...,n-1. -/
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

theorem count_two_missing (f : Nat → Bool) (n a b : Nat)
    (ha : a < n) (hb : b < n) (hne : a ≠ b)
    (hfa : f a = false) (hfb : f b = false) : count f n + 2 ≤ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases h : a = n
    · have hbl : b < n := by omega
      have hh := count_missing f n b hbl hfb
      subst a
      simp [hfa]
      omega
    · by_cases h' : b = n
      · have hal : a < n := by omega
        have hh := count_missing f n a hal hfa
        subst b
        simp [hfb]
        omega
      · have hal : a < n := by omega
        have hbl : b < n := by omega
        have hh := ih hal hbl
        split <;> omega

theorem count_disjoint (f g : Nat → Bool) (n : Nat)
    (h : ∀ i < n, ¬ (f i = true ∧ g i = true)) :
    count f n + count g n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    rw [count, count]
    cases hf : f n <;> cases hg : g n <;> simp [hf, hg] at * <;> omega

/-- Closed adjacency: diagonal entries are true; off-diagonal entries are
    exactly the edges of the simple undirected graph on [0,n). -/
structure Graph (n : Nat) where
  adj : Nat → Nat → Bool
  refl : ∀ x < n, adj x x = true
  symm : ∀ x y, adj x y = adj y x

def minClosed {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∀ x < n, k ≤ count (G.adj x) n

def d {n : Nat} (G : Graph n) (x y : Nat) : Nat :=
  if x = y then 0 else if G.adj x y then 1 else 2

def perimeter {n : Nat} (G : Graph n) (x y z : Nat) : Nat :=
  d G x y + d G y z + d G x z

/-- A walk uses actual off-diagonal edges, not the artificial loops. -/
inductive Walk {n : Nat} (G : Graph n) : Nat → Nat → Nat → Prop
  | nil (x : Nat) (hx : x < n) : Walk G x x 0
  | step {x y z l : Nat} (hx : x < n) (hy : y < n)
      (hne : x ≠ y) (hxy : G.adj x y = true)
      (tail : Walk G y z l) : Walk G x z (l+1)

theorem common_closed {n k : Nat} (G : Graph n)
    (hk : n < 2*k) (hm : minClosed G k)
    {x y : Nat} (hx : x < n) (hy : y < n) :
    ∃ z < n, G.adj x z = true ∧ G.adj y z = true := by
  classical
  by_cases h : ∃ z < n, G.adj x z = true ∧ G.adj y z = true
  · exact h
  · have hd : ∀ z < n, ¬ (G.adj x z = true ∧ G.adj y z = true) := by
      intro z hz hz'
      exact h ⟨z,hz,hz'⟩
    have hc := count_disjoint (G.adj x) (G.adj y) n hd
    have h1 := hm x hx
    have h2 := hm y hy
    omega

theorem walk_exists_at_d {n k : Nat} (G : Graph n)
    (hk : n < 2*k) (hm : minClosed G k)
    {x y : Nat} (hx : x < n) (hy : y < n) :
    Walk G x y (d G x y) := by
  by_cases he : x = y
  · subst y
    simpa [d] using Walk.nil x hx (G := G)
  · cases ha : G.adj x y with
    | true =>
      simpa [d, he, ha] using
        (Walk.step hx hy he ha (Walk.nil y hy) : Walk G x y 1)
    | false =>
      obtain ⟨z,hz,hxz,hyz⟩ := common_closed G hk hm hx hy
      have hzy : G.adj z y = true := (G.symm z y).trans hyz
      have hxz' : x ≠ z := by
        intro h
        subst z
        rw [G.symm y x, ha] at hyz
        contradiction
      have hzy' : z ≠ y := by
        intro h
        subst z
        rw [ha] at hxz
        contradiction
      simpa [d, he, ha] using
        (Walk.step hx hz hxz' hxz (Walk.step hz hy hzy' hzy (Walk.nil y hy)) :
          Walk G x y 2)

theorem d_le_walk {n : Nat} (G : Graph n) {x y l : Nat}
    (w : Walk G x y l) : d G x y ≤ l := by
  cases l with
  | zero =>
    cases w
    simp [d]
  | succ l =>
    cases l with
    | zero =>
      cases w with
      | step hx hy hne hxy tail =>
        cases tail
        simp [d, hne, hxy]
    | succ l =>
      unfold d
      split
      · omega
      · split <;> omega

/-- The distance is the least length of a genuine walk in every dense graph. -/
theorem shortest_distance {n k : Nat} (G : Graph n)
    (hk : n < 2*k) (hm : minClosed G k)
    {x y : Nat} (hx : x < n) (hy : y < n) :
    Walk G x y (d G x y) ∧ ∀ l, Walk G x y l → d G x y ≤ l :=
  ⟨walk_exists_at_d G hk hm hx hy, fun _ w => d_le_walk G w⟩

theorem d_le_two {n : Nat} (G : Graph n) (x y : Nat) : d G x y ≤ 2 := by
  unfold d
  split
  · omega
  · split <;> omega

theorem d_symm {n : Nat} (G : Graph n) (x y : Nat) : d G x y = d G y x := by
  by_cases he : x = y
  · subst y
    rfl
  · have he' : y ≠ x := Ne.symm he
    simp only [d, he, he', if_false]
    rw [G.symm x y]

/-- Exact candidate maximum as a function of the minimum closed degree k. -/
def bound (n k : Nat) : Nat :=
  if k = n then 3 else if k+1 = n then 4 else 6

theorem perimeter_upper {n k : Nat} (G : Graph n)
    (hm : minClosed G k) {x y z : Nat}
    (hx : x < n) (hy : y < n) (hz : z < n) :
    perimeter G x y z ≤ bound n k := by
  have hxy := d_le_two G x y
  have hyz := d_le_two G y z
  have hxz := d_le_two G x z
  unfold bound perimeter
  by_cases hfull : k = n
  · simp only [hfull, if_true]
    have hall : ∀ a b, a < n → b < n → G.adj a b = true := by
      intro a b ha hb
      have hm' := hm a ha
      cases h : G.adj a b
      · have hh := count_missing (G.adj a) n b hb h
        omega
      · rfl
    have a := hall x y hx hy
    have b := hall y z hy hz
    have c := hall x z hx hz
    simp [d, a, b, c]
    split <;> split <;> split <;> omega
  · simp only [hfull, if_false]
    by_cases hone : k+1 = n
    · simp only [hone, if_true]
      by_cases hexy : x = y
      · subst y
        simp [d] at *
        omega
      · by_cases heyz : y = z
        · subst z
          simp [d] at *
          omega
        · by_cases hexz : x = z
          · subst z
            have hsym := d_symm G x y
            have hzero : d G x x = 0 := by simp [d]
            omega
          · have no2 : ∀ a b c, a < n → b < n → c < n → b ≠ c →
                G.adj a b = false → G.adj a c = false → False := by
              intro a b c ha hb hc hne hab hac
              have hh := count_two_missing (G.adj a) n b c hb hc hne hab hac
              have hh' := hm a ha
              omega
            cases hab : G.adj x y <;> cases hbc : G.adj y z <;> cases hac : G.adj x z
            all_goals
              first
              | exact False.elim (no2 x y z hx hy hz heyz hab hac)
              | exact False.elim (no2 y x z hy hx hz hexz ((G.symm y x).trans hab) hbc)
              | exact False.elim (no2 z x y hz hx hy hexy ((G.symm z x).trans hac) ((G.symm z y).trans hbc))
              | simp [d, hexy, heyz, hexz, hab, hbc, hac]
    · simp only [hone, if_false]
      omega

/-- Closed adjacency of K_n with edges within [0,r) deleted. -/
def extremal (n r : Nat) : Graph n where
  adj x y := decide (x = y ∨ r ≤ x ∨ r ≤ y)
  refl x _ := by simp
  symm x y := by
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem count_true (n : Nat) : count (fun _ => true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [count, ih]

theorem count_block (r x n : Nat) (hx : x < r) (hr : r ≤ n) :
    count (fun y => decide (x = y ∨ r ≤ x ∨ r ≤ y)) n = n-r+1 := by
  have hprefix : ∀ m ≤ r,
      count (fun y => decide (x = y ∨ r ≤ x ∨ r ≤ y)) m =
        if x < m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp [count]
    | succ m ih =>
      intro hm
      have hm' : m ≤ r := by omega
      have hmr : ¬ r ≤ m := by omega
      have hxr : ¬ r ≤ x := by omega
      rw [count, ih hm']
      simp only [hxr, hmr, or_false]
      by_cases he : x = m
      · subst m
        simp
      · have heq : (x < m+1) = (x < m) := propext (by omega)
        simp [he, heq]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : r = n+1
    · subst r
      rw [hprefix (n+1) (by omega)]
      simp [hx]
    · have hn : r ≤ n := by omega
      rw [count, ih hn]
      simp [hn]
      omega

theorem extremal_closed {n r : Nat} (hr : 1 ≤ r) (hrn : r ≤ n) :
    minClosed (extremal n r) (n-r+1) ∧
      count ((extremal n r).adj 0) n = n-r+1 := by
  constructor
  · intro x hx
    by_cases h : x < r
    · exact Nat.le_of_eq (count_block r x n h hrn).symm
    · have h' : r ≤ x := by omega
      have he : (extremal n r).adj x = (fun _ => true) := by
        funext y
        simp [extremal, h']
      rw [he, count_true]
      omega
  · exact count_block r 0 n (by omega) hrn

theorem extremal_attains {n k : Nat} (hn : 3 ≤ n) (hk : k ≤ n)
    (hd : n < 2*k) :
    ∃ G : Graph n, minClosed G k ∧
      (∃ v < n, count (G.adj v) n = k) ∧
      (∀ x y z, x < n → y < n → z < n → perimeter G x y z ≤ bound n k) ∧
      perimeter G 0 1 2 = bound n k := by
  let r := n+1-k
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hrn : r ≤ n := by dsimp [r]; omega
  have he : n-r+1 = k := by dsimp [r]; omega
  obtain ⟨hm,h0⟩ := extremal_closed (n := n) hr hrn
  rw [he] at hm h0
  refine ⟨extremal n r, hm, ⟨0, by omega, h0⟩,
    fun x y z hx hy hz => perimeter_upper _ hm hx hy hz, ?_⟩
  unfold perimeter bound d
  by_cases hf : k = n
  · have hr1 : r = 1 := by dsimp [r]; omega
    simp [hf, extremal, hr1]
  · by_cases h1 : k+1 = n
    · have hr2 : r = 2 := by dsimp [r]; omega
      simp [hf, h1, extremal, hr2]
    · have hr3 : 3 ≤ r := by dsimp [r]; omega
      have h0' : ¬ r ≤ 0 := by omega
      have h1' : ¬ r ≤ 1 := by omega
      have h2' : ¬ r ≤ 2 := by omega
      simp [hf, h1, extremal, h0', h1', h2']

#print axioms shortest_distance
#print axioms perimeter_upper
#print axioms extremal_attains
end DenseTriameter

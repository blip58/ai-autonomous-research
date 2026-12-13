import StrictMinConvolution
open Lean.Grind
namespace MatroidDefect

def short (a b c d e i : Int) : Int :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c
  else if i = 3 then d else if i = 4 then e else 0

theorem short_zero (a b c d e i : Int) (h : i < 0 ∨ 4 < i) :
    short a b c d e i = 0 := by
  simp [short, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
    show i ≠ 3 by omega, show i ≠ 4 by omega]

/-- Supply positive support as a single interval and only the three local
    tests that do not automatically hold at an outer endpoint. -/
theorem short_keep (a b c d e k : Int)
    (nn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e)
    (hs : ∀ i, 0 < short a b c d e i ↔ 0 ≤ i ∧ i ≤ k)
    (h1 : 0 < b → a*c < b*b) (h2 : 0 < c → b*d < c*c)
    (h3 : 0 < d → c*e < d*d) : StrongLC (short a b c d e) := by
  have nz : ∀ i, 0 ≤ short a b c d e i := by
    intro i
    unfold short
    repeat first | split | omega
  have zeroOff : ∀ i, i < 0 ∨ k < i → short a b c d e i = 0 := by
    intro i hi
    have H := nz i
    by_cases hp : 0 < short a b c d e i
    · have hp' := (hs i).mp hp
      omega
    · omega
  have st : ∀ i, 0 < short a b c d e i →
    short a b c d e (i-1)*short a b c d e (i+1) <
      short a b c d e i * short a b c d e i := by
    intro i hi
    have ri : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      by_cases h : i < 0 ∨ 4 < i
      · rw [short_zero a b c d e i h] at hi
        omega
      · omega
    rcases ri with rfl | rfl | rfl | rfl | rfl
    · simp [short] at hi
      simpa [short] using Int.mul_pos hi hi
    · simpa [short] using h1 (by simpa [short] using hi)
    · simpa [short] using h2 (by simpa [short] using hi)
    · simpa [short] using h3 (by simpa [short] using hi)
    · simp [short] at hi
      simpa [short] using Int.mul_pos hi hi
  refine ⟨nz,?_,?_,st⟩
  · intro l i r hli hir hl hr
    exact (hs i).mpr ⟨Int.le_trans ((hs l).mp hl).1 hli,Int.le_trans hir ((hs r).mp hr).2⟩
  · intro i
    by_cases hi : 0 ≤ i ∧ i ≤ k
    · exact Int.le_of_lt (st i ((hs i).mpr hi))
    · have hout : i < 0 ∨ k < i := by omega
      rcases hout with hh | hh
      · simp [zeroOff i (.inl hh),zeroOff (i-1) (.inl (by omega))]
      · simp [zeroOff i (.inr hh),zeroOff (i+1) (.inr (by omega))]

def da (s : Int) := short (s+1) (2*s+1) 0 0 0
def db (s : Int) := short 1 (3*s+1) 0 0 0
def dc (s : Int) := short 1 (s+1) (2*s) 0 0
def dd (s : Int) := short (s+1) 1 (2*s) 0 0

macro "short_support" : tactic => `(tactic|
  (intro i
   have h : i < 0 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 4 < i := by omega
   rcases h with h | rfl | rfl | rfl | rfl | rfl | h
   · rw [short_zero _ _ _ _ _ _ (.inl h)]; omega
   · simp [short] <;> omega
   · simp [short] <;> omega
   · simp [short] <;> omega
   · simp [short] <;> omega
   · simp [short] <;> omega
   · rw [short_zero _ _ _ _ _ _ (.inr h)]; omega))

theorem da_keep (s : Int) (hs : 1 ≤ s) : StrongLC (da s) := by
  unfold da
  apply short_keep _ _ _ _ _ 1
  · omega
  · short_support
  · intro h; simpa using Int.mul_pos h h
  · omega
  · omega

theorem db_keep (s : Int) (hs : 1 ≤ s) : StrongLC (db s) := by
  unfold db
  apply short_keep _ _ _ _ _ 1
  · omega
  · short_support
  · intro h; simpa using Int.mul_pos h h
  · omega
  · omega

theorem dc_keep (s : Int) (hs : 1 ≤ s) : StrongLC (dc s) := by
  unfold dc
  apply short_keep _ _ _ _ _ 2
  · omega
  · short_support
  · intro h
    have hss := Int.mul_nonneg (show 0 ≤ s by omega) (show 0 ≤ s by omega)
    grind
  · intro h; simpa using Int.mul_pos h h
  · omega

theorem short3_zero (a b c i : Int) (h : i < 0 ∨ 2 < i) :
    short a b c 0 0 i = 0 := by
  simp [short, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]

theorem dd_two (s : Int) :
  smooth 2 (dd s) = short (s+1) (2*s+3) (3*s+3) (4*s+1) (2*s) := by
  funext i
  simp only [smooth,pulse,dd]
  have h : i < 0 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 4 < i := by omega
  rcases h with h | rfl | rfl | rfl | rfl | rfl | h
  · simp [short_zero _ _ _ _ _ _ (.inl h), short3_zero _ _ _ (i-1) (.inl (by omega)),
      short3_zero _ _ _ (i-1-1) (.inl (by omega))]
  · simp [short]
  · simp [short]; omega
  · simp [short]; omega
  · simp [short]; omega
  · simp [short]
  · simp [short_zero _ _ _ _ _ _ (.inr h), short3_zero _ _ _ (i-1) (.inr (by omega)),
      short3_zero _ _ _ (i-1-1) (.inr (by omega))]

theorem dd_one :
  smooth 1 (dd 2) = short 3 4 5 4 0 := by
  funext i
  simp only [smooth,pulse,dd]
  have h : i < 0 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 4 < i := by omega
  rcases h with h | rfl | rfl | rfl | rfl | rfl | h
  · simp [short_zero _ _ _ _ _ _ (.inl h), short3_zero _ _ _ (i-1) (.inl (by omega))]
  · decide
  · decide
  · decide
  · decide
  · decide
  · simp [short_zero _ _ _ _ _ _ (.inr h), short3_zero _ _ _ (i-1) (.inr (by omega))]

theorem smooth_add (a : Seq) (m n : Nat) :
    smooth (m+n) a = smooth n (smooth m a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pulse (smooth (m+n) a) = pulse (smooth n (smooth m a))
    rw [ih]

theorem dd_smoothed_keep (s : Nat) (hs : 2 ≤ s) :
    StrongLC (smooth (s-1) (dd ↑s)) := by
  by_cases h : s = 2
  · subst s
    change StrongLC (smooth 1 (dd 2))
    rw [dd_one]
    apply short_keep _ _ _ _ _ 3
    · omega
    · short_support
    · omega
    · omega
    · omega
  · have hh : s-1 = 2+(s-3) := by omega
    rw [hh,smooth_add,dd_two]
    apply smooth_keep
    apply short_keep _ _ _ _ _ 4
    · omega
    · short_support
    all_goals intro hh; have hss := Int.mul_nonneg (show (0:Int) ≤ ↑s by omega) (show (0:Int) ≤ ↑s by omega); grind

def dh (s : Nat) (i : Int) : Int :=
  min (min (smooth (s-1) (da ↑s) i) (smooth (s-1) (db ↑s) i))
      (min (smooth (s-1) (dc ↑s) i) (smooth (s-1) (dd ↑s) i))

theorem dh_keep (s : Nat) (hs : 2 ≤ s) : StrongLC (dh s) :=
  min_keep _ _ (min_keep _ _
    (smooth_keep _ _ (da_keep _ (by omega))) (smooth_keep _ _ (db_keep _ (by omega))))
    (min_keep _ _ (smooth_keep _ _ (dc_keep _ (by omega))) (dd_smoothed_keep _ hs))

theorem dh_one : dh 1 = short 1 1 0 0 0 := by
  funext i
  have h : i < 0 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i := by omega
  rcases h with h | rfl | rfl | rfl | h
  · simp [dh,smooth,da,db,dc,dd,short3_zero _ _ _ i (.inl h)]
  · decide
  · decide
  · decide
  · simp [dh,smooth,da,db,dc,dd,short3_zero _ _ _ i (.inr h)]

theorem dh_all (s : Nat) (hs : 1 ≤ s) : StrongLC (dh s) := by
  by_cases h : s = 1
  · subst s
    rw [dh_one]
    apply short_keep _ _ _ _ _ 1
    · decide
    · short_support
    · omega
    · omega
    · omega
  · exact dh_keep _ (by omega)

theorem smooth_three (n : Nat) (a b c i : Int) :
    smooth n (short a b c 0 0) i =
      a * binomialRow n i + b * binomialRow n (i-1) + c * binomialRow n (i-2) := by
  induction n generalizing i with
  | zero =>
    simp only [smooth,binomialRow,short,deltaSeq]
    have h : i < 0 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i := by omega
    rcases h with h | rfl | rfl | rfl | h
    · simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, show i ≠ 4 by omega, show i-1 ≠ 0 by omega, show i-2 ≠ 0 by omega]
    · simp
    · simp
    · simp
    · simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i-1 ≠ 0 by omega, show i-2 ≠ 0 by omega]
  | succ n ih =>
    simp only [smooth,pulse,ih,binomialRow]
    rw [show i-1-2 = i-2-1 by omega]
    grind

theorem min4_gaps (s a b c E : Int) (hs : 0 ≤ s) :
    min (min (E+s*a+2*s*b) (E+s*a+2*s*c))
        (min (E+s*b+2*s*b) (E+s*b+2*s*c))
      = E + s*min a b + 2*s*min b c := by
  have hh : 0 ≤ 2*s := by omega
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c
  all_goals simp only [Int.min_def a b,Int.min_def b c,hab,hbc,ite_true,ite_false]
  · have hb := Int.mul_le_mul_of_nonneg_left hab hs
    have hc := Int.mul_le_mul_of_nonneg_left hbc hh
    simp only [Int.min_def]
    split <;> split <;> split <;> omega
  · have hb := Int.mul_le_mul_of_nonneg_left hab hs
    have hc := Int.mul_le_mul_of_nonneg_left (show c ≤ b by omega) hh
    simp only [Int.min_def]
    split <;> split <;> split <;> omega
  · have hb := Int.mul_le_mul_of_nonneg_left (show b ≤ a by omega) hs
    have hc := Int.mul_le_mul_of_nonneg_left hbc hh
    simp only [Int.min_def]
    split <;> split <;> split <;> omega
  · have hb := Int.mul_le_mul_of_nonneg_left (show b ≤ a by omega) hs
    have hc := Int.mul_le_mul_of_nonneg_left (show c ≤ b by omega) hh
    simp only [Int.min_def]
    split <;> split <;> split <;> omega

/-- Shifted so degree zero here is degree one of the defect polynomial. -/
def closedDefect (s : Nat) (i : Int) : Int :=
  let B := binomialRow (s-1)
  B i + B (i-1) + ↑s * min (B i) (B (i-1)) + 2*↑s*min (B (i-1)) (B (i-2))

theorem defect_min (s : Nat) (i : Int) : dh s i = closedDefect s i := by
  let B := binomialRow (s-1)
  let a := B i
  let b := B (i-1)
  let c := B (i-2)
  let E := a+b
  have ha : smooth (s-1) (da ↑s) i = E+↑s*a+2*↑s*b := by
    simp only [da,smooth_three,E,a,b,B]; grind
  have hb : smooth (s-1) (db ↑s) i = E+↑s*b+2*↑s*b := by
    simp only [db,smooth_three,E,a,b,B]; grind
  have hc : smooth (s-1) (dc ↑s) i = E+↑s*b+2*↑s*c := by
    simp only [dc,smooth_three,E,a,b,c,B]; grind
  have hd : smooth (s-1) (dd ↑s) i = E+↑s*a+2*↑s*c := by
    simp only [dd,smooth_three,E,a,b,c,B]; grind
  unfold dh
  rw [ha,hb,hc,hd]
  have H := min4_gaps (↑s) a b c E (by omega)
  change _ = E + ↑s * min a b + 2*↑s*min b c
  simp only [Int.min_assoc] at H ⊢
  have swap (x y z : Int) : min x (min y z) = min y (min x z) := by
    rw [← Int.min_assoc,Int.min_comm x y,Int.min_assoc]
  rw [Int.min_comm (E+↑s*b+2*↑s*c) (E+↑s*a+2*↑s*c)]
  rw [swap (E+↑s*b+2*↑s*b) (E+↑s*a+2*↑s*c)]
  exact H

theorem closedDefect_strictLogConcave (s : Nat) (hs : 1 ≤ s) :
    StrongLC (closedDefect s) := by
  rw [← show dh s = closedDefect s from funext (defect_min s)]
  exact dh_all s hs

#print axioms closedDefect_strictLogConcave
end MatroidDefect

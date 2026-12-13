import Std
open Lean.Grind
namespace MatroidDefect

abbrev Seq := Int → Int

structure StrongLC (a : Seq) : Prop where
  nn : ∀ i, 0 ≤ a i
  interval : ∀ i j k, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j
  lc : ∀ i, a (i-1) * a (i+1) ≤ a i * a i
  strict : ∀ i, 0 < a i → a (i-1) * a (i+1) < a i * a i

def pulse (a : Seq) : Seq := fun i => a i + a (i-1)

theorem cross (a : Seq) (h : StrongLC a) (i : Int) :
    a (i-2) * a (i+1) ≤ a (i-1) * a i := by
  by_cases hb : 0 < a (i-1)
  · by_cases hc : 0 < a i
    · have h1 := h.lc (i-1)
      have h2 := h.lc i
      have h11 : a (i-2) * a i ≤ a (i-1)*a (i-1) := by
        simpa only [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] using h1
      have hm := Int.mul_le_mul h11 h2 (Int.mul_nonneg (h.nn _) (h.nn _))
        (Int.mul_nonneg (h.nn _) (h.nn _))
      apply Int.le_of_mul_le_mul_right (a := a (i-1) * a i) _ (Int.mul_pos hb hc)
      calc
        _ = (a (i-2) * a i) * (a (i-1) * a (i+1)) := by grind
        _ ≤ _ := hm
        _ = _ := by grind
    · have hz : a i = 0 := by have := h.nn i; omega
      have hx := h.lc i
      have hlast : a (i+1) = 0 := by
        rw [hz] at hx
        have hbad : ¬ 0 < a (i+1) := by
          intro hpos
          have hp := Int.mul_pos hb hpos
          omega
        have := h.nn (i+1)
        omega
      simp [hz, hlast]
  · have hz : a (i-1) = 0 := by have := h.nn (i-1); omega
    by_cases hc : 0 < a i
    · have hx : a (i-2) * a i ≤ a (i-1)*a (i-1) := by
        simpa only [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] using h.lc (i-1)
      have hfirst : a (i-2) = 0 := by
        rw [hz] at hx
        have hbad : ¬ 0 < a (i-2) := by
          intro hpos
          have hp := Int.mul_pos hpos hc
          omega
        have := h.nn (i-2)
        omega
      simp [hz, hfirst]
    · -- We use absence of internal zeros at this exceptional case separately.
      have hz2 : a i = 0 := by have := h.nn i; omega
      by_cases hl : 0 < a (i-2)
      · have hr : a (i+1) = 0 := by
          have hnn := h.nn (i+1)
          by_cases hpos : 0 < a (i+1)
          · have hh := h.interval (i-2) (i-1) (i+1) (by omega) (by omega) hl hpos
            omega
          · omega
        simp [hz,hr]
      · have hlz : a (i-2) = 0 := by have := h.nn (i-2); omega
        simp [hz,hlz]


theorem pulse_keep (a : Seq) (h : StrongLC a) : StrongLC (pulse a) := by
  constructor
  · intro i
    unfold pulse
    exact Int.add_nonneg (h.nn _) (h.nn _)
  · intro l i r hli hir hl hr
    by_cases hr0 : i = r
    · simpa [hr0] using hr
    by_cases hl0 : i = l
    · simpa [hl0] using hl
    have hl1 : ∃ k, k ≤ i ∧ 0 < a k := by
      unfold pulse at hl
      by_cases h0 : 0 < a l
      · exact ⟨l,hli,h0⟩
      · exact ⟨l-1,by omega,by omega⟩
    have hr1 : ∃ k, i ≤ k ∧ 0 < a k := by
      unfold pulse at hr
      by_cases h0 : 0 < a r
      · exact ⟨r,hir,h0⟩
      · exact ⟨r-1,by omega,by omega⟩
    obtain ⟨j,hj,hjp⟩ := hl1
    obtain ⟨k,hk,hkp⟩ := hr1
    unfold pulse
    have hpos := h.interval j i k hj hk hjp hkp
    have := h.nn (i-1)
    omega
  · intro i
    unfold pulse
    have h1 := h.lc i
    have h2 := h.lc (i-1)
    have h3 := cross a h i
    rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] at h2
    rw [show i - 1 - 1 = i - 2 by omega, show i + 1 - 1 = i by omega]
    grind
  · intro i hi
    unfold pulse at hi ⊢
    have h1 := h.lc i
    have h2 := h.lc (i-1)
    have h3 := cross a h i
    rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] at h2
    rw [show i - 1 - 1 = i - 2 by omega, show i + 1 - 1 = i by omega]
    by_cases hp : 0 < a i
    · have h4 := h.strict i hp
      grind
    · have h4 := h.strict (i-1) (by omega)
      rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] at h4
      grind

theorem min_keep (a b : Seq) (ha : StrongLC a) (hb : StrongLC b) :
    StrongLC (fun i => min (a i) (b i)) := by
  have hn : ∀ i, 0 ≤ min (a i) (b i) := by
    intro i
    rw [Int.min_def]; split
    · exact ha.nn i
    · exact hb.nn i
  have hma : ∀ i, min (a i) (b i) ≤ a i := fun i => Int.min_le_left _ _
  have hmb : ∀ i, min (a i) (b i) ≤ b i := fun i => Int.min_le_right _ _
  constructor
  · exact hn
  · intro i j k hij hjk hl hr
    have h1 := ha.interval i j k hij hjk (by have := hma i; omega) (by have := hma k; omega)
    have h2 := hb.interval i j k hij hjk (by have := hmb i; omega) (by have := hmb k; omega)
    rw [Int.min_def]; split <;> assumption
  · intro i
    rw [show min (a i) (b i) = if a i ≤ b i then a i else b i by exact Int.min_def _ _]
    split
    · exact Int.le_trans (Int.mul_le_mul (hma _) (hma _) (hn _) (ha.nn _)) (ha.lc i)
    · exact Int.le_trans (Int.mul_le_mul (hmb _) (hmb _) (hn _) (hb.nn _)) (hb.lc i)
  · intro i hi
    rw [Int.min_def (a i) (b i)] at hi ⊢
    split at hi
    · rename_i h
      rw [ite_eq_left h]
      exact Int.lt_of_le_of_lt (Int.mul_le_mul (hma _) (hma _) (hn _) (ha.nn _)) (ha.strict i hi)
    · rename_i h
      rw [ite_eq_right h]
      exact Int.lt_of_le_of_lt (Int.mul_le_mul (hmb _) (hmb _) (hn _) (hb.nn _)) (hb.strict i hi)

def smooth : Nat → Seq → Seq
  | 0, a => a
  | n+1, a => pulse (smooth n a)

theorem smooth_keep (n : Nat) (a : Seq) (h : StrongLC a) : StrongLC (smooth n a) := by
  induction n with
  | zero => exact h
  | succ n ih => exact pulse_keep _ ih


def kernel (p q r : Int) (d : Int) : Int :=
  if d = 0 then 1 else if d = 1 then p else if d = 2 then q
  else if d = 3 then r else if d = 4 then 1 else 0

theorem kernel_keep (p q r : Int) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
  (h1 : q < p*p) (h2 : p*r < q*q) (h3 : q < r*r) :
  StrongLC (kernel p q r) := by
  have z : ∀ i, i < 0 ∨ 4 < i → kernel p q r i = 0 := by
    intro i hi
    have d0 : i ≠ 0 := by omega
    have d1 : i ≠ 1 := by omega
    have d2 : i ≠ 2 := by omega
    have d3 : i ≠ 3 := by omega
    have d4 : i ≠ 4 := by omega
    simp [kernel,d0,d1,d2,d3,d4]
  have zones : ∀ i, 0 < kernel p q r i ↔ 0 ≤ i ∧ i ≤ 4 := by
    intro i
    have c : i < 0 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 4 < i := by omega
    rcases c with h | rfl | rfl | rfl | rfl | rfl | h
    · rw [z i (.inl h)]; omega
    · simp [kernel]
    · simp [kernel,hp]
    · simp [kernel,hq]
    · simp [kernel,hr]
    · simp [kernel]
    · rw [z i (.inr h)]; omega
  have nn : ∀ i, 0 ≤ kernel p q r i := by
    intro i
    by_cases h : 0 ≤ i ∧ i ≤ 4
    · have hp0 := (zones i).mpr h
      omega
    · rw [z i (by omega)]; omega
  have st : ∀ i, 0 ≤ i → i ≤ 4 →
       kernel p q r (i-1) * kernel p q r (i+1) < kernel p q r i * kernel p q r i := by
    intro i hi hj
    have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl
    · simp [kernel]
    · simpa [kernel] using h1
    · simpa [kernel] using h2
    · simpa [kernel] using h3
    · simp [kernel]
  refine ⟨nn,?_,?_,?_⟩
  · intro i j k hij hjk hi hk
    exact (zones j).mpr ⟨Int.le_trans ((zones i).mp hi).1 hij,
      Int.le_trans hjk ((zones k).mp hk).2⟩
  · intro i
    by_cases h : 0 ≤ i ∧ i ≤ 4
    · exact Int.le_of_lt (st i h.1 h.2)
    · have hh : i < 0 ∨ 4 < i := by omega
      rcases hh with hh | hh
      · simp [z i (.inl hh), z (i-1) (.inl (by omega))]
      · simp [z i (.inr hh), z (i+1) (.inr (by omega))]
  · intro i hi
    exact st i ((zones i).mp hi).1 ((zones i).mp hi).2

def kA (s : Int) := kernel (2*s+8) (5*s+13) (s+7)
def kB (s : Int) := kernel (2*s+8) (3*s+13) (3*s+7)
def kC (s : Int) := kernel (s+8) (6*s+13) (s+7)
def kD (s : Int) := kernel (s+8) (4*s+13) (3*s+7)

theorem fourKernels (s : Int) (hs : 0 ≤ s) :
    StrongLC (kA s) ∧ StrongLC (kB s) ∧ StrongLC (kC s) ∧ StrongLC (kD s) := by
  have hss := Int.mul_nonneg hs hs
  refine ⟨?_,?_,?_,?_⟩
  all_goals simp only [kA,kB,kC,kD]
  all_goals apply kernel_keep <;> first | omega | grind

def hw (s : Nat) (i : Int) : Int :=
  min (min (smooth (s-1) (kA ↑s) i) (smooth (s-1) (kB ↑s) i))
      (min (smooth (s-1) (kC ↑s) i) (smooth (s-1) (kD ↑s) i))

theorem allFourMinimum_strictLogConcave (s : Nat) : StrongLC (hw s) := by
  obtain ⟨ha,hb,hc,hd⟩ := fourKernels ↑s (by omega)
  exact min_keep _ _ (min_keep _ _ (smooth_keep _ _ ha) (smooth_keep _ _ hb))
    (min_keep _ _ (smooth_keep _ _ hc) (smooth_keep _ _ hd))

#print axioms allFourMinimum_strictLogConcave


def deltaSeq : Seq := fun i => if i = 0 then 1 else 0

def blend (p q r : Int) (a : Seq) : Seq :=
  fun i => a i + p*a (i-1) + q*a (i-2) + r*a (i-3) + a (i-4)

theorem smooth_kernel (n : Nat) (p q r : Int) (i : Int) :
    smooth n (kernel p q r) i = blend p q r (smooth n deltaSeq) i := by
  induction n generalizing i with
  | zero =>
    simp only [smooth, kernel, blend, deltaSeq]
    split <;> try split <;> try split <;> try split <;> try split <;>
      have h := (show (i-1=0 ↔ i=1) ∧ (i-2=0 ↔ i=2) ∧
        (i-3=0 ↔ i=3) ∧ (i-4=0 ↔ i=4) by omega)
      <;> simp_all <;> omega
  | succ n ih =>
    simp only [smooth,pulse,ih,blend]
    have a1 : i - 1 - 1 = i - 2 := by omega
    have a2 : i - 1 - 2 = i - 2 - 1 := by omega
    have a3 : i - 1 - 3 = i - 3 - 1 := by omega
    have a4 : i - 1 - 4 = i - 4 - 1 := by omega
    have a5 : i - 2 = i - 1 - 1 := by omega
    rw [a2,a3,a4]
    grind

theorem min4_piecewise (s a b c d : Int) (hs : 0 ≤ s) :
    let E := a+(s+8)*b+(3*s+13)*c+(s+7)*d
    min (min (E+s*b+2*s*c) (E+s*b+2*s*d))
        (min (E+s*c+2*s*c) (E+s*c+2*s*d))
      = E + s*min b c + 2*s*min c d := by
  have hh : 0 ≤ 2*s := by omega
  by_cases hbc : b ≤ c <;> by_cases hcd : c ≤ d
  all_goals simp only [Int.min_def b c,Int.min_def c d,hbc,hcd,ite_true,ite_false]
  · have hb := Int.mul_le_mul_of_nonneg_left hbc hs
    have hc := Int.mul_le_mul_of_nonneg_left hcd hh
    simp only [Int.min_def]
    split <;> split <;> split <;> omega
  · have hb := Int.mul_le_mul_of_nonneg_left hbc hs
    have hc := Int.mul_le_mul_of_nonneg_left (show d ≤ c by omega) hh
    simp only [Int.min_def]
    split <;> split <;> split <;> omega
  · have hb := Int.mul_le_mul_of_nonneg_left (show c ≤ b by omega) hs
    have hc := Int.mul_le_mul_of_nonneg_left hcd hh
    simp only [Int.min_def]
    split <;> split <;> split <;> omega
  · have hb := Int.mul_le_mul_of_nonneg_left (show c ≤ b by omega) hs
    have hc := Int.mul_le_mul_of_nonneg_left (show d ≤ c by omega) hh
    simp only [Int.min_def]
    split <;> split <;> split <;> omega

/-- Binomial rows = repeated Pascal smoothing. -/
def binomialRow (n : Nat) := smooth n deltaSeq

/-- Chahal–Gupta closed form, after Pascal expansion of the even sector. -/
def closedHilbert (s : Nat) (i : Int) : Int :=
  let B := binomialRow (s-1)
  let a := B i
  let b := B (i-1)
  let c := B (i-2)
  let d := B (i-3)
  a+(↑s+8)*b+(3*↑s+13)*c+(↑s+7)*d+B (i-4)
    + ↑s*min b c+2*↑s*min c d

theorem hw_closed (s : Nat) (i : Int) : hw s i = closedHilbert s i := by
  let B := binomialRow (s-1)
  let a := B i
  let b := B (i-1)
  let c := B (i-2)
  let d := B (i-3)
  let e := B (i-4)
  let E := a+e+(↑s+8)*b+(3*↑s+13)*c+(↑s+7)*d
  have ha : smooth (s-1) (kA ↑s) i = E+↑s*b+2*↑s*c := by
    simp only [kA,smooth_kernel,blend,E,a,b,c,d,e,B,binomialRow]; grind
  have hb : smooth (s-1) (kB ↑s) i = E+↑s*b+2*↑s*d := by
    simp only [kB,smooth_kernel,blend,E,a,b,c,d,e,B,binomialRow]; grind
  have hc : smooth (s-1) (kC ↑s) i = E+↑s*c+2*↑s*c := by
    simp only [kC,smooth_kernel,blend,E,a,b,c,d,e,B,binomialRow]; grind
  have hd : smooth (s-1) (kD ↑s) i = E+↑s*c+2*↑s*d := by
    simp only [kD,smooth_kernel,blend,E,a,b,c,d,e,B,binomialRow]; grind
  unfold hw
  rw [ha,hb,hc,hd]
  have hm := min4_piecewise (↑s) (a+e) b c d (by omega)
  change min (min (E+↑s*b+2*↑s*c) (E+↑s*b+2*↑s*d))
    (min (E+↑s*c+2*↑s*c) (E+↑s*c+2*↑s*d))
    = E+↑s*min b c+2*↑s*min c d at hm
  rw [hm]
  simp only [E,a,b,c,d,e,B,closedHilbert]
  grind

theorem closedHilbert_strictLogConcave (s : Nat) : StrongLC (closedHilbert s) := by
  rw [← show hw s = closedHilbert s from funext (hw_closed s)]
  exact allFourMinimum_strictLogConcave s

#print axioms closedHilbert_strictLogConcave
end MatroidDefect

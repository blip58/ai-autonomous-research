import Std

/-!
# A finite, rational transport stability bound for Cantelli's inequality

An atom is (weight, location). Weights are allowed to be unnormalized: all
masses and costs scale together. For X of mean 0 and variance a*t (a>0,t≥0)
put Z = (X+t)/(a+t). Then E[Z²] = E[Z], the event is Z≥1, and Cantelli's
extremizer becomes a measure on {0,1} with mass E[Z] at 1.

Theorems below concern precisely this normalized coordinate Z. A coupling
is given by a function sending a fraction of each atom to 1 and the rest
to 0. Repeated locations may be pooled without changing any cost.
-/
namespace CantelliTransport

abbrev Law := List (Rat × Rat)

def total : Law → (Rat → Rat) → Rat
  | [], _ => 0
  | (w,z) :: xs, f => w * f z + total xs f

def valid (xs : Law) : Prop := ∀ a ∈ xs, 0 ≤ a.1

def mass (xs : Law) : Rat := total xs (fun _ => 1)
def first (xs : Law) : Rat := total xs (fun z => z)
def second (xs : Law) : Rat := total xs (fun z => z*z)
def tail (xs : Law) : Rat := total xs (fun z => if 1 ≤ z then 1 else 0)
def excess (xs : Law) : Rat := total xs (fun z => if 1 ≤ z then z-1 else 0)

def cost (xs : Law) (s : Rat → Rat) : Rat :=
  total xs (fun z => s z * (z-1)^2 + (1-s z)*z^2)

def coupling (xs : Law) (s : Rat → Rat) : Prop :=
  (∀ z, 0 ≤ s z ∧ s z ≤ 1) ∧ total xs s = first xs

def splitToOne (r z : Rat) : Rat := if 1 ≤ z then 1 else r

private theorem square_nonneg (z : Rat) : 0 ≤ z*z := by
  rcases Rat.le_total (a:=0) (b:=z) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -z := by grind
    have h'' := Rat.mul_nonneg h' h'
    rw [show -z * -z = z*z by grind] at h''
    exact h''

private theorem total_nonneg {xs : Law} {f : Rat → Rat}
    (hv : valid xs) (hf : ∀ z, 0 ≤ f z) : 0 ≤ total xs f := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons a xs ih =>
    rcases a with ⟨w,z⟩
    have hw : 0 ≤ w := hv _ (List.mem_cons_self ..)
    have ht := ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))
    have hh := Rat.mul_nonneg hw (hf z)
    rw [total]
    grind

private theorem moment_bounds {xs : Law} (hv : valid xs) (h : second xs = first xs) :
    tail xs ≤ first xs ∧ first xs ≤ mass xs ∧ 0 ≤ excess xs := by
  have ht : total xs (fun z => z*z - (if 1 ≤ z then 1 else 0)) = second xs - tail xs := by
    clear h hv
    unfold second tail
    induction xs with
    | nil => simp [total] <;> grind
    | cons a xs ih =>
      rcases a with ⟨w,z⟩
      simp only [total]
      grind
  have hm : total xs (fun z => (z-1)*(z-1)) = second xs - 2*first xs + mass xs := by
    clear h hv ht
    unfold second first mass
    induction xs with
    | nil => simp [total] <;> grind
    | cons a xs ih =>
      rcases a with ⟨w,z⟩
      simp only [total]
      grind
  have hnt : 0 ≤ total xs (fun z => z*z - (if 1 ≤ z then 1 else 0)) := by
    apply total_nonneg hv
    intro z
    split
    · have ha : 0 ≤ z-1 := by grind
      have hb : 0 ≤ z+1 := by grind
      rw [show z*z-1 = (z-1)*(z+1) by grind]
      exact Rat.mul_nonneg ha hb
    · have := square_nonneg z
      grind
  have hnm := total_nonneg (f:=fun z => (z-1)*(z-1)) hv (fun z => square_nonneg (z-1))
  rw [ht] at hnt
  rw [hm] at hnm
  refine ⟨by grind, by grind, ?_⟩
  unfold excess
  apply total_nonneg hv
  intro z
  split <;> grind

private theorem exists_ratio (d b : Rat) (hd : 0 ≤ d) (hb : d ≤ b) :
    ∃ r : Rat, 0 ≤ r ∧ r ≤ 1 ∧ r*b = d := by
  by_cases hb' : b = 0
  · exact ⟨0, by grind, by grind, by grind⟩
  have hbpos : 0 < b := by grind
  have h := Rat.div_mul_cancel (a:=d) hb'
  exact ⟨d/b, Rat.le_of_mul_le_mul_right (by grind) hbpos,
    Rat.le_of_mul_le_mul_right (by grind) hbpos, h⟩

private theorem split_mass (xs : Law) (r : Rat) :
    total xs (splitToOne r) = tail xs + r * (mass xs - tail xs) := by
  unfold tail mass
  induction xs with
  | nil => simp [total] <;> grind
  | cons a xs ih =>
    rcases a with ⟨w,z⟩
    simp only [total, splitToOne] at *
    split <;> grind

private theorem split_cost (xs : Law) (r : Rat) :
    cost xs (splitToOne r) =
      second xs + total xs (splitToOne r) -
      2 * (r * first xs + (1-r) * (tail xs + excess xs)) := by
  unfold cost second first tail excess
  induction xs with
  | nil => simp [total] <;> grind
  | cons a xs ih =>
    rcases a with ⟨w,z⟩
    simp only [total, splitToOne] at *
    split <;> grind

/-- The explicit split coupling has a cost identity that controls the
    squared transport cost by twice the Cantelli deficit. -/
theorem transport_stability (xs : Law) (hv : valid xs) (h : second xs = first xs) :
    tail xs ≤ first xs ∧
    ∃ r : Rat, 0 ≤ r ∧ r ≤ 1 ∧ coupling xs (splitToOne r) ∧
      cost xs (splitToOne r) = 2 * (1-r) * (first xs - tail xs - excess xs) ∧
      cost xs (splitToOne r) ≤ 2 * (first xs - tail xs) := by
  obtain ⟨ht, hm, he⟩ := moment_bounds hv h
  obtain ⟨r, hr, hs, hd⟩ := exists_ratio (first xs - tail xs) (mass xs - tail xs)
    (by grind) (by grind)
  have hw : total xs (splitToOne r) = first xs := by rw [split_mass, hd]; grind
  have hc : cost xs (splitToOne r) = 2 * (1-r) * (first xs - tail xs - excess xs) := by
    rw [split_cost, h, hw]
    grind
  refine ⟨ht, r, hr, hs, ⟨?_, hw⟩, hc, ?_⟩
  · intro z
    unfold splitToOne
    split <;> grind
  · have h1 := Rat.mul_nonneg hr (show 0 ≤ first xs - tail xs by grind)
    have h2 := Rat.mul_nonneg (show 0 ≤ 1-r by grind) he
    have hdiff : cost xs (splitToOne r) =
        2 * (first xs - tail xs) - 2 * (r * (first xs - tail xs) + (1-r) * excess xs) := by
      rw [hc]
      grind
    grind

/-! ## Three-atom sharpness family
For 0 < e < 1/2 the target is fair, the deficit is e(1+e), and *every*
coupling costs at least 2(1-e) times the deficit.
-/
def exampleLaw (e : Rat) : Law := [((1+e)*(2-3*e),1), (2,e), (e*(1-e),-1)]

theorem sharp_example (e : Rat) (he : 0 < e) (he' : 2*e < 1) :
    valid (exampleLaw e) ∧ second (exampleLaw e) = first (exampleLaw e) ∧
    2 * first (exampleLaw e) = mass (exampleLaw e) ∧
    first (exampleLaw e) - tail (exampleLaw e) = e*(1+e) ∧
    (∀ s, coupling (exampleLaw e) s →
      2*(1-e)*(first (exampleLaw e) - tail (exampleLaw e)) ≤ cost (exampleLaw e) s) := by
  have hw := Rat.mul_nonneg (show 0 ≤ 1+e by grind) (show 0 ≤ 2-3*e by grind)
  have hv := Rat.mul_nonneg (show 0 ≤ e by grind) (show 0 ≤ 1-e by grind)
  have h1 : (1:Rat) ≤ 1 := by grind
  have h2 : ¬(1:Rat) ≤ e := by grind
  have h3 : ¬(1:Rat) ≤ -1 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [exampleLaw, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h <;> subst a <;> simp only <;> grind
  · simp only [exampleLaw, second, first, total]
    grind
  · simp only [exampleLaw, mass, first, total]
    grind
  · simp only [exampleLaw, tail, first, total, if_pos h1, if_neg h2, if_neg h3]
    grind
  · intro s hs
    obtain ⟨hb, hd⟩ := hs
    have hA := Rat.mul_nonneg (show 0 ≤ 1-e by grind)
      (Rat.mul_nonneg hw (show 0 ≤ 1-s 1 by have := (hb 1).2; grind))
    have hB := Rat.mul_nonneg (show 0 ≤ 1+e by grind)
      (Rat.mul_nonneg hv (hb (-1)).1)
    have hdiff : cost (exampleLaw e) s =
        2*(1-e)*(first (exampleLaw e) - tail (exampleLaw e)) +
        2*((1-e)*(((1+e)*(2-3*e))*(1-s 1)) + (1+e)*((e*(1-e))*s (-1))) := by
      simp only [exampleLaw, tail, first, total, cost, if_pos h1, if_neg h2, if_neg h3] at hd ⊢
      grind
    grind

/-- No smaller rational coefficient works, even for nonzero three-point
    laws with a fair extremizer. This is a statement about *all* couplings,
    not merely the split coupling used to prove the upper bound. -/
theorem sharp_constant (c : Rat) (hc : c < 2) :
    ∃ xs : Law, valid xs ∧ second xs = first xs ∧ 2 * first xs = mass xs ∧
      tail xs < first xs ∧ (∃ s, coupling xs s) ∧
      ∀ s, coupling xs s → c * (first xs - tail xs) < cost xs s := by
  have he : ∃ e : Rat, 0 < e ∧ 2*e < 1 ∧ c < 2*(1-e) := by
    by_cases h : c < 1
    · have hx := Rat.div_mul_cancel (a:=1) (b:=4) (by grind)
      exact ⟨1/4, by grind, by grind, by grind⟩
    · have hx := Rat.div_mul_cancel (a:=2-c) (b:=4) (by grind)
      exact ⟨(2-c)/4, by grind, by grind, by grind⟩
  obtain ⟨e, h1, h2, h3⟩ := he
  obtain ⟨hv, hm, hf, hd, hcost⟩ := sharp_example e h1 h2
  obtain ⟨_, r, _, _, hp, _, _⟩ := transport_stability _ hv hm
  have hpos : 0 < first (exampleLaw e) - tail (exampleLaw e) := by
    rw [hd]
    exact Rat.mul_pos h1 (by grind)
  refine ⟨exampleLaw e, hv, hm, hf, by grind, ⟨_, hp⟩, ?_⟩
  intro s hs
  have hu := hcost s hs
  have hl := Rat.mul_lt_mul_of_pos_right h3 hpos
  grind


/-! ## A sharp profile at fixed tail mass and target

Take 0 ≤ p < 1 and 0 < r < 1. The normalized target mass at one is
q = p + (1-p)*r. Keeping p and q fixed, the exact supremal ratio of
optimal cost to deficit is 2*(1-r). The upper bound is the same
uniform split, and a family with a vanishing far-left atom proves
sharpness. Inequalities are stated homogeneously in the total mass.
-/

private theorem profile_laws (p r e z : Rat)
    (hp : 0 ≤ p) (hp' : p < 1) (hr : 0 < r) (hr' : r < 1)
    (he : 0 < e) (hy : r+e < 1) (hz : z < 0) (hid : e*z = -r*(1-r-e)) :
    let L := r*(1-r)+e*e
    let xs : Law := [(p*L,1), ((1-p)*(r*(1-r)),r+e), ((1-p)*(e*e),z)]
    valid xs ∧ mass xs = L ∧ tail xs = p*L ∧
    first xs = (p+(1-p)*r)*L ∧ second xs = first xs ∧
    (∀ s, coupling xs s → 2*(1-r-e)*(first xs-tail xs) ≤ cost xs s) := by
  intro L xs
  have hl := Rat.mul_pos hr (show 0 < 1-r by grind)
  have he2 := Rat.mul_pos he he
  have hL : 0 < L := by unfold L; grind
  have hw := Rat.mul_nonneg hp (show 0 ≤ L by grind)
  have hu := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ r*(1-r) by grind)
  have hv := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ e*e by grind)
  have h1 : (1:Rat) ≤ 1 := by grind
  have h2 : ¬(1:Rat) ≤ r+e := by grind
  have h3 : ¬(1:Rat) ≤ z := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h <;> subst a <;> simp only <;> grind
  · simp only [mass, xs, L, total]
    grind
  · simp only [tail, xs, total, if_pos h1, if_neg h2, if_neg h3]
    grind
  · simp only [first, xs, L, total]
    grind
  · simp only [second, first, xs, total]
    grind
  · intro s hs
    obtain ⟨hb, hd⟩ := hs
    have hA := Rat.mul_nonneg (show 0 ≤ 1-r-e by grind)
      (Rat.mul_nonneg hw (show 0 ≤ 1-s 1 by have := (hb 1).2; grind))
    have hB := Rat.mul_nonneg (show 0 ≤ r+e-z by grind)
      (Rat.mul_nonneg hv (hb z).1)
    have hdiff : cost xs s =
        2*(1-r-e)*(first xs - tail xs) +
        2*((1-r-e)*((p*L)*(1-s 1)) + (r+e-z)*(((1-p)*(e*e))*s z)) := by
      simp only [xs, tail, first, total, cost, if_pos h1, if_neg h2, if_neg h3] at hd ⊢
      grind
    grind

private theorem profile_params {p q : Rat} (hpq : p < q) (hq : q < 1) :
    ∃ r : Rat, 0 < r ∧ r < 1 ∧ q = p+(1-p)*r ∧ 2*(1-q)/(1-p) = 2*(1-r) := by
  have h : 0 < 1-p := by grind
  have hn : 1-p ≠ 0 := by grind
  let r := (q-p)/(1-p)
  have hid : r*(1-p) = q-p := Rat.div_mul_cancel hn
  have hr : 0 < r := by
    by_cases h' : r ≤ 0
    · have := Rat.mul_le_mul_of_nonneg_left h' (show 0 ≤ 1-p by grind)
      rw [show (1-p)*r = r*(1-p) by grind, hid] at this
      grind
    · grind
  have hr' : r < 1 := by
    by_cases h' : 1 ≤ r
    · have := Rat.mul_le_mul_of_nonneg_left h' (show 0 ≤ 1-p by grind)
      rw [show (1-p)*r = r*(1-p) by grind, hid] at this
      grind
    · grind
  refine ⟨r, hr, hr', by grind, ?_⟩
  rw [show 2*(1-q) = 2*(1-r)*(1-p) by grind, Rat.mul_div_cancel hn]

/-- For fixed tail fraction p and target fraction q the split coupling has
    cost at most (2*(1-q)/(1-p)) times the deficit. -/
theorem profile_upper (xs : Law) (hv : valid xs) (hm : second xs = first xs)
    (p q : Rat) (hpq : p < q) (hq : q < 1)
    (ht : tail xs = p*mass xs) (hf : first xs = q*mass xs) :
    ∃ s, coupling xs s ∧ cost xs s ≤ (2*(1-q)/(1-p))*(first xs - tail xs) := by
  obtain ⟨r, hr, hr', hid, hc⟩ := profile_params hpq hq
  have hw : total xs (splitToOne r) = first xs := by
    rw [split_mass, ht, hf, hid]
    grind
  have hcst : cost xs (splitToOne r) = 2*(1-r)*(first xs - tail xs) -
      2*((1-r)*excess xs) := by rw [split_cost, hm, hw]; grind
  refine ⟨splitToOne r, ⟨?_, hw⟩, ?_⟩
  · intro z
    unfold splitToOne
    split <;> grind
  · rw [hc, hcst]
    have := Rat.mul_nonneg (show 0 ≤ 1-r by grind) (moment_bounds hv hm).2.2
    grind

/-- For each fixed 0 ≤ p < q < 1, every smaller coefficient fails, even
    when the source is restricted to laws with at most three atoms. -/
theorem profile_sharp (p q c : Rat) (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1)
    (hc : c < 2*(1-q)/(1-p)) :
    ∃ xs : Law, xs.length = 3 ∧ valid xs ∧ 0 < mass xs ∧ second xs = first xs ∧
      tail xs = p*mass xs ∧ first xs = q*mass xs ∧ (∃ s, coupling xs s) ∧
      ∀ s, coupling xs s → c*(first xs - tail xs) < cost xs s := by
  obtain ⟨r, hr, hr', hid, hb⟩ := profile_params hpq hq
  rw [hb] at hc
  have hex : ∃ e : Rat, 0 < e ∧ r+e < 1 ∧ c < 2*(1-r-e) := by
    by_cases h : c < 0
    · have hx := Rat.div_mul_cancel (a:=1-r) (b:=2) (by grind)
      exact ⟨(1-r)/2, by grind, by grind, by grind⟩
    · have hx := Rat.div_mul_cancel (a:=2*(1-r)-c) (b:=4) (by grind)
      exact ⟨(2*(1-r)-c)/4, by grind, by grind, by grind⟩
  obtain ⟨e, he, hy, hsmall⟩ := hex
  let z := -r*(1-r-e)/e
  have hzid : e*z = -r*(1-r-e) := by
    rw [show e*z = z*e by grind]
    exact Rat.div_mul_cancel (by grind)
  have hz : z < 0 := by
    have hpos := Rat.mul_pos hr (show 0 < 1-r-e by grind)
    by_cases h : 0 ≤ z
    · have := Rat.mul_nonneg (show 0 ≤ e by grind) h
      rw [hzid, show -r*(1-r-e) = -(r*(1-r-e)) by grind] at this
      grind
    · grind
  let L := r*(1-r)+e*e
  let xs : Law := [(p*L,1), ((1-p)*(r*(1-r)),r+e), ((1-p)*(e*e),z)]
  obtain ⟨hv, hm, ht, hf, h2, hcost⟩ :=
    profile_laws p r e z hp (by grind) hr hr' he hy hz hzid
  have hL : 0 < L := by
    have ha := Rat.mul_pos hr (show 0 < 1-r by grind)
    have hb' := Rat.mul_pos he he
    unfold L
    grind
  have hm' : mass xs = L := hm
  have ht' : tail xs = p * mass xs := by rw [hm']; exact ht
  have hf' : first xs = q * mass xs := by rw [hm', hid]; exact hf
  have hpos : 0 < mass xs := by rw [hm']; exact hL
  obtain ⟨s, hs, _⟩ := profile_upper xs hv h2 p q hpq hq ht' hf'
  refine ⟨xs, rfl, hv, hpos, h2, ht', hf', ⟨s, hs⟩, ?_⟩
  intro u hu
  have hdef : 0 < first xs - tail xs := by
    rw [hf', ht', show q*mass xs - p*mass xs = (q-p)*mass xs by grind]
    exact Rat.mul_pos (by grind) hpos
  have hlow := Rat.mul_lt_mul_of_pos_right hsmall hdef
  have hhigh : 2*(1-r-e)*(first xs-tail xs) ≤ cost xs u := hcost u hu
  grind

end CantelliTransport

#print axioms CantelliTransport.transport_stability
#print axioms CantelliTransport.sharp_example
#print axioms CantelliTransport.sharp_constant
#print axioms CantelliTransport.profile_upper
#print axioms CantelliTransport.profile_sharp

import Lean
import Std

namespace PackingCuts

universe u
variable {V : Type u}

def row (d : V → V → Nat) (x : V) : List V → Nat
  | [] => 0
  | y::ys => d x y + row d x ys

def energy (d : V → V → Nat) : List V → Nat
  | [] => 0
  | x::xs => row d x xs + energy d xs

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

def cap (n : Nat) : Nat := (n/2)*((n+1)/2)

theorem pairs_formula (n : Nat) : 2*pairs n+n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairs, Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul,
      Nat.mul_one, Nat.one_mul]
    omega

theorem cap_step (n : Nat) : cap (n+2) = cap n+n+1 := by
  have h1 : (n+2)/2 = n/2+1 := by omega
  have h2 : (n+2+1)/2 = (n+1)/2+1 := by omega
  have h3 : n/2+(n+1)/2=n := by omega
  unfold cap
  rw [h1,h2]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

theorem product_cap (a b : Nat) : a*b ≤ cap (a+b) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      have hh := ih b
      have hc := cap_step (a+b)
      have he : a+1+(b+1)=a+b+2 := by omega
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add,
        Nat.mul_one, Nat.one_mul]
      rw [he,hc]
      omega

theorem row_add (d e : V → V → Nat) (x : V) (xs : List V) :
    row (fun a b => d a b + e a b) x xs = row d x xs + row e x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [row,ih]
    omega

theorem energy_add (d e : V → V → Nat) (xs : List V) :
    energy (fun a b => d a b + e a b) xs = energy d xs + energy e xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [energy,row_add,ih]
    omega

theorem row_scale (d : V → V → Nat) (c : Nat) (x : V) (xs : List V) :
    row (fun a b => c*d a b) x xs = c*row d x xs := by
  induction xs with
  | nil => simp [row]
  | cons y ys ih => simp [row,ih,Nat.mul_add]

theorem energy_scale (d : V → V → Nat) (c : Nat) (xs : List V) :
    energy (fun a b => c*d a b) xs = c*energy d xs := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih => simp [energy,row_scale,ih,Nat.mul_add]

theorem row_const (c : Nat) (x : V) (xs : List V) :
    row (fun _ _ => c) x xs = c*xs.length := by
  induction xs with
  | nil => simp [row]
  | cons y ys ih =>
    simp only [row,ih,List.length_cons,Nat.mul_succ]
    omega

theorem energy_const (c : Nat) (xs : List V) :
    energy (fun _ _ => c) xs = c*pairs xs.length := by
  induction xs with
  | nil => simp [energy,pairs]
  | cons x xs ih =>
    simp only [energy,row_const,ih,List.length_cons,pairs,Nat.mul_add]
    omega

theorem row_mono (d e : V → V → Nat) (h : ∀ x y, d x y ≤ e x y)
    (x : V) (xs : List V) : row d x xs ≤ row e x xs := by
  induction xs with
  | nil => simp [row]
  | cons y ys ih =>
    have hh := h x y
    simp only [row]
    omega

theorem energy_mono (d e : V → V → Nat) (h : ∀ x y, d x y ≤ e x y)
    (xs : List V) : energy d xs ≤ energy e xs := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    have hh := row_mono d e h x xs
    simp only [energy]
    omega

def tally (p : V → Bool) : List V → Nat
  | [] => 0
  | x::xs => (if p x then 1 else 0) + tally p xs

def sep (p : V → Bool) (x y : V) : Nat := if p x = p y then 0 else 1

theorem tally_total (p : V → Bool) (xs : List V) :
    tally p xs + tally (fun x => !p x) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [tally,h,List.length_cons] at * <;> omega

theorem row_sep (p : V → Bool) (x : V) (xs : List V) :
    row (sep p) x xs = if p x then tally (fun z => !p z) xs else tally p xs := by
  induction xs with
  | nil => simp [row,tally]
  | cons y ys ih =>
    cases hx : p x <;> cases hy : p y <;> simp [row,sep,tally,hx,hy] at * <;> omega

theorem energy_sep (p : V → Bool) (xs : List V) :
    energy (sep p) xs = tally p xs * tally (fun z => !p z) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;>
      simp [energy,row_sep,tally,hx,ih,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] <;> omega

theorem cut_capacity (p : V → Bool) (xs : List V) :
    energy (sep p) xs ≤ cap xs.length := by
  have h := product_cap (tally p xs) (tally (fun z => !p z) xs)
  rw [tally_total] at h
  simpa [energy_sep] using h

def cutdist (cuts : List (V → Bool)) (x y : V) : Nat :=
  match cuts with
  | [] => 0
  | p::ps => sep p x y + cutdist ps x y

theorem cutdist_map (cuts : List (V → Bool)) (f : V → V) (x y : V) :
    cutdist (cuts.map (fun p z => p (f z))) x y = cutdist cuts (f x) (f y) := by
  induction cuts with
  | nil => rfl
  | cons p ps ih => simp [cutdist,sep,ih]

theorem cutdist_energy (cuts : List (V → Bool)) (xs : List V) :
    energy (cutdist cuts) xs ≤ cuts.length * cap xs.length := by
  induction cuts with
  | nil =>
    change energy (fun _ _ => 0) xs ≤ 0 * cap xs.length
    rw [energy_const]
    simp
  | cons p ps ih =>
    change energy (fun a b => sep p a b + cutdist ps a b) xs ≤
      (ps.length+1)*cap xs.length
    rw [energy_add,Nat.add_mul,Nat.one_mul]
    have h := cut_capacity p xs
    omega

/-- Connected integer metric: triangle inequality, symmetry, zero diagonal,
    and a finite unit-step walk between any two vertices. Every connected
    finite unweighted graph with its shortest-path metric is an instance. -/
inductive Walk (d : V → V → Nat) : V → V → Prop
  | nil (x : V) : Walk d x x
  | step {x y z : V} (h : d x y ≤ 1) (tail : Walk d y z) : Walk d x z

structure ConnectedMetric (V : Type u) where
  d : V → V → Nat
  diag : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  connected : ∀ x y, Walk d x y

def Near (M : ConnectedMetric V) (k : Nat) (cs : List V) (x : V) : Prop :=
  ∃ p ∈ cs, M.d x p ≤ k

def Packing (M : ConnectedMetric V) (k : Nat) (cs : List V) : Prop :=
  cs.Pairwise (fun x y => k < M.d x y)

def Cert (M : ConnectedMetric V) (k : Nat) (cs : List V)
    (cuts : List (V → Bool)) : Prop :=
  ∀ x ∈ cs, ∀ y ∈ cs, M.d x y ≤ (k+1)*cutdist cuts x y

theorem exit_walk (M : ConnectedMetric V) (k : Nat) (cs : List V)
    {a b : V} (w : Walk M.d a b) (ha : Near M k cs a)
    (hb : ¬ Near M k cs b) :
    ∃ z p, p ∈ cs ∧ M.d z p ≤ k+1 ∧ ¬ Near M k cs z := by
  classical
  induction w with
  | nil x => exact False.elim (hb ha)
  | step h tail ih =>
    rename_i x y z
    by_cases hy : Near M k cs y
    · exact ih hy hb
    · obtain ⟨p,hp,hxp⟩ := ha
      have ht := M.tri y x p
      have hs := M.symm y x
      exact ⟨y,p,hp,by omega,hy⟩

theorem extend_cert (M : ConnectedMetric V) (k : Nat)
    (cs : List V) (cuts : List (V → Bool)) (z p : V)
    (hp : p ∈ cs) (hz : ¬ Near M k cs z) (hd : M.d z p ≤ k+1)
    (hc : Cert M k cs cuts) :
    ∃ cuts', cuts'.length = cuts.length+1 ∧ Cert M k (z::cs) cuts' := by
  classical
  let f : V → V := fun x => if x=z then p else x
  let q : V → Bool := fun x => decide (x=z)
  let cuts' := q :: cuts.map (fun c x => c (f x))
  refine ⟨cuts',by simp [cuts'],?_⟩
  have old_ne : ∀ x ∈ cs, x ≠ z := by
    intro x hx he
    subst x
    exact hz ⟨z,hx,by simp [M.diag]⟩
  intro x hx y hy
  change M.d x y ≤ (k+1)*(sep q x y + cutdist (cuts.map (fun c x => c (f x))) x y)
  rw [cutdist_map]
  by_cases hxe : x=z
  · subst x
    by_cases hye : y=z
    · subst y
      simp [M.diag]
    · have hy' : y ∈ cs := by simpa [hye] using hy
      have hh := hc p hp y hy'
      have ht := M.tri z p y
      simp [q,f,hye,sep,Nat.mul_add,Nat.mul_one] 
      omega
  · have hx' : x ∈ cs := by simpa [hxe] using hx
    by_cases hye : y=z
    · subst y
      have hh := hc x hx' p hp
      have ht := M.tri x p z
      have hs := M.symm p z
      simp [q,f,hxe,sep,Nat.mul_add,Nat.mul_one]
      omega
    · have hy' : y ∈ cs := by simpa [hye] using hy
      simpa [q,f,hxe,hye,sep] using hc x hx' y hy'

/-- Greedy connected packing, with an explicit cut certificate. The
    length bound applies to every packing, not just the greedy one. -/
theorem complete_cover (M : ConnectedMetric V) (k h : Nat)
    (hpack : ∀ cs, Packing M k cs → cs.length ≤ h)
    (root : V) (fuel : Nat) (cs : List V) (cuts : List (V → Bool))
    (hr : root ∈ cs) (hp : Packing M k cs)
    (hc : Cert M k cs cuts) (hlen : cuts.length+1=cs.length)
    (hsize : cs.length+fuel=h) :
    ∃ cs' cuts', (∀ x, Near M k cs' x) ∧ Cert M k cs' cuts' ∧
      cuts'.length+1 ≤ h := by
  classical
  induction fuel generalizing cs cuts with
  | zero =>
    by_cases hcov : ∀ x, Near M k cs x
    · exact ⟨cs,cuts,hcov,hc,by omega⟩
    · have hbad : ∃ x, ¬ Near M k cs x := by
        by_cases he : ∃ x, ¬ Near M k cs x
        · exact he
        · exact False.elim (hcov (fun x => by
            by_cases hx : Near M k cs x
            · exact hx
            · exact False.elim (he ⟨x,hx⟩)))
      obtain ⟨b,hb⟩ := hbad
      obtain ⟨z,p,hpm,hd,hn⟩ := exit_walk M k cs (M.connected root b)
        ⟨root,hr,by simp [M.diag]⟩ hb
      have hnew : Packing M k (z::cs) := by
        unfold Packing at *
        apply List.pairwise_cons.mpr
        exact ⟨fun y hy => by
          have hh : ¬ M.d z y ≤ k := fun hh => hn ⟨y,hy,hh⟩
          omega, hp⟩
      have hh := hpack (z::cs) hnew
      simp only [List.length_cons] at hh
      omega
  | succ fuel ih =>
    by_cases hcov : ∀ x, Near M k cs x
    · exact ⟨cs,cuts,hcov,hc,by omega⟩
    · have hbad : ∃ x, ¬ Near M k cs x := by
        by_cases he : ∃ x, ¬ Near M k cs x
        · exact he
        · exact False.elim (hcov (fun x => by
            by_cases hx : Near M k cs x
            · exact hx
            · exact False.elim (he ⟨x,hx⟩)))
      obtain ⟨b,hb⟩ := hbad
      obtain ⟨z,p,hpm,hd,hn⟩ := exit_walk M k cs (M.connected root b)
        ⟨root,hr,by simp [M.diag]⟩ hb
      have hnew : Packing M k (z::cs) := by
        unfold Packing at *
        apply List.pairwise_cons.mpr
        exact ⟨fun y hy => by
          have hh : ¬ M.d z y ≤ k := fun hh => hn ⟨y,hy,hh⟩
          omega, hp⟩
      obtain ⟨cuts',hl,hcert⟩ := extend_cert M k cs cuts z p hpm hn hd hc
      exact ih (z::cs) cuts' (by simp [hr]) hnew hcert
        (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)

theorem cover_exists (M : ConnectedMetric V) (k h : Nat)
    (hpack : ∀ cs, Packing M k cs → cs.length ≤ h) (root : V) :
    ∃ cs cuts, (∀ x, Near M k cs x) ∧ Cert M k cs cuts ∧ cuts.length+1 ≤ h := by
  have hp : Packing M k [root] := by simp [Packing]
  have hh := hpack [root] hp
  have hpos : 1 ≤ h := by simpa using hh
  have hc : Cert M k [root] [] := by
    intro x hx y hy
    have hx' : x=root := by simpa using hx
    have hy' : y=root := by simpa using hy
    subst x
    subst y
    simp [M.diag]
  exact complete_cover M k h hpack root (h-1) [root] [] (by simp)
    hp hc (by simp) (by simp; omega)

/-- Main theorem: no density or order hypothesis. The packing bound is
    the sole size restriction. All chosen terminals may even repeat. -/
theorem universal_bound (M : ConnectedMetric V) (k h : Nat)
    (hpack : ∀ cs, Packing M k cs → cs.length ≤ h) (root : V)
    (xs : List V) :
    energy M.d xs ≤ 2*k*pairs xs.length +
      (k+1)*(h-1)*cap xs.length := by
  classical
  obtain ⟨cs,cuts,hcov,hc,hlen⟩ := cover_exists M k h hpack root
  let f : V → V := fun x => Classical.choose (hcov x)
  have hf : ∀ x, f x ∈ cs ∧ M.d x (f x) ≤ k :=
    fun x => Classical.choose_spec (hcov x)
  let qs := cuts.map (fun p x => p (f x))
  have hpoint : ∀ x y, M.d x y ≤ 2*k+(k+1)*cutdist qs x y := by
    intro x y
    have h1 := M.tri x (f x) y
    have h2 := M.tri (f x) (f y) y
    have h3 := hc (f x) (hf x).1 (f y) (hf y).1
    have h4 := (hf x).2
    have h5 := (hf y).2
    have h6 := M.symm (f y) y
    dsimp [qs]
    rw [cutdist_map]
    omega
  have hb := energy_mono M.d (fun x y => 2*k+(k+1)*cutdist qs x y) hpoint xs
  rw [energy_add,energy_const,energy_scale] at hb
  have he := cutdist_energy qs xs
  have hq : qs.length ≤ h-1 := by simp [qs]; omega
  have hm := Nat.mul_le_mul_right (cap xs.length) hq
  have hm' := Nat.mul_le_mul_left (k+1) (Nat.le_trans he hm)
  rw [← Nat.mul_assoc] at hm'
  omega

#print axioms product_cap
#print axioms cut_capacity
#print axioms cover_exists
#print axioms universal_bound
end PackingCuts

namespace PackingCuts.Sharpness

abbrev Vertex (N m : Nat) := Fin N × Fin m

def adiff (a b : Nat) := a-b+(b-a)

def lineDist {N m : Nat} (x y : Vertex N m) : Nat :=
  if x=y then 0 else max 1 (adiff x.1.val y.1.val)

theorem line_symm {N m : Nat} (x y : Vertex N m) : lineDist x y = lineDist y x := by
  by_cases h : x=y
  · subst y
    rfl
  · have h' : y≠x := Ne.symm h
    simp only [lineDist,h,h',if_false,adiff,Nat.add_comm]

theorem line_tri {N m : Nat} (x y z : Vertex N m) :
    lineDist x z ≤ lineDist x y + lineDist y z := by
  by_cases hx : x=y
  · subst y
    simp [lineDist]
  · by_cases hy : y=z
    · subst z
      simp [lineDist]
    · by_cases hz : x=z
      · subst z
        simp [lineDist]
      · simp only [lineDist,hx,hy,hz,if_false,adiff]
        omega

theorem walk_append {V : Type} {d : V → V → Nat} {x y z : V}
    (h : Walk d x y) (g : Walk d y z) : Walk d x z := by
  induction h with
  | nil => exact g
  | step h tail ih => exact Walk.step h (ih g)

theorem walk_reverse {V : Type} {d : V → V → Nat}
    (hs : ∀ a b, d a b = d b a) {x y : V} (w : Walk d x y) :
    Walk d y x := by
  induction w with
  | nil x => exact Walk.nil x
  | step h tail ih =>
    rename_i a b c
    apply walk_append ih
    exact Walk.step (by rw [hs b a]; exact h) (Walk.nil a)

theorem ascend (N m i j : Nat) (hi : i<N) (hj : j<N)
    (t : Fin m) (hij : i≤j) :
    Walk (@lineDist N m) (⟨⟨i,hi⟩,t⟩) (⟨⟨j,hj⟩,t⟩) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : i=j
    · subst j
      exact Walk.nil _
    · have hp : j-1<N := by omega
      have w := ih (j-1) (by omega) hp (by omega)
      apply walk_append w
      apply Walk.step (y := (⟨j,hj⟩,t))
      · unfold lineDist
        split
        · omega
        · simp only [adiff]
          omega
      · exact Walk.nil _

theorem line_connected {N m : Nat} (x y : Vertex N m) : Walk lineDist x y := by
  rcases x with ⟨⟨i,hi⟩,s⟩
  rcases y with ⟨⟨j,hj⟩,t⟩
  have w : Walk (@lineDist N m) (⟨⟨i,hi⟩,s⟩) (⟨⟨j,hj⟩,s⟩) := by
    by_cases h : i≤j
    · exact ascend N m i j hi hj s h
    · exact walk_reverse line_symm (ascend N m j i hj hi s (by omega))
  apply walk_append w
  apply Walk.step (y := (⟨j,hj⟩,t))
  · unfold lineDist
    split <;> simp [adiff]
  · exact Walk.nil _

def lineMetric (N m : Nat) : ConnectedMetric (Vertex N m) where
  d := lineDist
  diag := fun x => by simp [lineDist]
  symm := line_symm
  tri := line_tri
  connected := line_connected

theorem same_block {k h m : Nat} (hk : 1≤k)
    (x y : Vertex ((k+1)*h) m)
    (he : x.1.val/(k+1) = y.1.val/(k+1)) : lineDist x y ≤ k := by
  have hx := Nat.mod_add_div x.1.val (k+1)
  have hy := Nat.mod_add_div y.1.val (k+1)
  have hx' := Nat.mod_lt x.1.val (show 0<k+1 by omega)
  have hy' := Nat.mod_lt y.1.val (show 0<k+1 by omega)
  rw [he] at hx
  unfold lineDist
  split
  · omega
  · simp only [adiff]
    omega

/-- Self-contained finite pigeonhole lemma; avoids newer library APIs. -/
theorem nat_nodup_bound (xs : List Nat) (n : Nat)
    (hn : xs.Nodup) (hb : ∀ x ∈ xs, x<n) : xs.length≤n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a tail =>
      have hh := hb a (by simp)
      omega
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a tail =>
      obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hn
      have han := hb a (by simp)
      let f : Nat → Nat := fun x => if x<a then x else x-1
      have hnodup : (tail.map f).Nodup := by
        apply List.pairwise_map.mpr
        apply ht.imp_of_mem
        intro x y hx hy hxy he
        have hax := ha x hx
        have hay := ha y hy
        dsimp [f] at he
        by_cases h1 : x<a <;> by_cases h2 : y<a <;> simp [h1,h2] at he <;> omega
      have hb' : ∀ x ∈ tail.map f, x<n := by
        intro x hx
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        have hbz := hb z (by simp [hz])
        have hneq := ha z hz
        dsimp [f]
        split <;> omega
      have hh := ih (tail.map f) hnodup hb'
      simp only [List.length_map] at hh
      simp only [List.length_cons]
      omega

theorem line_packing_bound (k h m : Nat) (hk : 1≤k)
    (xs : List (Vertex ((k+1)*h) m))
    (hp : Packing (lineMetric ((k+1)*h) m) k xs) :
    xs.length ≤ h := by
  let f := fun x : Vertex ((k+1)*h) m => x.1.val/(k+1)
  have hp' : xs.Pairwise (fun x y => k < lineDist x y) := hp
  have hn : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply hp'.imp
    intro x y hxy he
    have hh := same_block hk x y he
    omega
  have hsub : xs.map f ⊆ List.range h := by
    intro a ha
    obtain ⟨x,hx,he⟩ := List.mem_map.mp ha
    subst a
    apply List.mem_range.mpr
    have hh := x.1.isLt
    exact (Nat.div_lt_iff_lt_mul (show 0<k+1 by omega)).mpr
      (by simpa [Nat.mul_comm] using hh)
  have hh := nat_nodup_bound (xs.map f) h hn (fun a ha => List.mem_range.mp (hsub ha))
  simpa using hh

theorem energy_pairwise_eq {V : Type} (d e : V → V → Nat) (xs : List V)
    (h : xs.Pairwise (fun x y => d x y = e x y)) :
    energy d xs = energy e xs := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    have hrow : row d x tail = row e x tail := by
      clear ih ht h
      induction tail with
      | nil => rfl
      | cons y ys ih =>
        have h1 := hh y (by simp)
        have h2 := ih (fun z hz => hh z (by simp [hz]))
        simp [row,h1,h2]
    simp [energy,hrow,ih ht]

theorem tally_const (p : V → Bool) (xs : List V) (b : Bool)
    (h : ∀ x ∈ xs, p x = b) :
    tally p xs = if b then xs.length else 0 := by
  induction xs with
  | nil => simp [tally]
  | cons x ys ih =>
    have hx := h x (by simp)
    have hy := ih (fun y hy => h y (by simp [hy]))
    cases b <;> simp [tally,hx,hy] <;> omega

theorem tally_append (p : V → Bool) (xs ys : List V) :
    tally p (xs++ys) = tally p xs + tally p ys := by
  induction xs with
  | nil => simp [tally]
  | cons x tail ih =>
    simp only [List.cons_append,tally,ih]
    omega

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij he
  have hh := congrArg Fin.val he
  simp at hh
  omega

/-- Explicit finite connected metric (a clique blow-up of a path)
    with an r-element distinct terminal set attaining the lower bound. -/
theorem lower_witness (k h r : Nat) (hk : 1≤k) (hh : 1≤h) :
    ∃ (xs : List (Vertex ((k+1)*h) (r+1))),
      xs.Nodup ∧ xs.length=r ∧
      energy (lineMetric ((k+1)*h) (r+1)).d xs =
        pairs r + ((k+1)*h-2)*cap r := by
  classical
  let N := (k+1)*h
  have hN : 2≤N := by
    have ht := Nat.mul_le_mul (show 2≤k+1 by omega) hh
    simpa [N] using ht
  let a := r/2
  let b := (r+1)/2
  have hab : a+b=r := by dsimp [a,b]; omega
  let lo : Fin N := ⟨0,by omega⟩
  let hi : Fin N := ⟨N-1,by omega⟩
  have hlohi : lo ≠ hi := by
    intro he
    have ht := congrArg Fin.val he
    dsimp [lo,hi] at ht
    omega
  let leftMap : Fin a → Vertex N (r+1) :=
    fun i => (lo,⟨i.val,by have := i.isLt; omega⟩)
  let rightMap : Fin b → Vertex N (r+1) :=
    fun i => (hi,⟨i.val,by have := i.isLt; omega⟩)
  let A := (List.finRange a).map leftMap
  let B := (List.finRange b).map rightMap
  let xs := A++B
  have hA : ∀ x ∈ A, x.1=lo := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rfl
  have hB : ∀ x ∈ B, x.1=hi := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rfl
  have hnA : A.Nodup := by
    apply List.pairwise_map.mpr
    apply (finRange_nodup a).imp
    intro x y hn he
    apply hn
    apply Fin.ext
    exact congrArg (fun v : Vertex N (r+1) => v.2.val) he
  have hnB : B.Nodup := by
    apply List.pairwise_map.mpr
    apply (finRange_nodup b).imp
    intro x y hn he
    apply hn
    apply Fin.ext
    exact congrArg (fun v : Vertex N (r+1) => v.2.val) he
  have hn : xs.Nodup := by
    apply List.pairwise_append.mpr
    exact ⟨hnA,hnB,fun x hx y hy he => hlohi ((hA x hx).symm.trans
      ((congrArg Prod.fst he).trans (hB y hy)))⟩
  have hlen : xs.length=r := by simpa [xs,A,B] using hab
  let p : Vertex N (r+1) → Bool := fun x => decide (x.1=lo)
  have hpa : ∀ x ∈ A, p x=true := by
    intro x hx
    simp [p,hA x hx]
  have hpb : ∀ x ∈ B, p x=false := by
    intro x hx
    simp [p,hB x hx,Ne.symm hlohi]
  have htA : tally p A=a := by
    have ht := tally_const p A true hpa
    simpa [A] using ht
  have htB : tally p B=0 := by
    have ht := tally_const p B false hpb
    simpa using ht
  have ht : tally p xs=a := by
    simp [xs,tally_append,htA,htB]
  have htn := tally_total p xs
  have hneg : tally (fun x => !p x) xs=b := by omega
  have hsep : energy (sep p) xs=cap r := by
    rw [energy_sep,ht,hneg]
    rfl
  have hloc : ∀ x ∈ xs, x.1=lo ∨ x.1=hi := by
    intro x hx
    cases List.mem_append.mp hx with
    | inl h => exact Or.inl (hA x h)
    | inr h => exact Or.inr (hB x h)
  have he : xs.Pairwise (fun x y => lineDist x y = 1+(N-2)*sep p x y) := by
    apply hn.imp_of_mem
    intro x y hx hy hne
    cases hloc x hx with
    | inl hxl =>
      cases hloc y hy with
      | inl hyl => simp [lineDist,hne,sep,p,hxl,hyl,adiff]
      | inr hyh =>
        simp [lineDist,hne,sep,p,hxl,hyh,Ne.symm hlohi,adiff,lo,hi]
        omega
    | inr hxh =>
      cases hloc y hy with
      | inl hyl =>
        simp [lineDist,hne,sep,p,hxh,hyl,Ne.symm hlohi,adiff,lo,hi]
        omega
      | inr hyh => simp [lineDist,hne,sep,p,hxh,hyh,adiff,Ne.symm hlohi]
  refine ⟨xs,hn,hlen,?_⟩
  change energy lineDist xs=_
  rw [energy_pairwise_eq _ _ xs he,energy_add,energy_const,energy_scale,hlen,hsep]
  simp [N]

#print axioms line_packing_bound
#print axioms lower_witness


/-- One vertex in each block proves that the packing number is exactly h. -/
theorem line_packing_attains (k h m : Nat) (hk : 1≤k) (hm : 1≤m) :
    ∃ xs : List (Vertex ((k+1)*h) m),
      Packing (lineMetric ((k+1)*h) m) k xs ∧ xs.length=h := by
  let f : Fin h → Vertex ((k+1)*h) m := fun i =>
    (⟨(k+1)*i.val, Nat.mul_lt_mul_of_pos_left i.isLt (by omega)⟩, ⟨0,by omega⟩)
  refine ⟨(List.finRange h).map f,?_,by simp⟩
  change ((List.finRange h).map f).Pairwise (fun x y => k < lineDist x y)
  apply List.pairwise_map.mpr
  apply (finRange_nodup h).imp
  intro x y hne
  have hv : x.val ≠ y.val := fun he => hne (Fin.ext he)
  have hd : k+1 ≤ adiff (f x).1.val (f y).1.val := by
    change k+1 ≤ adiff ((k+1)*x.val) ((k+1)*y.val)
    by_cases hxy : x.val < y.val
    · have ht := Nat.mul_le_mul_left (k+1) (show x.val+1 ≤ y.val by omega)
      rw [Nat.mul_add,Nat.mul_one] at ht
      unfold adiff
      omega
    · have ht := Nat.mul_le_mul_left (k+1) (show y.val+1 ≤ x.val by omega)
      rw [Nat.mul_add,Nat.mul_one] at ht
      unfold adiff
      omega
  have hne' : f x ≠ f y := by
    intro he
    rw [he] at hd
    simp [adiff] at hd
  unfold lineDist
  simp only [hne',if_false]
  omega

/-- The two-sided theorem uses exactly h, not merely a packing bound. -/
theorem finite_sharp_family (k h r : Nat) (hk : 1≤k) (hh : 1≤h) :
    (∀ xs, Packing (lineMetric ((k+1)*h) (r+1)) k xs → xs.length≤h) ∧
    (∃ ps, Packing (lineMetric ((k+1)*h) (r+1)) k ps ∧ ps.length=h) ∧
    (∃ xs, xs.Nodup ∧ xs.length=r ∧
      energy (lineMetric ((k+1)*h) (r+1)).d xs =
        pairs r+((k+1)*h-2)*cap r) :=
  ⟨fun xs hp => line_packing_bound k h (r+1) hk xs hp,
   line_packing_attains k h (r+1) hk (by omega), lower_witness k h r hk hh⟩

#print axioms line_packing_attains
#print axioms finite_sharp_family


/-- No smaller rational coefficient works, even with an arbitrary fixed
    additive constant. The inequality is cleared of denominators:
    q * D <= p * h + A. We explicitly produce a finite witness violating it. -/
theorem no_smaller_rational_slope (k r p q A : Nat) (hk : 1≤k)
    (hc : p < q*(k+1)*cap r) :
    ∃ h : Nat, 1≤h ∧
      (∀ ps, Packing (lineMetric ((k+1)*h) (r+1)) k ps → ps.length≤h) ∧
      (∃ ps, Packing (lineMetric ((k+1)*h) (r+1)) k ps ∧ ps.length=h) ∧
      (∃ xs, xs.Nodup ∧ xs.length=r ∧
        p*h+A < q*energy (lineMetric ((k+1)*h) (r+1)).d xs) := by
  let h := A+q*2*cap r+1
  have hh : 1≤h := by dsimp [h]; omega
  obtain ⟨hp,ha,xs,hn,hxs,he⟩ := finite_sharp_family k h r hk hh
  refine ⟨h,hh,hp,ha,xs,hn,hxs,?_⟩
  have hN : 2≤(k+1)*h := by
    have ht := Nat.mul_le_mul (show 2≤k+1 by omega) hh
    simpa using ht
  have hsum : q*((k+1)*h-2)*cap r+q*2*cap r = q*(k+1)*cap r*h := by
    calc
      _ = q*(((k+1)*h-2)+2)*cap r := by simp only [Nat.mul_add,Nat.add_mul]
      _ = q*((k+1)*h)*cap r := by rw [Nat.sub_add_cancel hN]
      _ = _ := by ac_rfl
  have hm := Nat.mul_le_mul_right h (show p+1≤q*(k+1)*cap r by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm
  have hadd : A+q*2*cap r < h := by dsimp [h]; omega
  have hbig : p*h+A < q*((k+1)*h-2)*cap r := by omega
  calc
    p*h+A < q*((k+1)*h-2)*cap r := hbig
    _ = q*(((k+1)*h-2)*cap r) := Nat.mul_assoc _ _ _
    _ ≤ q*energy (lineMetric ((k+1)*h) (r+1)).d xs := by
      apply Nat.mul_le_mul_left
      rw [he]
      omega

#print axioms no_smaller_rational_slope

end PackingCuts.Sharpness

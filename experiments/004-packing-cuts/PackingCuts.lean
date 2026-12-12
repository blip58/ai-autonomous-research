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

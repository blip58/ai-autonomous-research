import Lean
import Std

namespace Friendship

inductive Vertex (m : Nat)
  | hub
  | leaf (i : Fin m) (side : Bool)
  deriving DecidableEq

inductive Kind
  | rim | spokeL | spokeR
  deriving DecidableEq

structure Edge (m : Nat) where
  petal : Fin m
  kind : Kind
  deriving DecidableEq

def ends {m : Nat} (e : Edge m) : List (Vertex m) :=
  match e.kind with
  | .rim => [.leaf e.petal false,.leaf e.petal true]
  | .spokeL => [.hub,.leaf e.petal false]
  | .spokeR => [.hub,.leaf e.petal true]

def meet {m : Nat} (e f : Edge m) : Prop :=
  ∃ v ∈ ends e, v ∈ ends f

def Matching {m : Nat} (xs : List (Edge m)) : Prop :=
  xs.Pairwise (fun e f => ¬ meet e f)

-- A matching is maximal exactly when it meets every edge of the graph.
def EdgeDominating {m : Nat} (xs : List (Edge m)) : Prop :=
  ∀ e : Edge m, ∃ f ∈ xs, meet e f

def rim {m : Nat} (i : Fin m) : Edge m := ⟨i,.rim⟩

theorem leaf_mem {m : Nat} (e : Edge m) (i : Fin m) (b : Bool)
    (h : Vertex.leaf i b ∈ ends e) : i=e.petal := by
  cases e with
  | mk p k =>
    cases k <;> simp [ends] at h <;> grind

theorem rim_meet_petal {m : Nat} (i : Fin m) (f : Edge m)
    (h : meet (rim i) f) : f.petal=i := by
  obtain ⟨v,hv,hf⟩ := h
  simp [rim,ends] at hv
  rcases hv with he|he
  · subst v
    exact (leaf_mem f i false hf).symm
  · subst v
    exact (leaf_mem f i true hf).symm

/-- Delete a single occurrence; every other value remains present. -/
theorem remove_one (xs : List Nat) (a : Nat) (ha : a∈xs) :
    ∃ ys : List Nat, xs.length=ys.length+1 ∧
      ∀ b, b≠a → b∈xs → b∈ys := by
  induction xs with
  | nil => simp at ha
  | cons x tail ih =>
    by_cases h : a=x
    · subst x
      refine ⟨tail,rfl,?_⟩
      intro b hne hb
      simpa [hne] using hb
    · have ht : a∈tail := by simpa [h] using ha
      obtain ⟨ys,hlen,hmem⟩ := ih ht
      refine ⟨x::ys,by simp only [List.length_cons]; omega,?_⟩
      intro b hne hb
      by_cases hb' : b=x
      · subst b
        simp
      · have hbt : b∈tail := by simpa [hb'] using hb
        exact List.mem_cons_of_mem _ (hmem b hne hbt)

theorem covering_length (xs : List Nat) (m : Nat)
    (h : ∀ i<m, i∈xs) : m≤xs.length := by
  induction m generalizing xs with
  | zero => omega
  | succ m ih =>
    obtain ⟨ys,hlen,hmem⟩ := remove_one xs m (h m (by omega))
    have hy : ∀ i<m, i∈ys := by
      intro i hi
      exact hmem i (by omega) (h i (by omega))
    have hh := ih ys hy
    omega

/-- Every edge-dominating set, not just every maximal matching, uses
    at least one edge in each of the m petals. -/
theorem saturation_lower {m : Nat} (xs : List (Edge m))
    (h : EdgeDominating xs) : m≤xs.length := by
  let ps := xs.map (fun e => e.petal.val)
  have hc : ∀ i<m, i∈ps := by
    intro i hi
    obtain ⟨f,hf,hm⟩ := h (rim ⟨i,hi⟩)
    have he := rim_meet_petal ⟨i,hi⟩ f hm
    apply List.mem_map.mpr
    exact ⟨f,hf,congrArg Fin.val he⟩
  have hh := covering_length ps m hc
  simpa [ps] using hh

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij he
  have hh := congrArg Fin.val he
  simp at hh
  omega

theorem rims_disjoint {m : Nat} (i j : Fin m) (hne : i≠j) :
    ¬ meet (rim i) (rim j) := by
  intro h
  have hh := rim_meet_petal i (rim j) h
  exact hne hh.symm

theorem rim_meets_every_edge {m : Nat} (e : Edge m) : meet e (rim e.petal) := by
  cases e with
  | mk i k =>
    cases k
    · exact ⟨.leaf i false,by simp [ends],by simp [ends,rim]⟩
    · exact ⟨.leaf i false,by simp [ends],by simp [ends,rim]⟩
    · exact ⟨.leaf i true,by simp [ends],by simp [ends,rim]⟩

theorem saturation_attained (m : Nat) :
    ∃ xs : List (Edge m), Matching xs ∧ EdgeDominating xs ∧ xs.length=m := by
  let xs := (List.finRange m).map rim
  refine ⟨xs,?_,?_,by simp [xs]⟩
  · unfold Matching
    apply List.pairwise_map.mpr
    exact (finRange_nodup m).imp (fun h => rims_disjoint _ _ h)
  · intro e
    refine ⟨rim e.petal,?_,rim_meets_every_edge e⟩
    apply List.mem_map.mpr
    exact ⟨e.petal,by simp,rfl⟩

/-- The graph's edges are exactly three per petal. -/
def allEdges (m : Nat) : List (Edge m) :=
  (List.finRange m).flatMap (fun i => [⟨i,.rim⟩,⟨i,.spokeL⟩,⟨i,.spokeR⟩])

theorem all_edges_mem {m : Nat} (e : Edge m) : e∈allEdges m := by
  apply List.mem_flatMap.mpr
  refine ⟨e.petal,by simp,?_⟩
  cases e with
  | mk i k => cases k <;> simp

def adj {m : Nat} (v w : Vertex m) : Prop :=
  v≠w ∧ ∃ e : Edge m, v∈ends e ∧ w∈ends e

theorem adjacent_hub_leaf {m : Nat} (i : Fin m) (b : Bool) :
    adj (.hub : Vertex m) (.leaf i b) := by
  cases b
  · exact ⟨by simp,⟨⟨i,.spokeL⟩,by simp [ends],by simp [ends]⟩⟩
  · exact ⟨by simp,⟨⟨i,.spokeR⟩,by simp [ends],by simp [ends]⟩⟩

-- Degree counts on the edge list: hub has 2m incident edges; each leaf has two.
def deg {m : Nat} (v : Vertex m) : Nat :=
  ((allEdges m).filter (fun e => decide (v∈ends e))).length

theorem hub_count {m : Nat} (xs : List (Fin m)) :
    ((xs.flatMap (fun i => [⟨i,.rim⟩,⟨i,.spokeL⟩,⟨i,.spokeR⟩])).filter
      (fun e : Edge m => decide ((.hub : Vertex m)∈ends e))).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih]
    simp [ends] <;> omega

theorem degree_hub (m : Nat) : deg (.hub : Vertex m)=2*m := by
  unfold deg allEdges
  rw [hub_count]
  simp

theorem leaf_count {m : Nat} (i : Fin m) (b : Bool) (xs : List (Fin m))
    (hn : xs.Nodup) :
    ((xs.flatMap (fun j => [⟨j,.rim⟩,⟨j,.spokeL⟩,⟨j,.spokeR⟩])).filter
      (fun e : Edge m => decide ((Vertex.leaf i b)∈ends e))).length =
      if i∈xs then 2 else 0 := by
  induction xs with
  | nil => simp
  | cons j tail ih =>
    obtain ⟨hj,ht⟩ := List.pairwise_cons.mp hn
    have hh := ih ht
    by_cases he : i=j
    · subst j
      have hnot : i∉tail := by
        intro h
        exact hj i h rfl
      rw [List.flatMap_cons,List.filter_append,List.length_append]
      rw [hh]
      cases b <;> simp [ends,hnot]
    · rw [List.flatMap_cons,List.filter_append,List.length_append]
      rw [hh]
      cases b <;> simp [ends,he,Ne.symm he]

theorem degree_leaf {m : Nat} (i : Fin m) (b : Bool) : deg (.leaf i b)=2 := by
  unfold deg allEdges
  rw [leaf_count i b _ (finRange_nodup m)]
  simp

/-- All harmonic contributions, scaled by 2(m+1).
    Rim weight is m+1; spoke weight is 2. -/
def edgeWeight {m : Nat} (e : Edge m) : Nat :=
  match e.kind with
  | .rim => m+1
  | _ => 2

def endpointDegrees {m : Nat} (e : Edge m) : Nat :=
  ((ends e).map deg).sum

theorem exact_edge_weight {m : Nat} (e : Edge m) :
    edgeWeight e * endpointDegrees e=4*(m+1) := by
  cases e with
  | mk i k =>
    cases k <;> simp [edgeWeight,endpointDegrees,ends,degree_hub,degree_leaf,Nat.mul_add,Nat.add_mul] <;> omega

theorem weight_sum {m : Nat} (xs : List (Fin m)) :
    ((xs.flatMap (fun i => [⟨i,.rim⟩,⟨i,.spokeL⟩,⟨i,.spokeR⟩])).map
      (edgeWeight : Edge m → Nat)).sum = (m+5)*xs.length := by
  induction xs with
  | nil => simp
  | cons i tail ih =>
    simp [List.flatMap_cons,edgeWeight,ih,Nat.mul_add,Nat.mul_succ]
    omega

theorem scaled_harmonic (m : Nat) :
    ((allEdges m).map edgeWeight).sum=m*(m+5) := by
  unfold allEdges
  rw [weight_sum]
  simp [Nat.mul_comm]

/-- For every m≥4, every maximal matching has size strictly above the
    harmonic index, expressed without division. The rim matching attains m. -/
theorem infinite_counterexamples (m : Nat) (hm : 4≤m) :
    (∀ e : Edge m, edgeWeight e * endpointDegrees e=4*(m+1)) ∧
    ((allEdges m).map edgeWeight).sum=m*(m+5) ∧
    (∃ xs : List (Edge m), Matching xs ∧ EdgeDominating xs ∧ xs.length=m) ∧
    (∀ xs : List (Edge m), Matching xs → EdgeDominating xs →
      ((allEdges m).map edgeWeight).sum < 2*(m+1)*xs.length) := by
  refine ⟨exact_edge_weight,scaled_harmonic m,saturation_attained m,?_⟩
  intro xs _ hd
  have h := saturation_lower xs hd
  have h1 := Nat.mul_le_mul_left (2*(m+1)) h
  have h2 := Nat.mul_lt_mul_of_pos_left (show m+5<2*(m+1) by omega) (show 0<m by omega)
  rw [scaled_harmonic]
  have h3 : m*(2*(m+1))=2*(m+1)*m := by ac_rfl
  omega

#print axioms infinite_counterexamples
end Friendship

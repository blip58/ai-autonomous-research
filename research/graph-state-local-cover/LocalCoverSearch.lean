import Std

/-!
Executable certificate for a graph-state local cover counterexample.
All row arithmetic is binary. 21 vertex bits fit inside independent
32-bit lanes of a natural number. This file checks concrete finite
computations, not the general linear algebra or quantum reduction.
-/
namespace LocalCover

def graph : List Nat := [
  1713500, 765776, 763297, 443169, 1749443, 451084, 781971, 1374804, 132127,
  1543402, 512839, 352962, 2065552, 1509623, 789736, 530174, 1719878,
  1652607, 1605288, 512087, 471697]

def lane : Nat := 4294967295
def sites : Nat := 2097151
def ones : Nat := ((1 <<< (32*42)) - 1) / lane

-- Any vector v=0 induces the identity. Otherwise p is its lowest set
-- bit and the product xors v into every lane containing that pivot.
def project (v rows : Nat) : Nat :=
  if v == 0 then rows else
    let p := v ^^^ (v &&& (v-1))
    rows ^^^ ((rows &&& (ones*p)) * (v / p))

def initial : Nat → List Nat → Nat
  | _, [] => 0
  | i, a :: rest => i ||| (a <<< 32) ||| (initial (i*2) rest <<< 64)

-- Count disjoint sites for which BOTH rows are independent modulo
-- all prefix pivots and all rows from previously counted sites.
def block : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, need, rows =>
    let u := rows &&& lane
    let v := (rows >>> 32) &&& lane
    let rest := rows >>> 64
    if u == 0 || v == 0 || u == v then block k need rest
    else if need == 1 then true
    else block k (need-1) (project (project u v) (project u rest))

def pruned (remaining rank rows : Nat) : Bool :=
  if rank ≥ 15 then true
  else if rank < 9 then false
  else block remaining (15-rank) rows

-- Z, X, Y branch in that order. A rank below 14 returns a sentinel
-- outside the 42-bit word domain, so comparison with the table fails.
def scan : Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, rank, _, _, word =>
    if rank < 14 then [1 <<< 42] else if rank == 14 then [word] else []
  | k+1, rank, rows, i, word =>
    if pruned (k+1) rank rows then [] else
    let u := rows &&& lane
    let v := (rows >>> 32) &&& lane
    let rest := rows >>> 64
    let run := fun a w => scan k (if a == 0 then rank else rank+1)
      (project a rest) (i*2) w
    run u word ++ run v (word+i) ++ run (u ^^^ v) (word+(i <<< 21))

def surviving : List Nat := scan 21 0 (initial 1 graph) 1 0

def expected : List Nat := [
  3585442332800, 1143619354690, 562994807874, 1181468541522, 2311800696198,
  2311934913958, 2311867805126, 3414834751070, 1104062616064, 1931808354328,
  2474304463905, 2290379545, 137666768657, 2478599431203, 2327940301899,
  1129912140363, 1160799223875, 580174677059, 2754550665271, 2823270117431,
  2771730501687, 2315399005219, 2474308660257, 2491352138760, 928251907224,
  932546871444, 928251906204, 928268681364, 930407778456, 1143621460034,
  562996913218, 2311315730118, 597356651590, 597355635782, 2865098335302,
  3339784000034, 700175770690, 562736817346, 563005318210, 73046439136]

set_option maxRecDepth 4096
set_option maxHeartbeats 0

-- Split the 3^21 search into 81 disjoint jobs. Job i fixes the first
-- four choices using the four ternary digits of i, low digit first.
def prefixScan : Nat → Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, _, rank, rows, i, w => scan 17 rank rows i w
  | k+1, j, rank, rows, i, w =>
    let u := rows &&& lane
    let v := (rows >>> 32) &&& lane
    let a := if j%3 == 0 then u else if j%3 == 1 then v else u ^^^ v
    let axis := if j%3 == 0 then 0 else if j%3 == 1 then i else (i <<< 21)
    prefixScan k (j/3) (if a == 0 then rank else rank+1)
      (project a (rows >>> 64)) (i*2) (w+axis)

def wordPrefix : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, j =>
    let axis := if j%3 == 0 then 0 else if j%3 == 1 then 1 else (1 <<< 21)
    axis + 2 * wordPrefix k (j/3)

def job (j : Nat) : Prop :=
  prefixScan 4 j 0 (initial 1 graph) 1 0 =
    expected.filter fun w => (w &&& (15 + (15 <<< 21))) == wordPrefix 4 j

def allJobs : Nat → Prop
  | 0 => True
  | i+1 => job i ∧ allJobs i

private theorem case0 : job 0 := by unfold job; decide +kernel
private theorem case1 : job 1 := by unfold job; decide +kernel
private theorem case2 : job 2 := by unfold job; decide +kernel
private theorem case3 : job 3 := by unfold job; decide +kernel
private theorem case4 : job 4 := by unfold job; decide +kernel
private theorem case5 : job 5 := by unfold job; decide +kernel
private theorem case6 : job 6 := by unfold job; decide +kernel
private theorem case7 : job 7 := by unfold job; decide +kernel
private theorem case8 : job 8 := by unfold job; decide +kernel
private theorem case9 : job 9 := by unfold job; decide +kernel
private theorem case10 : job 10 := by unfold job; decide +kernel
private theorem case11 : job 11 := by unfold job; decide +kernel
private theorem case12 : job 12 := by unfold job; decide +kernel
private theorem case13 : job 13 := by unfold job; decide +kernel
private theorem case14 : job 14 := by unfold job; decide +kernel
private theorem case15 : job 15 := by unfold job; decide +kernel
private theorem case16 : job 16 := by unfold job; decide +kernel
private theorem case17 : job 17 := by unfold job; decide +kernel
private theorem case18 : job 18 := by unfold job; decide +kernel
private theorem case19 : job 19 := by unfold job; decide +kernel
private theorem case20 : job 20 := by unfold job; decide +kernel
private theorem case21 : job 21 := by unfold job; decide +kernel
private theorem case22 : job 22 := by unfold job; decide +kernel
private theorem case23 : job 23 := by unfold job; decide +kernel
private theorem case24 : job 24 := by unfold job; decide +kernel
private theorem case25 : job 25 := by unfold job; decide +kernel
private theorem case26 : job 26 := by unfold job; decide +kernel
private theorem case27 : job 27 := by unfold job; decide +kernel
private theorem case28 : job 28 := by unfold job; decide +kernel
private theorem case29 : job 29 := by unfold job; decide +kernel
private theorem case30 : job 30 := by unfold job; decide +kernel
private theorem case31 : job 31 := by unfold job; decide +kernel
private theorem case32 : job 32 := by unfold job; decide +kernel
private theorem case33 : job 33 := by unfold job; decide +kernel
private theorem case34 : job 34 := by unfold job; decide +kernel
private theorem case35 : job 35 := by unfold job; decide +kernel
private theorem case36 : job 36 := by unfold job; decide +kernel
private theorem case37 : job 37 := by unfold job; decide +kernel
private theorem case38 : job 38 := by unfold job; decide +kernel
private theorem case39 : job 39 := by unfold job; decide +kernel
private theorem case40 : job 40 := by unfold job; decide +kernel
private theorem case41 : job 41 := by unfold job; decide +kernel
private theorem case42 : job 42 := by unfold job; decide +kernel
private theorem case43 : job 43 := by unfold job; decide +kernel
private theorem case44 : job 44 := by unfold job; decide +kernel
private theorem case45 : job 45 := by unfold job; decide +kernel
private theorem case46 : job 46 := by unfold job; decide +kernel
private theorem case47 : job 47 := by unfold job; decide +kernel
private theorem case48 : job 48 := by unfold job; decide +kernel
private theorem case49 : job 49 := by unfold job; decide +kernel
private theorem case50 : job 50 := by unfold job; decide +kernel
private theorem case51 : job 51 := by unfold job; decide +kernel
private theorem case52 : job 52 := by unfold job; decide +kernel
private theorem case53 : job 53 := by unfold job; decide +kernel
private theorem case54 : job 54 := by unfold job; decide +kernel
private theorem case55 : job 55 := by unfold job; decide +kernel
private theorem case56 : job 56 := by unfold job; decide +kernel
private theorem case57 : job 57 := by unfold job; decide +kernel
private theorem case58 : job 58 := by unfold job; decide +kernel
private theorem case59 : job 59 := by unfold job; decide +kernel
private theorem case60 : job 60 := by unfold job; decide +kernel
private theorem case61 : job 61 := by unfold job; decide +kernel
private theorem case62 : job 62 := by unfold job; decide +kernel
private theorem case63 : job 63 := by unfold job; decide +kernel
private theorem case64 : job 64 := by unfold job; decide +kernel
private theorem case65 : job 65 := by unfold job; decide +kernel
private theorem case66 : job 66 := by unfold job; decide +kernel
private theorem case67 : job 67 := by unfold job; decide +kernel
private theorem case68 : job 68 := by unfold job; decide +kernel
private theorem case69 : job 69 := by unfold job; decide +kernel
private theorem case70 : job 70 := by unfold job; decide +kernel
private theorem case71 : job 71 := by unfold job; decide +kernel
private theorem case72 : job 72 := by unfold job; decide +kernel
private theorem case73 : job 73 := by unfold job; decide +kernel
private theorem case74 : job 74 := by unfold job; decide +kernel
private theorem case75 : job 75 := by unfold job; decide +kernel
private theorem case76 : job 76 := by unfold job; decide +kernel
private theorem case77 : job 77 := by unfold job; decide +kernel
private theorem case78 : job 78 := by unfold job; decide +kernel
private theorem case79 : job 79 := by unfold job; decide +kernel
private theorem case80 : job 80 := by unfold job; decide +kernel

theorem exhaustive : allJobs 81 :=
  ⟨case80, case79, case78, case77, case76, case75, case74, case73, case72, case71, case70, case69, case68, case67, case66, case65, case64, case63, case62, case61, case60, case59, case58, case57, case56, case55, case54, case53, case52, case51, case50, case49, case48, case47, case46, case45, case44, case43, case42, case41, case40, case39, case38, case37, case36, case35, case34, case33, case32, case31, case30, case29, case28, case27, case26, case25, case24, case23, case22, case21, case20, case19, case18, case17, case16, case15, case14, case13, case12, case11, case10, case9, case8, case7, case6, case5, case4, case3, case2, case1, case0, trivial⟩

#print axioms exhaustive

end LocalCover

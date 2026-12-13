import LocalCoverSearch

namespace LocalCover

set_option maxRecDepth 4096
set_option maxHeartbeats 0

/-!
Kernel-only checks of the finite table supplied alongside exhaustive.
A record consists of the axis code and seven packed kernel vectors, with
the first vector in the least significant 32-bit lane.
-/

abbrev Entry := Nat × Nat

def table : List Entry := [
  (3585442332800, 0x00100608_000802c8_000400c8_00020640_00004048_000010c0_00000028),
  (1143619354690, 0x00081042_00041008_0002104a_0000904a_0000400a_0000024a_00000028),
  (562994807874, 0x00100442_00080400_000408c8_000200c8_00010882_00001082_00000028),
  (1181468541522, 0x00081042_0002104a_0001028a_0000909a_00005058_00000a08_00000028),
  (2311800696198, 0x00104e96_00084590_00041194_00021780_00014914_00009a94_00002a92),
  (2311934913958, 0x00104974_00084272_00041194_00021780_00014914_00009d76_00002a92),
  (2311867805126, 0x0010d3e0_0008d8e6_00041194_00021062_00014914_00002a92_000007e2),
  (3414834751070, 0x00102276_0008145e_00021062_000106be_000094ae_000062da_00000e3c),
  (1104062616064, 0x00080010_00020018_00008018_0000120a_00000a08_00000042_00000028),
  (1931808354328, 0x00080816_00040210_0002021e_0000200e_00001802_0000041c_00000042),
  (2474304463905, 0x00100061_000800e1_000220a1_00010001_0000a0c0_000060c0_000004e1),
  (2290379545, 0x00040045_0000405d_0000204c_00000818_0000041c_0000025d_00000111),
  (137666768657, 0x0010001d_00040045_00010220_00002211_00000a45_0000066d_00000111),
  (2478599431203, 0x001008e2_000800e1_000220a1_00010882_0000a843_000060c0_000004e1),
  (2327940301899, 0x00100469_00080400_00041020_00021062_00009049_00004022_00002061),
  (1129912140363, 0x000800c0_000200e0_000100eb_00002061_00001082_00000869_00000249),
  (1160799223875, 0x00081042_00041020_00021062_0000904a_00004022_00002061_0000024a),
  (580174677059, 0x0010046a_00080400_000408c8_000200e0_00010882_00002061_00001082),
  (2754550665271, 0x001008e2_00040814_00020874_00010882_000080e5_000010d1_00000295),
  (2823270117431, 0x001008e2_00040814_00020874_00010882_0000a810_000010d1_00000295),
  (2771730501687, 0x001008e2_00040814_00020874_00010882_000028f5_000010d1_00000295),
  (2315399005219, 0x001008e2_000800e1_00010882_000080c5_00004866_000010a2_000004e1),
  (2474308660257, 0x0010a0a1_000800e1_000220a1_0001a0c1_000060c0_00000883_000004e1),
  (2491352138760, 0x00100088_00080008_00020001_00008089_00004089_00002088_00000408),
  (928251907224, 0x00040091_00020001_00008011_00004091_00000818_00000408_00000101),
  (932546871444, 0x00040085_00020001_00008005_00004085_00000885_00000101_00000014),
  (928251906204, 0x00040085_00020001_00008005_00004085_0000080c_00000101_00000014),
  (928268681364, 0x0004000c_00020001_00008005_0000400c_00000101_00000089_00000014),
  (930407778456, 0x00040091_00020001_00008011_00004091_00000818_0000041c_00000101),
  (1143621460034, 0x00081042_00041020_00021062_0000904a_00004022_00002049_0000024a),
  (562996913218, 0x0010046a_00080400_000408c8_000200e0_00010882_00002049_00001082),
  (2311315730118, 0x00100f06_00040628_00020ae7_0001442d_0000c181_00002049_00001a85),
  (597356651590, 0x0010046a_00080400_0004184a_00021062_00010882_00004caf_00002049),
  (597355635782, 0x00080400_0004184a_00021062_00010882_00009cc7_00004caf_00002049),
  (2865098335302, 0x001098ad_00080400_0004184a_00021062_00010882_00004caf_00002049),
  (3339784000034, 0x00100217_00088670_00028685_00010277_00004293_00001430_00000af5),
  (700175770690, 0x0010046a_00080400_0004184a_00021062_0001040f_00005c2d_00002049),
  (562736817346, 0x0010046a_00080400_000414c7_00021062_000050a0_00002049_00000c8d),
  (563005318210, 0x0010046a_00080400_0004184a_00021062_00010882_00005c2d_00002049),
  (73046439136, 0x000800a3_00008087_00002006_0000102c_0000082e_000004a3_0000004f)]

def packedRank : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, rows =>
    let u := rows &&& lane
    let tail := rows >>> 32
    if u == 0 then packedRank k tail else 1 + packedRank k (project u tail)

-- Parallel parity of 32-bit lanes: after each xor the bottom bit is
-- the parity of 2,4,8,16,32 consecutive bits, respectively.
def perpendicular (basis row : Nat) : Bool :=
  let a := basis &&& (ones * row)
  let b := a ^^^ (a >>> 1)
  let c := b ^^^ (b >>> 2)
  let d := c ^^^ (c >>> 4)
  let e := d ^^^ (d >>> 8)
  let f := e ^^^ (e >>> 16)
  (f &&& ones) == 0

def annihilates (s : Entry) : Nat → List Nat → Bool
  | _, [] => true
  | bit, a :: rest =>
    let row := if (s.1 &&& bit) != 0 then a
      else if (s.1 &&& (bit <<< 21)) != 0 then a ^^^ bit else bit
    perpendicular s.2 row && annihilates s (2*bit) rest

def entryOK (s : Entry) : Bool :=
  s.1 < (1 <<< 42) && ((s.1 &&& (s.1 >>> 21)) == 0) &&
  s.2 < (1 <<< 224) && ((s.2 &&& (ones * (lane ^^^ sites))) == 0) &&
  packedRank 7 s.2 == 7 && annihilates s 1 graph

def diff (a b : Nat) : Nat :=
  let d := a ^^^ b
  d ||| (d >>> 21)

def twoAxes (a b c : Nat) : Bool :=
  (sites &&& diff a b &&& diff b c &&& diff a c) == 0

def combined (a b c : Entry) : Nat :=
  packedRank 21 (a.2 ||| (b.2 <<< 224) ||| (c.2 <<< 448))

def threeCover : Bool :=
  combined (table[0]!) (table[25]!) (table[30]!) == 21

def restrictedOK (a b c : Entry) : Bool :=
  !(twoAxes a.1 b.1 c.1) || combined a b c ≤ 18

def checkPairs (a : Entry) : List Entry → Bool
  | [] => true
  | b :: tail => tail.all (restrictedOK a b) && checkPairs a tail

def checkSlice (i : Nat) : Bool :=
  match table.drop i with
  | [] => true
  | a :: tail => checkPairs a tail

def allSlices : Nat → Prop
  | 0 => True
  | i+1 => checkSlice i = true ∧ allSlices i

def vertexSet := List.range 21
def adjacent (g : List Nat) (i j : Nat) : Bool := (g[i]!).testBit j

def simple (g : List Nat) : Bool :=
  g.length == 21 && vertexSet.all fun i =>
    g[i]! < (1 <<< 21) && !(adjacent g i i) &&
      vertexSet.all (fun j => adjacent g i j == adjacent g j i)

def localComplement (g : List Nat) (v : Nat) : List Nat :=
  vertexSet.map fun i =>
    if adjacent g v i then g[i]! ^^^ g[v]! ^^^ (1 <<< i) else g[i]!

def lcGraph := [19,8,5,7,17,18,1,15].foldl localComplement graph

def color : List Nat := [0,1,0,2,2,0,2,2,2,1,1,0,3,3,3,0,1,1,2,3,3]

def fourColorableWitness : Bool :=
  simple lcGraph && color.length == 21 && color.all (· < 4) &&
    vertexSet.all fun i => vertexSet.all fun j =>
      !(adjacent lcGraph i j) || color[i]! != color[j]!

theorem graphOK : simple graph = true := by decide +kernel
theorem wordsOK : table.map Prod.fst = expected ∧ table.length = 40 := by decide +kernel
theorem upperOK : threeCover = true := by decide +kernel
theorem coloringOK : fourColorableWitness = true := by decide +kernel
theorem kernelsOK : table.all entryOK = true := by decide +kernel

private theorem slice0 : checkSlice 0 = true := by decide +kernel
private theorem slice1 : checkSlice 1 = true := by decide +kernel
private theorem slice2 : checkSlice 2 = true := by decide +kernel
private theorem slice3 : checkSlice 3 = true := by decide +kernel
private theorem slice4 : checkSlice 4 = true := by decide +kernel
private theorem slice5 : checkSlice 5 = true := by decide +kernel
private theorem slice6 : checkSlice 6 = true := by decide +kernel
private theorem slice7 : checkSlice 7 = true := by decide +kernel
private theorem slice8 : checkSlice 8 = true := by decide +kernel
private theorem slice9 : checkSlice 9 = true := by decide +kernel
private theorem slice10 : checkSlice 10 = true := by decide +kernel
private theorem slice11 : checkSlice 11 = true := by decide +kernel
private theorem slice12 : checkSlice 12 = true := by decide +kernel
private theorem slice13 : checkSlice 13 = true := by decide +kernel
private theorem slice14 : checkSlice 14 = true := by decide +kernel
private theorem slice15 : checkSlice 15 = true := by decide +kernel
private theorem slice16 : checkSlice 16 = true := by decide +kernel
private theorem slice17 : checkSlice 17 = true := by decide +kernel
private theorem slice18 : checkSlice 18 = true := by decide +kernel
private theorem slice19 : checkSlice 19 = true := by decide +kernel
private theorem slice20 : checkSlice 20 = true := by decide +kernel
private theorem slice21 : checkSlice 21 = true := by decide +kernel
private theorem slice22 : checkSlice 22 = true := by decide +kernel
private theorem slice23 : checkSlice 23 = true := by decide +kernel
private theorem slice24 : checkSlice 24 = true := by decide +kernel
private theorem slice25 : checkSlice 25 = true := by decide +kernel
private theorem slice26 : checkSlice 26 = true := by decide +kernel
private theorem slice27 : checkSlice 27 = true := by decide +kernel
private theorem slice28 : checkSlice 28 = true := by decide +kernel
private theorem slice29 : checkSlice 29 = true := by decide +kernel
private theorem slice30 : checkSlice 30 = true := by decide +kernel
private theorem slice31 : checkSlice 31 = true := by decide +kernel
private theorem slice32 : checkSlice 32 = true := by decide +kernel
private theorem slice33 : checkSlice 33 = true := by decide +kernel
private theorem slice34 : checkSlice 34 = true := by decide +kernel
private theorem slice35 : checkSlice 35 = true := by decide +kernel
private theorem slice36 : checkSlice 36 = true := by decide +kernel
private theorem slice37 : checkSlice 37 = true := by decide +kernel
private theorem slice38 : checkSlice 38 = true := by decide +kernel
private theorem slice39 : checkSlice 39 = true := by decide +kernel

theorem restricted : allSlices 40 :=
  ⟨slice39, slice38, slice37, slice36, slice35, slice34, slice33, slice32, slice31, slice30, slice29, slice28, slice27, slice26, slice25, slice24, slice23, slice22, slice21, slice20, slice19, slice18, slice17, slice16, slice15, slice14, slice13, slice12, slice11, slice10, slice9, slice8, slice7, slice6, slice5, slice4, slice3, slice2, slice1, slice0, trivial⟩

/-- Joint certificate for the finite computations used in the accompanying
    proof. The interpretation via ranks and graph states is on paper. -/
theorem certificate :
    simple graph = true ∧ allJobs 81 ∧ (table.map Prod.fst = expected ∧ table.length = 40) ∧
      table.all entryOK = true ∧ threeCover = true ∧ allSlices 40 ∧
      fourColorableWitness = true :=
  ⟨graphOK, exhaustive, wordsOK, kernelsOK, upperOK, restricted, coloringOK⟩

#print axioms graphOK
#print axioms wordsOK
#print axioms kernelsOK
#print axioms upperOK
#print axioms restricted
#print axioms coloringOK
#print axioms certificate

end LocalCover

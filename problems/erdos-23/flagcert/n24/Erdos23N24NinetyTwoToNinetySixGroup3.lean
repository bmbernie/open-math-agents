import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup3
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4c}) := [
  (609442245453305852280000000000000, ⟨ThresholdRootedRow.ofLower (k := 6) (by decide) 0x4c, rfl, rfl⟩),
  (3116731923013679253360000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4c (-5) (fun p => (p.testBit 0).toNat), rfl, rfl⟩),
  (8098075486503835953120000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4c (-6) (fun p => (p.testBit 3).toNat), rfl, rfl⟩),
  (2595344748461002137600000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4c (-7) (fun p => (p.testBit 5).toNat), rfl, rfl⟩),
  (313537782811244939640000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4c 0x1 0x1515153d15141400 0x0, rfl, rfl⟩),
  (1298929199174975615940000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4c 0x23 0x1110100015111131 0x0, rfl, rfl⟩)
]

def part6 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4c}) := [
  (700116140500055308260000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4c 0x3c 0xe0004042f 0x0, rfl, rfl⟩),
  (403918226657950005540000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4c 0x0 0x1514142a14141428 0x0, rfl, rfl⟩),
  (698058403369408224990000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4c [(0x2, -11300), (0x3, 2261), (0x4, 11300), (0x5, -2261), (0xa, 23539), (0xc, -23539), (0x12, 23539), (0x14, -23539), (0x1a, -35576), (0x1c, 35576), (0x22, 15270), (0x23, -6887), (0x24, -15270), (0x25, 6887), (0x2a, 25584), (0x2c, -25584), (0x32, 25584), (0x34, -25584), (0x3a, -30060), (0x3c, 30060)], rfl, rfl⟩),
  (532582446789024079140000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4c 0x3a 0x230010103b 0x0, rfl, rfl⟩),
  (902729386202801628240000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4c 0x0 0x1514142b14141428 0x0, rfl, rfl⟩),
  (1059413909349001061394000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4c [(0x2, 22137), (0x3, 12478), (0x4, -22137), (0x5, -12478), (0xa, 896), (0xc, -896), (0x12, 896), (0x14, -896), (0x1a, -53628), (0x1c, 53628), (0x22, -18183), (0x23, -19938), (0x24, 18183), (0x25, 19938), (0x2a, 18117), (0x2c, -18117), (0x32, 18117), (0x34, -18117), (0x3a, -9599), (0x3c, 9599)], rfl, rfl⟩)
]

def part12 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4c}) := [
  (26336230963742609910000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4c [(0x2, 6381), (0x3, 5040), (0x4, -6381), (0x5, -5040), (0xa, -15739), (0xc, 15739), (0x12, -15739), (0x14, 15739), (0x1a, 47613), (0x1c, -47613), (0x22, 35249), (0x23, 21674), (0x24, -35249), (0x25, -21674), (0x2a, -13339), (0x2c, 13339), (0x32, -13339), (0x34, 13339), (0x3a, 10167), (0x3c, -10167)], rfl, rfl⟩),
  (1042882527869637022260000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4c 0x5 0x1515151d15050504 0x0, rfl, rfl⟩),
  (3298868060147870364000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4c [(0x0, -21164), (0x1, 9226), (0x2, 13226), (0x3, 2573), (0x4, 13226), (0x5, 2573), (0x8, 8435), (0xa, -23), (0xc, -23), (0x10, 8435), (0x12, -23), (0x14, -23), (0x18, 38496), (0x1a, 562), (0x1c, 562), (0x20, -72505), (0x21, 31652), (0x22, 7123), (0x23, -6930), (0x24, 7123), (0x25, -6930), (0x28, 7580), (0x2a, -3268), (0x2c, -3268), (0x30, 7580), (0x32, -3268), (0x34, -3268), (0x38, -28962), (0x3a, 3621), (0x3c, 3621)], rfl, rfl⟩),
  (835748311314667554342000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4c [(0x2, 20059), (0x3, 14667), (0x4, -20059), (0x5, -14667), (0xa, 1797), (0xc, -1797), (0x12, 1797), (0x14, -1797), (0x1a, -42167), (0x1c, 42167), (0x22, -45612), (0x23, -11783), (0x24, 45612), (0x25, 11783), (0x2a, 13258), (0x2c, -13258), (0x32, 13258), (0x34, -13258), (0x3a, 5218), (0x3c, -5218)], rfl, rfl⟩),
  (212190139979858018286000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4c [(0x0, 26541), (0x1, 17713), (0x2, 7388), (0x3, 8748), (0x4, 7388), (0x5, 8748), (0x8, 17954), (0xa, 5122), (0xc, 5122), (0x10, 17954), (0x12, 5122), (0x14, 5122), (0x18, 26747), (0x1a, -2404), (0x1c, -2404), (0x20, -33828), (0x21, 26668), (0x22, -11281), (0x23, -23566), (0x24, -11281), (0x25, -23566), (0x28, -26775), (0x2a, -11152), (0x2c, -11152), (0x30, -26775), (0x32, -11152), (0x34, -11152), (0x38, -39804), (0x3a, -15915), (0x3c, -15915)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x4c, [part0, part6, part12].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup3

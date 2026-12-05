import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup14
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x44c}) := [
  (1313024150939213956320000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x44c (-6) (fun p => (p.testBit 3).toNat), rfl, rfl⟩),
  (239307153482404382760000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x44c 0x1 0x1515151515151510 0x0, rfl, rfl⟩),
  (1218618399430663862400000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x44c 0x3a 0x1010101010103a 0x0, rfl, rfl⟩),
  (220510087558828895520000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x44c 0x3 0x1515151015101030 0x0, rfl, rfl⟩),
  (42010189293420214020000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x44c [(0x0, 5910), (0x1, 51265), (0x2, -7955), (0x3, -978), (0x4, -7955), (0x5, -978), (0x8, 32238), (0xa, 1702), (0xc, 1702), (0x10, 32238), (0x12, 1702), (0x14, 1702), (0x18, -9299), (0x1a, -25184), (0x1c, -25184), (0x20, 32238), (0x22, 1702), (0x24, 1702), (0x28, -9299), (0x2a, -25184), (0x2c, -25184), (0x30, -9299), (0x32, -25184), (0x34, -25184), (0x38, 2764), (0x3a, 611), (0x3c, 611)], rfl, rfl⟩),
  (626249534368270220562000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x44c [(0x0, 176), (0x1, -11110), (0x2, -5455), (0x3, 7634), (0x4, -5455), (0x5, 7634), (0x8, -37396), (0xa, -15355), (0xc, -15355), (0x10, -37396), (0x12, -15355), (0x14, -15355), (0x18, 3541), (0x1a, 23845), (0x1c, 23845), (0x20, -37396), (0x22, -15355), (0x24, -15355), (0x28, 3541), (0x2a, 23845), (0x2c, 23845), (0x30, 3541), (0x32, 23845), (0x34, 23845), (0x38, 24925), (0x3a, -3178), (0x3c, -3178)], rfl, rfl⟩)
]

def part6 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x44c}) := [
  (145531058294100662568000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x44c [(0x0, -17457), (0x1, -5846), (0x2, 15161), (0x3, 12324), (0x4, 15161), (0x5, 12324), (0x8, -2150), (0xa, 5281), (0xc, 5281), (0x10, -2150), (0x12, 5281), (0x14, 5281), (0x18, -44221), (0x1a, -4811), (0x1c, -4811), (0x20, -2150), (0x22, 5281), (0x24, 5281), (0x28, -44221), (0x2a, -4811), (0x2c, -4811), (0x30, -44221), (0x32, -4811), (0x34, -4811), (0x38, 51176), (0x3a, -6780), (0x3c, -6780)], rfl, rfl⟩),
  (82417885262271032166000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x44c [(0x2, -8435), (0x3, 24645), (0x4, 8435), (0x5, -24645), (0xa, 31017), (0xc, -31017), (0x12, 31017), (0x14, -31017), (0x1a, -4798), (0x1c, 4798), (0x22, 31017), (0x24, -31017), (0x2a, -4798), (0x2c, 4798), (0x32, -4798), (0x34, 4798), (0x3a, -36963), (0x3c, 36963)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x44c, [part0, part6].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup14

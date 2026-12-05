import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup4
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xd}) := [
  (2320222494523435064640000000000000, ⟨ThresholdRootedRow.ofLower (k := 6) (by decide) 0xd, rfl, rfl⟩),
  (370104364557515483280000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0xd (-6) (fun p => (p.testBit 2).toNat), rfl, rfl⟩),
  (3304845632005591378320000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0xd (-7) (fun p => (p.testBit 4).toNat), rfl, rfl⟩),
  (451305066393495782622000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xd [(0x1, 6458), (0x2, -6458), (0x4, 3949), (0x5, 5558), (0x8, -3949), (0xa, -5558), (0x11, -13372), (0x12, 13372), (0x14, -19664), (0x15, -30678), (0x18, 19664), (0x1a, 30678), (0x21, -13372), (0x22, 13372), (0x24, -19664), (0x25, -30678), (0x28, 19664), (0x2a, 30678), (0x31, 19417), (0x32, -19417), (0x34, -5100), (0x35, 38673), (0x38, 5100), (0x3a, -38673)], rfl, rfl⟩),
  (97089203678727327606000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xd [(0x0, 4905), (0x1, -11512), (0x2, -11512), (0x4, 14499), (0x5, 28223), (0x8, 14499), (0xa, 28223), (0xc, -2052), (0x10, 9797), (0x11, 10080), (0x12, 10080), (0x14, -4400), (0x15, -9827), (0x18, -4400), (0x1a, -9827), (0x1c, -11154), (0x20, 9797), (0x21, 10080), (0x22, 10080), (0x24, -4400), (0x25, -9827), (0x28, -4400), (0x2a, -9827), (0x2c, -11154), (0x30, -31165), (0x31, -17791), (0x32, -17791), (0x34, -2858), (0x35, -25874), (0x38, -2858), (0x3a, -25874), (0x3c, 58503)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0xd, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup4

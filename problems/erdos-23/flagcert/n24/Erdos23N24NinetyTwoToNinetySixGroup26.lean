import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup26
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xd78}) := [
  (2502311671509035324400000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0xd78 (-4) (fun p => (p.testBit 0).toNat), rfl, rfl⟩),
  (920742297781404011760000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0xd78 (-5) (fun p => (p.testBit 1).toNat), rfl, rfl⟩),
  (1568246580290962521180000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xd78 0x9 0x1010011000500d4 0x0, rfl, rfl⟩),
  (54421636361240942640000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xd78 [(0x0, -4958), (0x1, 2400), (0x2, 15801), (0x3, -37634), (0x4, 15801), (0x5, -37634), (0x6, -25629), (0x7, 18204), (0x8, 2400), (0x10, 15801), (0x12, 25725), (0x18, -37634), (0x20, 15801), (0x24, 25725), (0x28, -37634), (0x30, -25629), (0x38, 18204)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0xd78, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup26

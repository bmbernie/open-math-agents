import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup35
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x1df8}) := [
  (579436523663263365330000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x1df8 0x38 0xfe 0x1, rfl, rfl⟩),
  (26351788356274796492000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x1df8 [(0x1, 14226), (0x2, 14226), (0x3, -38024), (0x4, 14226), (0x5, -38024), (0x6, -38024), (0x7, -7449), (0x8, -14226), (0x10, -14226), (0x18, 38024), (0x20, -14226), (0x28, 38024), (0x30, 38024), (0x38, 7449)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x1df8, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup35
